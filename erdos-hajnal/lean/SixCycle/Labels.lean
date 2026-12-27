module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Three rules for labels

Every edge of a graph `G` has a label, and the labels are partially ordered. We consider the
following three rules.

* (A) In every triangle two edges have the same label, and this label is smaller than the label of
  the third edge.
* (B) If `xy` and `xz` are edges and the label of `xy` is smaller than that of `xz`, then `yz` is an
  edge.
* (C) Every induced four-cycle has two opposite vertices at each of which the two edges of the
  four-cycle have the same label.

By `Rules.no_long_cycle` the complement of such a graph has no induced cycle of length at least six.
For the proof we place three tokens on pairwise nonadjacent vertices of a cycle in the complement.
These vertices form a triangle of `G`, and we call the common vertex of the two edges with the same
label the *apex*. If a token moves along an edge of the cycle and the tokens remain pairwise
nonadjacent, then by (A) and (B) the token at the apex is still at the apex. By (B) and (C) it is
never *central*, that is, at the middle vertex of an induced path on five vertices whose ends are
occupied by the other two tokens. But on a cycle of length at least six every token can be moved to
such a position.
-/

@[expose] public section

open SimpleGraph Fin.NatCast

namespace SixCycle

/-! ### Labels and rules -/

/-- The labels of the pairs of vertices. In the construction the vertices are words with positions
in `Ω`. There `rows x y` is the set of rows on which `x` and `y` agree, `blocks x y` is the set of
blocks on which they agree, where the level of the blocks depends on `rows x y`, and `set x y` is
the union of these blocks. The labels are defined for all pairs, also for nonadjacent vertices. -/
structure Labels (Ω V : Type) where
  rows : V → V → Finset (Finset Ω)
  blocks : V → V → Finset (Finset Ω)
  set : V → V → Finset Ω

/-- A label consists of a set of rows and a set of positions. -/
abbrev Label (Ω : Type) := Finset (Finset Ω) × Finset Ω

variable {Ω V : Type} {G : SimpleGraph V} {D : Labels Ω V}

/-- The label of the pair `x`, `y`. -/
def Labels.label (D : Labels Ω V) (x y : V) : Label Ω := (D.rows x y, D.set x y)

/-- The order of the labels: the set of rows of `a` is strictly contained in that of `b`, and the
set of positions of `a` is contained in that of `b`. -/
def Smaller (a b : Label Ω) : Prop := a.1 ⊂ b.1 ∧ a.2 ⊆ b.2

/-- The vertex `x` is the apex of `x`, `y`, `z`: the pairs `xy` and `xz` have the same label, and
this label is smaller than the label of `yz`. -/
def Labels.Apex (D : Labels Ω V) (x y z : V) : Prop :=
  D.label x y = D.label x z ∧ Smaller (D.label x y) (D.label y z)

/-- The vertices `x`, `y`, `z`, `w`, in this cyclic order, induce a four-cycle. -/
structure FourCycle (G : SimpleGraph V) (x y z w : V) : Prop where
  xy : G.Adj x y
  yz : G.Adj y z
  zw : G.Adj z w
  wx : G.Adj w x
  not_xz : ¬ G.Adj x z
  not_yw : ¬ G.Adj y w
  ne_xz : x ≠ z
  ne_yw : y ≠ w

/-- The conclusion of rule (C) for the four-cycle `x`, `y`, `z`, `w`: the two edges at `x` have the
same label and the two edges at `z` have the same label, or this holds for `y` and `w`. -/
def Labels.Corners (D : Labels Ω V) (x y z w : V) : Prop :=
  (D.label x y = D.label x w ∧ D.label z y = D.label z w) ∨
    (D.label y x = D.label y z ∧ D.label w x = D.label w z)

/-- The labels are symmetric and satisfy the three rules on the edges of `G`. -/
structure Rules (G : SimpleGraph V) (D : Labels Ω V) : Prop where
  symm (x y : V) : D.label x y = D.label y x
  /-- Rule (A): one vertex of every triangle is its apex. -/
  triangle {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.Apex x y z ∨ D.Apex y z x ∨ D.Apex z x y
  /-- Rule (B): if the label of `xy` is smaller than that of `xz`, then `yz` is an edge. -/
  nested {x y z : V} : G.Adj x y → G.Adj x z → Smaller (D.label x y) (D.label x z) → G.Adj y z
  /-- Rule (C) for induced four-cycles. -/
  square {x y z w : V} : FourCycle G x y z w → D.Corners x y z w

/-! ### Moving the tokens -/

namespace Rules

variable {x y z u : V}

theorem apex_swap (r : Rules G D) (h : D.Apex x y z) : D.Apex x z y := by
  refine ⟨h.1.symm, ?_⟩
  rw [← h.1, r.symm z y]
  exact h.2

/-- If the token at the apex `x` moves to `u`, then `u` is the new apex. -/
theorem apex_move_first (r : Rules G D) (h : D.Apex x y z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : G.Adj y z) (huy : G.Adj u y) (huz : G.Adj u z) (hxu : ¬ G.Adj x u) :
    D.Apex u y z := by
  rcases r.triangle huy huz hyz with ha | hb | hc
  · exact ha
  · refine (hxu (r.nested hxy.symm huy.symm ?_)).elim
    rw [r.symm y x, ← hb.1]
    exact h.2
  · refine (hxu (r.nested hxz.symm huz.symm ?_)).elim
    rw [r.symm z x, hc.1]
    exact (r.apex_swap h).2

/-- If `x` is the apex and the token at `z` moves to `u`, then `x` is still the apex. -/
theorem apex_move_third (r : Rules G D) (h : D.Apex x y z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hxu : G.Adj x u) (hyu : G.Adj y u) (hzu : ¬ G.Adj z u) : D.Apex x y u := by
  rcases r.triangle hxy hxu hyu with ha | hb | hc
  · exact ha
  · refine (hzu (r.nested hxz hxu ?_)).elim
    rw [← h.1, r.symm x y, ← hb.1, r.symm x u]
    exact hb.2
  · refine (hzu (r.nested hxu hxz ?_).symm).elim
    rw [r.symm x u, ← h.1]
    exact hc.2

/-- The token at the apex is not central. Let `b`, `v`, `a`, `u`, `c` be the vertices of an induced
path of the complement, in this order. Then `b`, `c`, `v`, `u` induce a four-cycle in `G`, and `a`
is not the apex of `a`, `b`, `c`. -/
theorem not_apex_of_middle (r : Rules G D) {a b c u v : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (s : FourCycle G b c v u) (hau : ¬ G.Adj a u) (hav : ¬ G.Adj a v) : ¬ D.Apex a b c := by
  intro h
  rcases r.square s with ht | ht
  · refine hau (r.nested hab.symm s.wx.symm ?_)
    rw [r.symm b a, ← ht.1]
    exact h.2
  · refine hav (r.nested hac.symm s.yz ?_)
    rw [r.symm c a, ← ht.1, r.symm c b, ← h.1]
    exact h.2

end Rules

/-! ### Cycles in the complement -/

/-- The sequence `v` runs around an induced cycle of length `n ≥ 6` in the complement of `G`. -/
structure ComplCycle (G : SimpleGraph V) (n : ℕ) (v : ℕ → V) : Prop where
  six_le : 6 ≤ n
  periodic (i : ℕ) : v (i + n) = v i
  /-- Consecutive vertices are different and not adjacent in `G`. -/
  consecutive (i : ℕ) : v i ≠ v (i + 1) ∧ ¬ G.Adj (v i) (v (i + 1))
  /-- Vertices at distance at least two on the cycle are adjacent in `G`. -/
  adj {i j : ℕ} : i + 2 ≤ j → j + 2 ≤ i + n → G.Adj (v i) (v j)

namespace ComplCycle

variable {n : ℕ} {v : ℕ → V}

/-- Vertices at distance at least two on a cycle are adjacent in its complement. -/
theorem compl_cycleGraph_adj [NeZero n] {i j : ℕ} (hij : i + 2 ≤ j) (hji : j + 2 ≤ i + n) :
    (cycleGraph n)ᶜ.Adj (i : Fin n) (j : Fin n) := by
  have hd : (j : Fin n) - (i : Fin n) = ((j - i : ℕ) : Fin n) := by
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega : i ≤ j)]
  have hval : ((j : Fin n) - (i : Fin n)).val = j - i := by
    rw [hd, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hne : (j : Fin n) ≠ (i : Fin n) := by
    intro he
    rw [he, sub_self, Fin.val_zero] at hval
    omega
  have hval' : ((i : Fin n) - (j : Fin n)).val = n - (j - i) := by
    rw [← neg_sub, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr hne), hval]
  rw [compl_adj, cycleGraph_adj', hval, hval']
  exact ⟨hne.symm, by omega⟩

/-- An embedding of the complement of a cycle of length `n ≥ 6` into `G` gives such a sequence. -/
theorem of_embedding [NeZero n] (hn : 6 ≤ n) (e : (cycleGraph n)ᶜ ↪g G) :
    ComplCycle G n (fun i => e (i : Fin n)) where
  six_le := hn
  periodic i := by simp
  consecutive i := by
    have h : (cycleGraph n).Adj (i : Fin n) ((i + 1 : ℕ) : Fin n) := by
      rw [cycleGraph_adj', Nat.cast_add, add_sub_cancel_left, Fin.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      exact Or.inr rfl
    exact ⟨e.injective.ne h.ne, fun a => (e.map_rel_iff.mp a).2 h⟩
  adj hij hji := e.map_rel_iff.mpr (compl_cycleGraph_adj hij hji)

/-- If the tokens are at `v i`, `v (i + 2)`, `v (i + 4)`, then the second one is central. So it is
not at the apex. -/
theorem not_apex_middle (p : ComplCycle G n v) (r : Rules G D) (i : ℕ) :
    ¬ D.Apex (v (i + 2)) (v i) (v (i + 4)) := by
  have hn := p.six_le
  refine r.not_apex_of_middle (u := v (i + 3)) (v := v (i + 1)) (p.adj (by omega) (by omega)).symm
    (p.adj (by omega) (by omega)) ?_ (p.consecutive (i + 2)).2
    fun h => (p.consecutive (i + 1)).2 h.symm
  exact ⟨p.adj (by omega) (by omega), (p.adj (by omega) (by omega)).symm,
    p.adj (by omega) (by omega), (p.adj (by omega) (by omega)).symm, (p.consecutive i).2,
    fun h => (p.consecutive (i + 3)).2 h.symm, (p.consecutive i).1,
    (p.consecutive (i + 3)).1.symm⟩

/-- The first token is not at the apex either: if the token at `v (i + 4)` moves on to
`v (i + n - 2)`, then the token at `v i` becomes central. -/
theorem not_apex_first (p : ComplCycle G n v) (r : Rules G D) (i : ℕ) :
    ¬ D.Apex (v i) (v (i + 2)) (v (i + 4)) := by
  have hn := p.six_le
  intro h
  have move : ∀ j, i + 4 ≤ j → j + 2 ≤ i + n → D.Apex (v i) (v (i + 2)) (v j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hj ih =>
      intro hu
      exact r.apex_move_third (ih (by omega)) (p.adj (by omega) (by omega))
        (p.adj (by omega) (by omega)) (p.adj (by omega) (by omega))
        (p.adj (by omega) (by omega)) (p.consecutive j).2
  apply p.not_apex_middle r (i + n - 2)
  rw [show i + n - 2 + 2 = i + n by omega, show i + n - 2 + 4 = (i + 2) + n by omega,
    p.periodic, p.periodic]
  exact r.apex_swap (move _ (by omega) (by omega))

/-- There is no such cycle: if the tokens start at `v 0`, `v 2`, `v 4`, then each of them can be
moved to a position in which it is central. -/
theorem false (p : ComplCycle G n v) (r : Rules G D) : False := by
  have hn := p.six_le
  have h₀₂ : G.Adj (v 0) (v 2) := p.adj (by omega) (by omega)
  rcases r.triangle h₀₂ (p.adj (i := 0) (j := 4) (by omega) (by omega))
    (p.adj (i := 2) (j := 4) (by omega) (by omega)) with h | h | h
  · exact p.not_apex_first r 0 h
  · exact p.not_apex_middle r 0 (r.apex_swap h)
  · have move : ∀ j, 4 ≤ j → j + 2 ≤ n → D.Apex (v j) (v 0) (v 2) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j hj ih =>
        intro hu
        exact r.apex_move_first (ih (by omega)) (p.adj (by omega) (by omega)).symm
          (p.adj (by omega) (by omega)).symm h₀₂ (p.adj (by omega) (by omega)).symm
          (p.adj (by omega) (by omega)).symm (p.consecutive j).2
    apply p.not_apex_first r (n - 2)
    rw [show n - 2 + 2 = 0 + n by omega, show n - 2 + 4 = 2 + n by omega, p.periodic,
      p.periodic]
    exact move _ (by omega) (by omega)

end ComplCycle

/-- If the labels of the edges of `G` satisfy the three rules, then the complement of `G` has no
induced cycle of length at least six. -/
theorem Rules.no_long_cycle (hr : Rules G D) (ℓ : ℕ) (hl : 6 ≤ ℓ) :
    IsEmpty (cycleGraph ℓ ↪g Gᶜ) := by
  have : NeZero ℓ := ⟨by omega⟩
  refine ⟨fun e => (ComplCycle.of_embedding hl (G := G) ?_).false hr⟩
  simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv e

end SixCycle
