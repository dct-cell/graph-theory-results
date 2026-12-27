module

public import ErdosHajnal.Rotation
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Fin.VecNotation

/-!
# The rotations in Figure 1

The cycles of length at least seven, and the tree obtained from `K_{1,4}` by subdividing each edge
once, admit a rotation.
-/

open SimpleGraph

@[expose] public section

namespace ErdosHajnal

variable {V : Type*} {H : SimpleGraph V}

theorem placed_mk {u v w : V} (huv : u ≠ v ∧ ¬ H.Adj u v) (huw : u ≠ w ∧ ¬ H.Adj u w)
    (hvw : v ≠ w ∧ ¬ H.Adj v w) : Placed H ![u, v, w] := by
  have s : ∀ {a b : V}, (a ≠ b ∧ ¬ H.Adj a b) → b ≠ a ∧ ¬ H.Adj b a :=
    fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact huv | exact huw | exact hvw | exact s huv |
      exact s huw | exact s hvw

theorem slide_first {u u' v w : V} (h : H.Adj u u') (ha : Placed H ![u', v, w]) :
    Slide H ![u, v, w] ![u', v, w] :=
  ⟨ha, 0, h, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl⟩

theorem slide_second {u v v' w : V} (h : H.Adj v v') (ha : Placed H ![u, v', w]) :
    Slide H ![u, v, w] ![u, v', w] :=
  ⟨ha, 1, h, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl⟩

theorem slide_third {u v w w' : V} (h : H.Adj w w') (ha : Placed H ![u, v, w']) :
    Slide H ![u, v, w] ![u, v, w'] :=
  ⟨ha, 2, h, fun j hj => by fin_cases j <;> first | exact absurd rfl hj | rfl⟩

/-- Adjacency on a cycle in terms of representatives. -/
theorem cycle_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (cycleGraph n).Adj u v ↔
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
      (v.val = 0 ∧ u.val + 1 = n) := by
  have hu := u.isLt
  have hv := v.isLt
  have key : ∀ x y : Fin n, (x - y).val = if y.val ≤ x.val then x.val - y.val
      else n + x.val - y.val := by
    intro x y
    have hx := x.isLt
    have hy := y.isLt
    rw [Fin.sub_def]
    change (n - y.val + x.val) % n = _
    split_ifs with h
    · rw [show n - y.val + x.val = x.val - y.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', key, key]
  split_ifs <;> omega

/-- The rotation on a cycle of length at least seven. -/
theorem cycle_admitsRotation {n : ℕ} (hn : 7 ≤ n) : AdmitsRotation (cycleGraph n) := by
  have adj : ∀ (a : ℕ) (ha : a < n) (hb : a + 1 < n),
      (cycleGraph n).Adj ⟨a, ha⟩ ⟨a + 1, hb⟩ :=
    fun a ha hb => (cycle_adj_iff (by omega) _ _).2 (Or.inl rfl)
  have ap : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n), a + 2 ≤ b → b + 2 ≤ c →
      c + 2 ≤ a + n → Placed (cycleGraph n) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    refine placed_mk ?_ ?_ ?_ <;>
    · rw [Ne, Fin.mk.injEq, cycle_adj_iff (by omega)]
      dsimp only
      omega
  have m1 : ∀ (a b c : ℕ) (ha : a + 1 < n) (hb : b < n) (hc : c < n), a + 3 ≤ b → b + 2 ≤ c →
      c + 1 ≤ a + n → Slide (cycleGraph n) ![⟨a, by omega⟩, ⟨b, hb⟩, ⟨c, hc⟩]
        ![⟨a + 1, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact slide_first (adj a _ ha) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have m2 : ∀ (a b c : ℕ) (ha : a < n) (hb : b + 1 < n) (hc : c < n), a + 1 ≤ b → b + 3 ≤ c →
      c + 2 ≤ a + n → Slide (cycleGraph n) ![⟨a, ha⟩, ⟨b, by omega⟩, ⟨c, hc⟩]
        ![⟨a, ha⟩, ⟨b + 1, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact slide_second (adj b _ hb) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have m3 : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c + 1 < n), a + 2 ≤ b → b + 1 ≤ c →
      c + 3 ≤ a + n → Slide (cycleGraph n) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, by omega⟩]
        ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c + 1, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact slide_third (adj c _ hc) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have run : ∀ c (hc : c < n), 6 ≤ c → Relation.ReflTransGen (Slide (cycleGraph n))
      ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩]
      ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨c, hc⟩] := by
    intro c
    induction c with
    | zero => intro _ h; omega
    | succ c ih =>
      intro hc h
      rcases Nat.lt_or_ge c 6 with h' | h'
      · obtain rfl : c = 5 := by omega
        exact .refl
      · exact (ih (by omega) h').tail (m3 2 4 c _ _ hc (by omega) (by omega) (by omega))
  refine ⟨![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩],
    ap 0 2 4 _ _ _ (by omega) (by omega) (by omega), ?_⟩
  have fin : (fun i : Fin 3 => (![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] :
      Fin 3 → Fin n) (i + 1)) = ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [fin]
  refine .head (m3 0 2 4 _ _ (by omega) (by omega) (by omega) (by omega)) ?_
  refine .head (m2 0 2 5 _ (by omega) _ (by omega) (by omega) (by omega)) ?_
  refine .head (m1 0 3 5 (by omega) _ _ (by omega) (by omega) (by omega)) ?_
  refine .head (m3 1 3 5 _ _ (by omega) (by omega) (by omega) (by omega)) ?_
  refine .head (m2 1 3 6 _ (by omega) _ (by omega) (by omega) (by omega)) ?_
  refine .head (m1 1 4 6 (by omega) _ _ (by omega) (by omega) (by omega)) ?_
  refine (run (n - 1) (by omega) (by omega)).tail ?_
  refine slide_third ?_ ?_
  · rw [cycle_adj_iff (by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by change n - 1 + 1 = n; omega⟩))
  · refine placed_mk ?_ ?_ ?_ <;>
    · rw [Ne, Fin.mk.injEq, cycle_adj_iff (by omega)]
      dsimp only
      omega

/-- The tree on nine vertices obtained by subdividing each edge of `K_{1,4}` once. The centre is
`0`, its neighbours are `1, 2, 3, 4`, and the leaf next to `i` is `i + 4`. -/
def subdividedStar : SimpleGraph (Fin 9) :=
  fromRel fun x y => (x = 0 ∧ 1 ≤ y.val ∧ y.val ≤ 4) ∨ (1 ≤ x.val ∧ y.val = x.val + 4)

instance : DecidableRel subdividedStar.Adj := by unfold subdividedStar; infer_instance

/-- The positions of the tokens in the rotation on the subdivided star. The tokens start on the
leaves `5, 6, 7`. -/
def starPositions : List (Fin 3 → Fin 9) :=
  [![5, 6, 7],
    -- token 3 moves to the vacant leaf
    ![5, 6, 3], ![5, 6, 0], ![5, 6, 4], ![5, 6, 8],
    -- token 2 moves to the leaf just vacated
    ![5, 2, 8], ![5, 0, 8], ![5, 3, 8], ![5, 7, 8],
    -- token 1 moves to the initial position of token 2
    ![1, 7, 8], ![0, 7, 8], ![2, 7, 8], ![6, 7, 8],
    -- token 3 moves to the initial position of token 1
    ![6, 7, 4], ![6, 7, 0], ![6, 7, 1], ![6, 7, 5]]

theorem subdividedStar_admitsRotation : AdmitsRotation subdividedStar := by
  have hc : starPositions.IsChain (Slide subdividedStar) := by
    unfold Slide Placed
    decide
  refine ⟨![5, 6, 7], by unfold Placed; decide, ?_⟩
  exact List.relationReflTransGen_of_exists_isChain_cons _ hc (by decide)

end ErdosHajnal
