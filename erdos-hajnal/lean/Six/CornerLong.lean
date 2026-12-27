module

public import Six.CornerMoves

/-! A five-vertex path has no central apex. Sliding its third independent
vertex rules out both endpoint choices on any cycle of length at least six. -/

namespace Six
open SimpleGraph Fin.NatCast

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}

namespace CornerLong
variable {n : ℕ} {v : ℕ → V}

private structure Around (G : SimpleGraph V) (n : ℕ) (v : ℕ → V) : Prop where
  size : 6 ≤ n
  periodic (i : ℕ) : v (i + n) = v i
  near (i : ℕ) : v i ≠ v (i+1) ∧ ¬G.Adj (v i) (v (i+1))
  far {i j : ℕ} : i+2 ≤ j → j+2 ≤ i+n → G.Adj (v i) (v j)

private theorem gap [NeZero n] {i j : ℕ} (h : i+2 ≤ j) (k : j+2 ≤ i+n) :
    (cycleGraph n)ᶜ.Adj (i : Fin n) (j : Fin n) := by
  have hd : (j : Fin n) - (i : Fin n) = ((j-i : ℕ) : Fin n) := by
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.sub_add_cancel (by omega : i ≤ j)]
  have hval : ((j : Fin n) - (i : Fin n)).val = j-i := by
    rw [hd, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hne : (j : Fin n) ≠ (i : Fin n) := by
    intro he
    rw [he, sub_self, Fin.val_zero] at hval
    omega
  have h'val : ((i : Fin n) - (j : Fin n)).val = n-(j-i) := by
    rw [← neg_sub, Fin.val_neg, ite_eq_right (sub_ne_zero.mpr hne), hval]
  rw [compl_adj, cycleGraph_adj', hval, h'val]
  exact ⟨hne.symm, by omega⟩

private theorem around [NeZero n] (hn : 6 ≤ n) (e : (cycleGraph n)ᶜ ↪g G) :
    Around G n (fun i => e (i : Fin n)) := by
  refine ⟨hn,?_,?_,?_⟩
  · intro i
    simp
  · intro i
    have h : (cycleGraph n).Adj (i : Fin n) ((i+1 : ℕ) : Fin n) := by
      rw [cycleGraph_adj', Nat.cast_add, add_sub_cancel_left,
        Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr rfl
    exact ⟨e.injective.ne h.ne, fun a => (e.map_rel_iff.mp a).2 h⟩
  · intro i j hij hj
    exact e.map_rel_iff.mpr (gap hij hj)

variable (r : CornerRules G D) (p : Around G n v)
include r p

private theorem noMiddle (i : ℕ) :
    ¬D.apex (v (i+2)) (v i) (v (i+4)) := by
  have hn := p.size
  intro h
  apply r.noBaseSquare (u := v (i+3)) (v := v (i+1)) h
    (p.far (by omega) (by omega)).symm (p.far (by omega) (by omega)) _
    (p.near (i+2)).2 (fun e => (p.near (i+1)).2 e.symm)
  exact ⟨p.far (by omega) (by omega), (p.far (by omega) (by omega)).symm,
    p.far (by omega) (by omega), (p.far (by omega) (by omega)).symm,
    (p.near i).2, fun e => (p.near (i+3)).2 e.symm, (p.near i).1, (p.near (i+3)).1.symm⟩

private theorem noLeft (i : ℕ) :
    ¬D.apex (v i) (v (i+2)) (v (i+4)) := by
  have hn := p.size
  intro h
  have adv : ∀ j, i+4 ≤ j → j+2 ≤ i+n → D.apex (v i) (v (i+2)) (v j) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j hj ih =>
      intro hu
      exact r.keepApex (ih (by omega)) (p.far (by omega) (by omega))
        (p.far (by omega) (by omega)) (p.far (by omega) (by omega))
        (p.far (by omega) (by omega)) (p.near j).2
  apply noMiddle r p (i+n-2)
  rw [show i+n-2+2 = i+n by omega, show i+n-2+4 = (i+2)+n by omega,
    p.periodic, p.periodic]
  exact r.apex_swap (adv _ (by omega) (by omega))

private theorem impossible : False := by
  have hn := p.size
  have a : G.Adj (v 0) (v 2) := p.far (by omega) (by omega)
  have b : G.Adj (v 0) (v 4) := p.far (by omega) (by omega)
  have c : G.Adj (v 2) (v 4) := p.far (by omega) (by omega)
  rcases r.triangle a b c with h|h|h
  · exact noLeft r p 0 h
  · exact noMiddle r p 0 (r.apex_swap h)
  · have adv : ∀ j, 4 ≤ j → j+2 ≤ n → D.apex (v j) (v 0) (v 2) := by
      intro j hj
      induction j,hj using Nat.le_induction with
      | base => exact fun _ => h
      | succ j hj ih =>
        intro hu
        exact r.moveApex (ih (by omega)) (p.far (by omega) (by omega)).symm
          (p.far (by omega) (by omega)).symm a (p.far (by omega) (by omega)).symm
          (p.far (by omega) (by omega)).symm (p.near j).2
    apply noLeft r p (n-2)
    rw [show n-2+2 = 0+n by omega, show n-2+4 = 2+n by omega, p.periodic, p.periodic]
    exact adv _ (by omega) (by omega)

end CornerLong

/-- The complement has no induced cycle of length six or more. -/
public theorem noLongHole (hr : CornerRules G D) (ℓ : ℕ) (hl : 6 ≤ ℓ) :
    IsEmpty (cycleGraph ℓ ↪g Gᶜ) := by
  let : NeZero ℓ := ⟨by omega⟩
  refine ⟨fun e => ?_⟩
  have e' : (cycleGraph ℓ)ᶜ ↪g G := by
    simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv e
  exact CornerLong.impossible hr (CornerLong.around hl e')

end Six
