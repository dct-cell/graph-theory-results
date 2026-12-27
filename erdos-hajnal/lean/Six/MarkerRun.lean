module

public import Six.MarkerCover
import Mathlib.Tactic.Positivity

/-! Iterating the greedy step with integer arithmetic. -/

@[expose] public section
namespace Six.MarkerGreedy
open Finset
open scoped Classical
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V]
variable {k Δ s step count : ℕ}

namespace Graph

/-- At most "step" additions suffice for halving the number of unmet requests. -/
theorem halve (G : Graph C V) (hb : G.budget Δ count) (pos : 0 < Δ)
    (tot : 2*(count+step) ≤ Δ*s) (room : 2*(s+(Δ+1)^3) ≤ k)
    (kp : 0 < k) (sp : 0 < step)
    (size : 4*(Fintype.card V * (Fintype.card V * Fintype.card C)) ≤ step*k^2) :
    ∃ G' : Graph C V, G'.budget Δ (count+step) ∧
      2 * (G'.pending k).card ≤ (G.pending k).card := by
  let X := (G.pending k).card
  have aux (i : ℕ) (hi : i ≤ step) :
      ∃ H : Graph C V, H.budget Δ (count+i) ∧
        (2 * (H.pending k).card ≤ X ∨
          2 * (step*(H.pending k).card) + i*X ≤ 2 * (step*X)) := by
    induction i with
    | zero => exact ⟨G,hb,.inr (by simp [X])⟩
    | succ i ih =>
      obtain ⟨H,hbH,his⟩ := ih (by omega)
      obtain ⟨J,hbJ,hsub,hdec⟩ := H.one_step hbH pos
        (show 2*(count+i) ≤ Δ*s by omega) room kp size
      refine ⟨J,hbJ,?_⟩
      by_cases hdone : 2 * (H.pending k).card ≤ X
      · exact .inl (by omega)
      have huse := his.resolve_left hdone
      have hdrop : (H.pending k).card + step * (J.pending k).card ≤
          step * (H.pending k).card := by
        calc
          _ ≤ step*((H.pending k).card - (J.pending k).card) +
              step * (J.pending k).card := Nat.add_le_add_right hdec _
          _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hsub]
      right
      rw [Nat.succ_mul i X]
      omega
  obtain ⟨G',hb',hfin⟩ := aux step le_rfl
  refine ⟨G',hb',?_⟩
  rcases hfin with hf | hf
  · exact hf
  change 2 * (G'.pending k).card ≤ X
  apply Nat.le_of_mul_le_mul_left _ sp
  rw [Nat.mul_left_comm]
  omega

/-- The number of batches is controlled by the binary logarithm of the
number of requests, using no logarithm in the actual bound. -/
theorem batches (C V : Type) [Fintype C] [Fintype V] (b : ℕ) (pos : 0 < Δ)
    (tot : 2*(step*b) ≤ Δ*s) (room : 2*(s+(Δ+1)^3) ≤ k)
    (kp : 0 < k) (sp : 0 < step)
    (size : 4*(Fintype.card V * (Fintype.card V * Fintype.card C)) ≤ step*k^2) :
    ∃ G : Graph C V, G.budget Δ (step*b) ∧
      2^b * (G.pending k).card ≤ ((empty C V).pending k).card := by
  induction b with
  | zero =>
    refine ⟨empty C V,?_,?_⟩
    · simpa using budget_empty C V Δ
    · simp
  | succ b ih =>
    rw [Nat.mul_succ] at tot ⊢
    obtain ⟨G,hb,hcnt⟩ := ih (by omega)
    obtain ⟨G',hb',hhalf⟩ := G.halve hb pos tot room kp sp size
    refine ⟨G',hb',?_⟩
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hhalf).trans hcnt

end Graph

theorem marker_of_bounds (C V : Type) [Fintype C] [Fintype V]
    (pos : 0 < Δ)
    (tot : 2*(step*(2*Fintype.card V + Fintype.card C)) ≤ Δ*s)
    (room : 2*(s+(Δ+1)^3) ≤ k) (kp : 0 < k) (sp : 0 < step)
    (size : 4*(Fintype.card V * (Fintype.card V * Fintype.card C)) ≤ step*k^2) :
    Nonempty (Marker C V k) := by
  obtain ⟨G,_,hc⟩ := Graph.batches C V _ pos tot room kp sp size
  have init := (Graph.empty C V).pending_le k
  have ht : ((Graph.empty C V).pending k).card <
      2^(2*Fintype.card V + Fintype.card C) := by
    apply lt_of_le_of_lt init
    rw [pow_add, two_mul, pow_add, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)) (by positivity)
  have hzero : (G.pending k).card = 0 := by
    by_contra h
    have hh := Nat.mul_le_mul_left (2^(2*Fintype.card V + Fintype.card C))
      (Nat.one_le_iff_ne_zero.mpr h)
    rw [Nat.mul_one] at hh
    exact (not_lt_of_ge (hh.trans hc)) ht
  refine ⟨⟨G.rel,G.symm,G.loopless,G.unique,G.triangle,G.square,?_⟩⟩
  intro A B c hA hB
  by_contra h
  have hm : (A,B,c) ∈ G.pending k := mem_filter.mpr ⟨mem_univ _,hA,hB,h⟩
  exact (Nat.ne_of_gt (card_pos.mpr ⟨_,hm⟩)) hzero

end
end Six.MarkerGreedy
