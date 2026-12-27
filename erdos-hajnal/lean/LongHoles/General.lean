module

public import LongHoles.Tokens

/-!
# A general condition

Three tokens are placed on pairwise nonadjacent vertices of `H` and moved as in `Tokens`. Suppose
that some vertex is occupied by two different tokens in two reachable positions, and that for no
token `k` there is a symmetric map `h` from pairs of vertices to a partial order with
`h (u k) (u (k + 1)) = h (u k) (u (k + 2)) < h (u (k + 1)) (u (k + 2))` for all reachable
positions `u`. Then the complement of `H` is not an induced subgraph of the graph of a word model.
If three tokens can be rotated, then the condition holds.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

/-- The condition of the general theorem. -/
def General {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ t : Fin 3 → V, Apart H t ∧
    (∃ u u' : Fin 3 → V, ∃ i j : Fin 3, i ≠ j ∧ Relation.ReflTransGen (Move H) t u ∧
      Relation.ReflTransGen (Move H) t u' ∧ u i = u' j) ∧
    ∀ k : Fin 3, ¬ ∃ (β : Type) (_ : PartialOrder β) (h : V → V → β), (∀ x y, h x y = h y x) ∧
      ∀ u, Relation.ReflTransGen (Move H) t u →
        h (u k) (u (k + 1)) = h (u k) (u (k + 2)) ∧ h (u k) (u (k + 1)) < h (u (k + 1)) (u (k + 2))

/-- If three tokens can be rotated, then the general condition holds. -/
theorem TokensRotate.general {V : Type*} {H : SimpleGraph V} (h : TokensRotate H) : General H := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t, ht, ⟨t, fun i => t (i + 1), 0, 2, by decide, Relation.ReflTransGen.refl, hr, rfl⟩, ?_⟩
  rintro k ⟨β, _, h, hs, hh⟩
  have h1 := (hh t Relation.ReflTransGen.refl).2
  have h2 := (hh _ hr).1
  have e1 : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
  have e2 : k + 2 + 1 = k := by fin_cases k <;> decide
  simp only [e1, e2] at h2
  rw [h2, hs (t (k + 1)) (t k)] at h1
  exact lt_irrefl _ h1

variable {V ι α Q κ : Type*} [Fintype κ] {D : WordData V ι α Q κ} {H : SimpleGraph V}

theorem Close.eq {x y z : V} (h : Close D x y z) : D.agree x z = D.agree y z := by
  have := D.agree_inter x y z
  rwa [Set.inter_eq_right.mpr h.1.1, Set.inter_eq_right.mpr h.2.1] at this

/-- If the label between the tokens `k + 1` and `k + 2` strictly contains the other two labels,
this remains true after every sequence of moves. -/
theorem close_reach (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {t : Fin 3 → V}
    (ht : Apart H t) (k : Fin 3) (h0 : Close D (t (k + 1)) (t (k + 2)) (t k)) :
    ∀ u, Relation.ReflTransGen (Move H) t u → Apart H u ∧ Close D (u (k + 1)) (u (k + 2)) (u k) := by
  have adj : ∀ {u : Fin 3 → V}, Apart H u → ∀ i j, i ≠ j → D.graph.Adj (u i) (u j) :=
    fun hu i j hij => (hH _ _).2 (hu i j hij)
  intro u hu
  induction hu with
  | refl => exact ⟨ht, h0⟩
  | @tail u u' _ hm ih =>
    obtain ⟨hu, h⟩ := ih
    obtain ⟨hu', i, hi, hj⟩ := hm
    refine ⟨hu', ?_⟩
    have k1 : k + 1 ≠ k := by fin_cases k <;> decide
    have k2 : k + 2 ≠ k := by fin_cases k <;> decide
    have k3 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    have hcases : i = k ∨ i = k + 1 ∨ i = k + 2 := by fin_cases k <;> fin_cases i <;> decide
    rcases hcases with rfl | rfl | rfl
    · have e1 := hj _ k1
      have e2 := hj _ k2
      have a1 := adj hu' _ _ k1
      have a2 := adj hu' _ _ k2
      rw [e1] at a1 ⊢
      rw [e2] at a2 ⊢
      exact h.move_right hH hi (adj hu _ _ k3) (adj hu _ _ k1) (adj hu _ _ k2) a1 a2
    · have e1 := hj _ k1.symm
      have e2 := hj _ k3.symm
      have a1 := adj hu' _ _ k1
      have a2 := adj hu' _ _ k3
      rw [e1] at a1 ⊢
      rw [e2] at a2 ⊢
      exact h.move_left hH hi (adj hu _ _ k3) (adj hu _ _ k1) (adj hu _ _ k2) a2 a1
    · have e1 := hj _ k2.symm
      have e2 := hj _ k3
      have a1 := adj hu' _ _ k2
      have a2 := adj hu' _ _ k3.symm
      rw [e1] at a1 ⊢
      rw [e2] at a2 ⊢
      exact (h.symm.move_left hH hi (adj hu _ _ k3.symm) (adj hu _ _ k2) (adj hu _ _ k1) a2
        a1).symm

/-- If all three labels are equal to `S`, they remain equal to `S`, and the outputs at the vertex
of each token do not change. -/
theorem flat_reach (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {t : Fin 3 → V}
    (ht : Apart H t) {S : Set ι} (flat0 : ∀ i j : Fin 3, i ≠ j → D.agree (t i) (t j) = S) :
    ∀ u, Relation.ReflTransGen (Move H) t u →
      Apart H u ∧ (∀ i j : Fin 3, i ≠ j → D.agree (u i) (u j) = S) ∧ ∀ i, D.Same S (t i) (u i) := by
  have adj : ∀ {u : Fin 3 → V}, Apart H u → ∀ i j, i ≠ j → D.graph.Adj (u i) (u j) :=
    fun hu i j hij => (hH _ _).2 (hu i j hij)
  intro u hu
  induction hu with
  | refl => exact ⟨ht, flat0, fun i j hj l => rfl⟩
  | @tail u u' _ hm ih =>
    obtain ⟨hu, hf, hs⟩ := ih
    obtain ⟨hu', i, hi, hj⟩ := hm
    have k1 : i + 1 ≠ i := by fin_cases i <;> decide
    have k2 : i + 2 ≠ i := by fin_cases i <;> decide
    have k3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have a1 := adj hu' _ _ k1.symm
    have a2 := adj hu' _ _ k2.symm
    rw [hj _ k1] at a1
    rw [hj _ k2] at a2
    obtain ⟨f1, f2, f3⟩ := flat_move hH (hf _ _ k1.symm) (hf _ _ k2.symm) (hf _ _ k3) hi
      (adj hu _ _ k1.symm) (adj hu _ _ k2.symm) a1 a2
    refine ⟨hu', ?_, ?_⟩
    · intro a b hab
      have cases : ∀ a b : Fin 3, a ≠ b → (a = i ∧ b = i + 1) ∨ (a = i ∧ b = i + 2) ∨
          (b = i ∧ a = i + 1) ∨ (b = i ∧ a = i + 2) ∨ (a ≠ i ∧ b ≠ i) := by
        fin_cases i <;> decide
      rcases cases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb⟩
      · rw [hj _ k1]; exact f1
      · rw [hj _ k2]; exact f2
      · rw [D.agree_symm, hj _ k1]; exact f1
      · rw [D.agree_symm, hj _ k2]; exact f2
      · rw [hj _ ha, hj _ hb]; exact hf _ _ hab
    · intro a
      by_cases ha : a = i
      · subst ha; exact (hs a).trans f3
      · rw [hj _ ha]; exact hs a

theorem height_of_close {u : Fin 3 → V} (k : Fin 3) (hc : Close D (u (k + 1)) (u (k + 2)) (u k)) :
    D.agree (u k) (u (k + 1)) = D.agree (u k) (u (k + 2)) ∧
      D.agree (u k) (u (k + 1)) < D.agree (u (k + 1)) (u (k + 2)) := by
  refine ⟨?_, ?_⟩
  · rw [D.agree_symm (u k) (u (k + 1)), D.agree_symm (u k) (u (k + 2))]
    exact hc.eq
  · rw [D.agree_symm (u k) (u (k + 1))]
    exact hc.1

omit [Fintype κ] in
/-- The general theorem, for a graph on the words themselves. -/
theorem no_general {V α Q κ : Type*} {ι : Type} [Fintype κ] {D : WordData V ι α Q κ}
    {H : SimpleGraph V} (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) (h : General H) :
    False := by
  obtain ⟨t, ht, ⟨u, u', i, j, hij, hu, hu', he⟩, hb⟩ := h
  have adj : ∀ {u : Fin 3 → V}, Apart H u → ∀ i j, i ≠ j → D.graph.Adj (u i) (u j) :=
    fun hu i j hij => (hH _ _).2 (hu i j hij)
  have hk : ∀ k : Fin 3, Close D (t (k + 1)) (t (k + 2)) (t k) → False := fun k h0 =>
    hb k ⟨Set ι, inferInstance, D.agree, D.agree_symm, fun u hu =>
      height_of_close k (close_reach hH ht k h0 u hu).2⟩
  rcases close_or (adj ht 0 1 (by decide)) (adj ht 0 2 (by decide)) (adj ht 1 2 (by decide))
    with h | h | h | h
  · exact hk 2 h
  · exact hk 0 h
  · exact hk 1 h
  · obtain ⟨S, hS⟩ : ∃ S, S = D.agree (t 1) (t 2) := ⟨_, rfl⟩
    have flat0 : ∀ i j : Fin 3, i ≠ j → D.agree (t i) (t j) = S := by
      have f1 := h.1.trans hS.symm
      have f2 := h.2.trans hS.symm
      have s1 := (D.agree_symm (t 1) (t 0)).trans f1
      have s2 := (D.agree_symm (t 2) (t 0)).trans f2
      have s3 := (D.agree_symm (t 2) (t 1)).trans hS.symm
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact f1 | exact f2 | exact hS.symm | exact s1 |
          exact s2 | exact s3
    have a := (flat_reach hH ht flat0 u hu).2.2 i
    have b := (flat_reach hH ht flat0 u' hu').2.2 j
    rw [he] at a
    exact WordData.not_same_of_edge (adj ht i j hij) (flat0 i j hij) (a.trans b.symm)

end LongHoles
