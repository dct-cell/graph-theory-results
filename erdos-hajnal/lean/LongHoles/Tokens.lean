module

public import LongHoles.FourVertices
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Logic.Relation

/-!
# Three tokens

Three tokens are placed on pairwise nonadjacent vertices of a graph `H`. In each move one token
passes to an adjacent vertex, and the tokens must stay on distinct, pairwise nonadjacent vertices.
If the tokens can be permuted cyclically in this way, then the complement of `H` is not an induced
subgraph of the graph of a word model.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

/-- The three tokens are on distinct, pairwise nonadjacent vertices. -/
def Apart {V : Type*} (H : SimpleGraph V) (t : Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j → t i ≠ t j ∧ ¬ H.Adj (t i) (t j)

/-- One token moves along an edge of `H`, the others stay. -/
def Move {V : Type*} (H : SimpleGraph V) (t t' : Fin 3 → V) : Prop :=
  Apart H t' ∧ ∃ i, H.Adj (t i) (t' i) ∧ ∀ j, j ≠ i → t' j = t j

/-- Three tokens can be moved in such a way that each of them ends at the initial place of the
next one. -/
def TokensRotate {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ t : Fin 3 → V, Apart H t ∧ Relation.ReflTransGen (Move H) t (fun i => t (i + 1))

variable {V ι α Q κ : Type*} [Fintype κ] {D : WordData V ι α Q κ} {H : SimpleGraph V}

/-- If `x` and `x'` are adjacent in `H`, the label at `x'` is not smaller than the label at `x`. -/
theorem not_smaller (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {x x' y : V}
    (h : H.Adj x x') (e : D.graph.Adj x y) (e' : D.graph.Adj x' y) :
    ¬ D.agree x' y ⊂ D.agree x y := fun hs =>
  ((hH _ _).1 ((D.related_of_edge e.1 e subset_rfl).symm.edge e' hs).1).2 h.symm

/-- The label of `xy` strictly contains the labels of `xz` and `yz`. -/
def Close (D : WordData V ι α Q κ) (x y z : V) : Prop :=
  D.agree x z ⊂ D.agree x y ∧ D.agree y z ⊂ D.agree x y

theorem Close.symm {x y z : V} (h : Close D x y z) : Close D y x z := by
  refine ⟨?_, ?_⟩
  · rw [D.agree_symm y x]; exact h.2
  · rw [D.agree_symm y x]; exact h.1

theorem Close.not {x y z : V} (h : Close D x y z) : ¬ Close D y z x := fun h' => by
  have := h'.1
  rw [D.agree_symm y x] at this
  exact this.2 h.2.1

theorem chain {A B C : Set ι} (ab : A ⊆ B ∨ B ⊆ A) (ac : A ⊆ C ∨ C ⊆ A) (bc : B ⊆ C ∨ C ⊆ B)
    (h1 : A ∩ B ⊆ C) (h2 : A ∩ C ⊆ B) (h3 : B ∩ C ⊆ A) :
    (B ⊂ A ∧ C ⊂ A) ∨ (A ⊂ C ∧ B ⊂ C) ∨ (C ⊂ B ∧ A ⊂ B) ∨ (A = C ∧ B = C) := by
  rcases ab with ab | ab
  · have hAC : A ⊆ C := fun j hj => h1 ⟨hj, ab hj⟩
    rcases bc with bc | bc
    · have e : A = B := ab.antisymm fun j hj => h3 ⟨hj, bc hj⟩
      subst e
      rcases hAC.eq_or_ssubset with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨h, h⟩))
      · exact Or.inr (Or.inl ⟨h, h⟩)
    · have e : A = C := hAC.antisymm fun j hj => h3 ⟨bc hj, hj⟩
      subst e
      rcases ab.eq_or_ssubset with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h, h⟩))
  · have hBC : B ⊆ C := fun j hj => h1 ⟨ab hj, hj⟩
    rcases ac with ac | ac
    · have e : A = B := Set.Subset.antisymm (fun j hj => h2 ⟨hj, ac hj⟩) ab
      subst e
      rcases ac.eq_or_ssubset with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨h, h⟩))
      · exact Or.inr (Or.inl ⟨h, h⟩)
    · have e : B = C := hBC.antisymm fun j hj => h2 ⟨ac hj, hj⟩
      subst e
      rcases ab.eq_or_ssubset with h | h
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, rfl⟩))
      · exact Or.inl ⟨h, h⟩

/-- Either one label strictly contains the two others, or all three are equal. -/
theorem close_or {x y z : V} (hxy : D.graph.Adj x y) (hxz : D.graph.Adj x z)
    (hyz : D.graph.Adj y z) : Close D x y z ∨ Close D y z x ∨ Close D z x y ∨
      (D.agree x y = D.agree y z ∧ D.agree x z = D.agree y z) := by
  have c1 := WordData.comparable (D := D) (x := x) hyz
  have c2 := WordData.comparable (D := D) (x := y) hxz
  have c3 := WordData.comparable (D := D) (x := z) hxy
  have i1 := D.agree_inter x y z
  have i2 := D.agree_inter y x z
  have i3 := D.agree_inter z x y
  simp only [Close]
  rw [D.agree_symm y x] at c2 i2 ⊢
  rw [D.agree_symm z x] at c3 i3 ⊢
  rw [D.agree_symm z y] at c3 i3 ⊢
  exact chain c1 c2 c3 (i1.le.trans Set.inter_subset_right) (i2.le.trans Set.inter_subset_right)
    (i3.le.trans Set.inter_subset_right)

/-- A move of one of the two close tokens. -/
theorem Close.move_left (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {x x' y z : V}
    (h : Close D x y z) (hx : H.Adj x x') (hxy : D.graph.Adj x y) (hxz : D.graph.Adj x z)
    (hyz : D.graph.Adj y z) (hxy' : D.graph.Adj x' y) (hxz' : D.graph.Adj x' z) :
    Close D x' y z := by
  have n1 := not_smaller hH hx hxy hxy'
  have n2 := not_smaller hH hx hxz hxz'
  have n3 := not_smaller hH hx.symm hxz' hxz
  have hxzyz : D.agree x z = D.agree y z := by
    rcases close_or hxy hxz hyz with h' | h' | h' | h'
    · have := D.agree_inter x y z
      rwa [Set.inter_eq_right.mpr h'.1.1, Set.inter_eq_right.mpr h'.2.1] at this
    · exact absurd h' h.not
    · exact absurd h h'.not
    · exact h'.2
  rcases close_or hxy' hxz' hyz with h' | h' | h' | h'
  · exact h'
  · -- the label of `x'y` would be strictly smaller than the label of `xy`
    refine absurd ?_ n1
    have := h'.1
    rw [D.agree_symm y x'] at this
    exact this.trans h.2
  · refine absurd ?_ n3
    have := h'.1
    rw [D.agree_symm z y, D.agree_symm z x', ← hxzyz] at this
    exact this
  · exact absurd (h'.1 ▸ h.2) n1

/-- A move of the third token. -/
theorem Close.move_right (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {x y z z' : V}
    (h : Close D x y z) (hz : H.Adj z z') (hxy : D.graph.Adj x y) (hxz : D.graph.Adj x z)
    (hyz : D.graph.Adj y z) (hxz' : D.graph.Adj x z') (hyz' : D.graph.Adj y z') :
    Close D x y z' := by
  have n1 := not_smaller hH hz.symm hxz'.symm hxz.symm
  have n2 := not_smaller hH hz.symm hyz'.symm hyz.symm
  rw [D.agree_symm z x, D.agree_symm z' x] at n1
  rw [D.agree_symm z y, D.agree_symm z' y] at n2
  rcases close_or hxy hxz' hyz' with h' | h' | h' | h'
  · exact h'
  · refine absurd ?_ n2
    have := h'.1
    rw [D.agree_symm y x] at this
    exact h.2.trans this
  · refine absurd ?_ n1
    have := h'.2
    rw [D.agree_symm z' x] at this
    exact h.1.trans this
  · exact absurd (h'.1 ▸ h.2) n2

/-- If all three labels are equal, they remain equal, and the outputs of each token do not
change. -/
theorem flat_move (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {S : Set ι} {x x' y z : V}
    (e1 : D.agree x y = S) (e2 : D.agree x z = S) (e3 : D.agree y z = S) (hx : H.Adj x x')
    (hxy : D.graph.Adj x y) (hxz : D.graph.Adj x z) (hxy' : D.graph.Adj x' y)
    (hxz' : D.graph.Adj x' z) :
    D.agree x' y = S ∧ D.agree x' z = S ∧ D.Same S x x' := by
  have n1 := not_smaller hH hx hxy hxy'
  have n2 := not_smaller hH hx.symm hxy' hxy
  have n3 := not_smaller hH hx hxz hxz'
  have n4 := not_smaller hH hx.symm hxz' hxz
  have c1 := WordData.comparable (D := D) (x := y) hxz'
  have c2 := WordData.comparable (D := D) (x := z) hxy'
  rw [D.agree_symm y x', e3] at c1
  rw [D.agree_symm z x', D.agree_symm z y, e3] at c2
  rw [e1] at n1 n2
  rw [e2] at n3 n4
  have f1 : D.agree x' y = S := by
    rcases c1 with h | h
    · exact h.eq_or_ssubset.resolve_right n1
    · exact (h.eq_or_ssubset.resolve_right n2).symm
  have f2 : D.agree x' z = S := by
    rcases c2 with h | h
    · exact h.eq_or_ssubset.resolve_right n3
    · exact (h.eq_or_ssubset.resolve_right n4).symm
  have hS : D.valid S := e1 ▸ hxy.1
  refine ⟨f1, f2, ?_⟩
  rcases ((D.related_of_edge hS hxy e1.ge).trans
    (D.related_of_edge hS hxy' f1.ge).symm).same_or_edge hS with h | h
  · exact h
  · exact absurd hx ((hH _ _).1 h.1).2

/-- The three token theorem, for a graph on the words themselves. -/
theorem no_rotation (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) (h : TokensRotate H) :
    False := by
  obtain ⟨t, ht, hr⟩ := h
  have adj : ∀ {u : Fin 3 → V}, Apart H u → ∀ i j, i ≠ j → D.graph.Adj (u i) (u j) :=
    fun hu i j hij => (hH _ _).2 (hu i j hij)
  -- the close pair, if there is one, always consists of the same two tokens
  have key : ∀ k : Fin 3, ∀ u, Relation.ReflTransGen (Move H) t u →
      Apart H u ∧ (Close D (t (k + 1)) (t (k + 2)) (t k) → Close D (u (k + 1)) (u (k + 2)) (u k)) := by
    intro k u hu
    induction hu with
    | refl => exact ⟨ht, id⟩
    | @tail u u' _ hm ih =>
      obtain ⟨hu, ih⟩ := ih
      obtain ⟨hu', i, hi, hj⟩ := hm
      refine ⟨hu', fun h0 => ?_⟩
      have h := ih h0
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
  have none : ∀ k : Fin 3, ¬ Close D (t (k + 1)) (t (k + 2)) (t k) := by
    intro k hk
    have h1 := (key k _ hr).2 hk
    have e : k + 2 + 1 = k := by fin_cases k <;> decide
    have e' : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
    simp only [e, e'] at h1
    exact hk.not h1
  -- so the three labels are equal
  obtain ⟨S, hS⟩ : ∃ S, S = D.agree (t 1) (t 2) := ⟨_, rfl⟩
  have flat : D.agree (t 0) (t 1) = S ∧ D.agree (t 0) (t 2) = S := by
    rcases close_or (adj ht 0 1 (by decide)) (adj ht 0 2 (by decide)) (adj ht 1 2 (by decide))
      with h | h | h | h
    · exact absurd h (none 2)
    · exact absurd h (none 0)
    · exact absurd h (none 1)
    · exact ⟨h.1.trans hS.symm, h.2.trans hS.symm⟩
  have flat0 : ∀ i j : Fin 3, i ≠ j → D.agree (t i) (t j) = S := by
    have s1 := (D.agree_symm (t 1) (t 0)).trans flat.1
    have s2 := (D.agree_symm (t 2) (t 0)).trans flat.2
    have s3 := (D.agree_symm (t 2) (t 1)).trans hS.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact flat.1 | exact flat.2 | exact hS.symm | exact s1 |
        exact s2 | exact s3
  have key2 : ∀ u, Relation.ReflTransGen (Move H) t u →
      Apart H u ∧ (∀ i j : Fin 3, i ≠ j → D.agree (u i) (u j) = S) ∧ ∀ i, D.Same S (t i) (u i) := by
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
  have h := (key2 _ hr).2.2 0
  exact WordData.not_same_of_edge (adj ht 0 1 (by decide)) flat.1 h

end LongHoles
