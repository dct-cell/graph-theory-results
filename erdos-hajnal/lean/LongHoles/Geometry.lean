module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Word graphs and the local rules

This file isolates the geometric part of the construction. The coefficients can
be any distinct nonzero reals, and the alphabet of outputs can be any type
mapped into real coordinate space.
-/

@[expose] public section

namespace LongHoles

/-- The local conclusions used to exclude antiholes and to bound clique size. -/
structure LocalRules {V ι W : Type*} (G : SimpleGraph V) (S : V → V → Set ι)
    (w : V → V → W) : Prop where
  symm (x y : V) : S x y = S y x
  inter (x y z : V) : S x y ∩ S x z = S x y ∩ S y z
  comparable {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    S x y ⊆ S x z ∨ S x z ⊆ S x y
  nested {x y z : V} : G.Adj x y → G.Adj x z → S x y ⊂ S x z → G.Adj y z
  «split» {x y z : V} : G.Adj x y → G.Adj x z → S x y = S x z →
    w x y ≠ w x z → G.Adj y z
  «refine» {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z → S x y = S x z →
    w x y = w x z → S x y ⊂ S y z


noncomputable section

/-- A set of words with a fixed record of squared distances. All map entries
are defined on all arguments, but only admissible sets and coordinates outside
them are ever inspected. No independence or genericity assumption is made. -/
structure WordData (V ι α Q κ : Type*) [Fintype κ] where
  word : V → ι → α
  valid : Set ι → Prop
  outside : ∀ {S}, valid S → ∃ j, j ∉ S
  coeff : ι → ℝ
  coeff_ne : ∀ j, coeff j ≠ 0
  coeff_inj : Function.Injective coeff
  vec : Q → κ → ℝ
  f : Set ι → ι → α → Q
  fixed : ∀ {S}, valid S → ∀ j ∉ S, ∀ l ∉ S, ∀ x y : V,
    (∑ i, (vec (f S j (word x j)) i - vec (f S l (word x l)) i) ^ 2) =
    (∑ i, (vec (f S j (word y j)) i - vec (f S l (word y l)) i) ^ 2)

namespace WordData

variable {V ι α Q κ : Type*} [Fintype κ] (D : WordData V ι α Q κ)

/-- The coordinates where two words agree. -/
def agree (x y : V) : Set ι := {j | D.word x j = D.word y j}

/-- The vector associated to one output. -/
def value (S : Set ι) (x : V) (j : ι) : κ → ℝ := D.vec (D.f S j (D.word x j))

/-- Equality of the tuples on all admissible proper subsets. -/
def lower (S : Set ι) (x y : V) : Prop :=
  ∀ T, D.valid T → T ⊂ S → ∀ j ∉ T, D.f T j (D.word x j) = D.f T j (D.word y j)

/-- The linear difference constraint with a specified direction. -/
def along (S : Set ι) (x y : V) (w : κ → ℝ) : Prop :=
  ∀ j ∉ S, ∀ i, D.value S y j i - D.value S x j i = D.coeff j * w i

theorem agree_symm (x y : V) : D.agree x y = D.agree y x := by
  ext j
  exact eq_comm

theorem agree_inter (x y z : V) :
    D.agree x y ∩ D.agree x z = D.agree x y ∩ D.agree y z := by
  ext j
  exact ⟨fun h => ⟨h.1, Eq.trans (Eq.symm h.1) h.2⟩, fun h => ⟨h.1, Eq.trans h.1 h.2⟩⟩

/-- The graph of Definition 3. -/
def graph : SimpleGraph V where
  Adj x y := D.valid (D.agree x y) ∧ D.lower (D.agree x y) x y ∧
    ∃ w, w ≠ 0 ∧ D.along (D.agree x y) x y w
  symm := ⟨by
    rintro x y ⟨hs, hl, w, hw, he⟩
    rw [D.agree_symm y x]
    refine ⟨hs, fun T ht hts j hj => (hl T ht hts j hj).symm, -w, neg_ne_zero.mpr hw, ?_⟩
    intro j hj i
    rw [Pi.neg_apply, mul_neg, ← he j hj i, neg_sub]⟩
  loopless := ⟨by
    rintro x ⟨hs, _⟩
    obtain ⟨j, hj⟩ := D.outside hs
    exact hj rfl⟩

/-- For a nonedge there is no relevant direction; use zero in that case. -/
def direction (x y : V) : κ → ℝ := by
  classical
  exact if h : D.graph.Adj x y then h.2.2.choose else 0

variable {D} {x y z : V} {S : Set ι} {w : κ → ℝ}

theorem direction_spec (h : D.graph.Adj x y) :
    D.direction x y ≠ 0 ∧ D.along (D.agree x y) x y (D.direction x y) := by
  classical
  rw [direction, dite_eq_left h]
  exact h.2.2.choose_spec

theorem proper (h : D.graph.Adj x y) : D.agree x y ⊂ Set.univ := by
  obtain ⟨j, hj⟩ := D.outside h.1
  exact ⟨Set.subset_univ _, fun hs => hj (hs (Set.mem_univ j))⟩

private theorem ne_output (hw : w ≠ 0) (he : D.along S x y w) {j : ι} (hj : j ∉ S) :
    D.f S j (D.word x j) ≠ D.f S j (D.word y j) := by
  intro h
  apply hw
  funext i
  have hv : D.value S x j = D.value S y j := congrArg D.vec h
  have hi := he j hj i
  rw [hv, sub_self] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (D.coeff_ne j)

/-- A single coordinate outside the proposed set distinguishes the two
endpoints of every edge of that colour. -/
theorem color (D : WordData V ι α Q κ) (S : Set ι) (j : ι) (hj : j ∉ S) :
    ∃ c : V → Q, ∀ x y : V, D.graph.Adj x y → D.agree x y = S → c x ≠ c y := by
  refine ⟨fun x => D.f S j (D.word x j), ?_⟩
  rintro x y h rfl
  obtain ⟨w', hw', he⟩ := h.2.2
  exact ne_output hw' he hj

/-- Agreement on the prescribed set suffices. The nonzero direction forces
disagreement everywhere else. -/
theorem edge_of_cert (D : WordData V ι α Q κ) {x y : V} {S : Set ι} {w : κ → ℝ}
    (hs : D.valid S) (hg : S ⊆ D.agree x y) (hl : D.lower S x y) (hw : w ≠ 0)
    (he : ∀ j ∉ S, ∀ i : κ, D.value S y j i - D.value S x j i = D.coeff j * w i) :
    D.graph.Adj x y ∧ D.agree x y = S := by
  have e : D.agree x y = S := by
    refine Set.Subset.antisymm ?_ hg
    intro j hj
    by_contra hn
    exact ne_output (D := D) (x := x) (y := y) hw he hn (congrArg (D.f S j) hj)
  refine ⟨?_, e⟩
  change D.valid (D.agree x y) ∧ D.lower (D.agree x y) x y ∧
    ∃ w', w' ≠ 0 ∧ D.along (D.agree x y) x y w'
  rw [e]
  exact ⟨hs, hl, w, hw, he⟩

/-- Three distinct points of a line cannot lie on a single sphere. Multiplying
the two equations before subtracting removes the linear term. -/
private theorem line_sphere (v w : κ → ℝ) (hw : w ≠ 0) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h₁ : (∑ i, (v i + a * w i) ^ 2) = ∑ i, v i ^ 2)
    (h₂ : (∑ i, (v i + b * w i) ^ 2) = ∑ i, v i ^ 2) : False := by
  have hp : 0 < ∑ i, (w i) ^ 2 := by
    have hex : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (w j))
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have h : a * b * (a - b) * (∑ i, w i ^ 2) = 0 := by
    calc
      _ = b * ((∑ i, (v i + a * w i) ^ 2) - ∑ i, v i ^ 2)
          - a * ((∑ i, (v i + b * w i) ^ 2) - ∑ i, v i ^ 2) := by
            simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 0 := by rw [h₁, h₂]; ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)) hp.ne' h

/-- Lemma 4. No third word can copy two disagreeing coordinates from
opposite endpoints. The agreement set of that third word is unrestricted. -/
theorem no_mixing (h : D.graph.Adj x y) {j l : ι} (hj : j ∉ D.agree x y)
    (hl : l ∉ D.agree x y) (hzj : D.word z j = D.word x j)
    (hzl : D.word z l = D.word y l) : False := by
  have hjl : j ≠ l := by
    rintro rfl
    exact hj (hzj.symm.trans hzl)
  let S := D.agree x y
  obtain ⟨w', hw, he⟩ := h.2.2
  let v : κ → ℝ := fun i => D.value S x j i - D.value S x l i
  have hd (u : V) :
      (∑ i, (D.value S u j i - D.value S u l i) ^ 2) = ∑ i, v i ^ 2 :=
    D.fixed h.1 j hj l hl u x
  have hj' (i : κ) : D.value S y j i = D.coeff j * w' i + D.value S x j i :=
    sub_eq_iff_eq_add.mp (he j hj i)
  have hl' (i : κ) : D.value S y l i = D.coeff l * w' i + D.value S x l i :=
    sub_eq_iff_eq_add.mp (he l hl i)
  apply line_sphere v w' hw (D.coeff j - D.coeff l) (-D.coeff l)
    (sub_ne_zero.mpr (D.coeff_inj.ne hjl)) (neg_ne_zero.mpr (D.coeff_ne l))
  · intro e
    exact D.coeff_ne j (by rw [sub_eq_iff_eq_add.mp e, neg_add_cancel])
  · refine Eq.trans ?_ (hd y)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [hj', hl']
    ring
  · have ezj : D.value S z j = D.value S x j := by simp only [value, hzj]
    have ezl : D.value S z l = D.value S y l := by simp only [value, hzl]
    refine Eq.trans ?_ (hd z)
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [v]
    rw [ezj, ezl, hl']
    ring

/-- Lemma 5(i). -/
theorem comparable (hyz : D.graph.Adj y z) : D.agree x y ⊆ D.agree x z ∨ D.agree x z ⊆ D.agree x y := by
  by_cases h : D.agree x y ⊆ D.agree x z
  · exact Or.inl h
  obtain ⟨j, hj, hj'⟩ := Set.not_subset.mp h
  right
  intro l hl
  by_contra hl'
  exact no_mixing (z := x) hyz (j := j) (l := l)
    (fun e => hj' (Eq.trans hj e)) (fun e => hl' (Eq.trans hl (Eq.symm e))) hj hl

private theorem common_agreement (h : D.agree x y ⊆ D.agree x z) :
    D.agree x y ⊆ D.agree y z := fun _ e => Eq.trans (Eq.symm e) (h e)

/-- Lemma 5(ii). A larger agreement set forces all lower outputs to coincide. -/
theorem nested_edge (hy : D.graph.Adj x y) (hz : D.graph.Adj x z)
    (h : D.agree x y ⊂ D.agree x z) :
    D.graph.Adj y z ∧ D.agree y z = D.agree x y := by
  obtain ⟨w', hw, he⟩ := hy.2.2
  refine D.edge_of_cert hy.1 (common_agreement h.1) ?_ (neg_ne_zero.mpr hw) ?_
  · intro T ht hT j hj
    exact (hy.2.1 T ht hT j hj).symm.trans (hz.2.1 T ht (lt_trans hT h) j hj)
  · intro j hj i
    have hv : D.value (D.agree x y) x j = D.value (D.agree x y) z j :=
      congrArg D.vec (hz.2.1 _ hy.1 h j hj)
    rw [← hv, Pi.neg_apply, mul_neg, ← he j hj i, neg_sub]

private theorem equal_cert (hy : D.graph.Adj x y) (hz : D.graph.Adj x z)
    (h : D.agree x y = D.agree x z) :
    D.lower (D.agree x y) y z ∧
      D.along (D.agree x y) y z (D.direction x z - D.direction x y) := by
  have hl := hz.2.1
  have he := (direction_spec hz).2
  rw [← h] at hl he
  constructor
  · intro T ht hT j hj
    exact (hy.2.1 T ht hT j hj).symm.trans (hl T ht hT j hj)
  · intro j hj i
    rw [Pi.sub_apply, mul_sub, ← he j hj i, ← (direction_spec hy).2 j hj i]
    ring

/-- Lemma 5(iii). -/
theorem split_edge (hy : D.graph.Adj x y) (hz : D.graph.Adj x z)
    (h : D.agree x y = D.agree x z) (hne : D.direction x y ≠ D.direction x z) :
    D.graph.Adj y z ∧ D.agree y z = D.agree x y := by
  obtain ⟨hl, he⟩ := equal_cert hy hz h
  exact D.edge_of_cert hy.1 (common_agreement h.subset) hl (sub_ne_zero.mpr hne.symm) he

/-- The direction on any admissible set is unique. -/
theorem along_unique {w' : κ → ℝ} (hs : D.valid S)
    (he : D.along S x y w) (he' : D.along S x y w') : w = w' := by
  obtain ⟨j, hj⟩ := D.outside hs
  funext i
  exact mul_left_cancel₀ (D.coeff_ne j) ((he j hj i).symm.trans (he' j hj i))

/-- Lemma 5(iv). -/
theorem refine_edge (hy : D.graph.Adj x y) (hz : D.graph.Adj x z)
    (hyz : D.graph.Adj y z) (h : D.agree x y = D.agree x z)
    (heq : D.direction x y = D.direction x z) :
    D.agree x y ⊂ D.agree y z := by
  have hsub := common_agreement h.subset
  refine ⟨hsub, fun hback => ?_⟩
  have he := (equal_cert hy hz h).2
  rw [heq, sub_self, Set.Subset.antisymm hsub hback] at he
  exact (direction_spec hyz).1 (along_unique hyz.1 (direction_spec hyz).2 he)

/-- All local graph rules hold for every choice of the maps. -/
theorem rules (D : WordData V ι α Q κ) : LocalRules D.graph D.agree D.direction where
  symm := D.agree_symm
  inter := D.agree_inter
  comparable _ _ h := comparable h
  nested hy hz h := (nested_edge hy hz h).1
  «split» hy hz h hne := (split_edge hy hz h hne).1
  «refine» := refine_edge

end WordData

end

end LongHoles

