module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Counting the vertices of `W₁` (proof of Proposition 3.3)

Let `A₁, …, A_t` be disjoint sets of coordinates. By Lemma 4.4 every vertex of `W₁` is assigned one
coordinate `j` for each `A_i` such that, among the vertices assigned `j`, fixing the coordinates on
`A_i \ {j}` leaves fewer than `B` values of `x j`. We discard the vertices with an exceptional value
and group the others into classes according to their assigned coordinates. The coordinates of the
vertices in one class are specified in two opposite orders, and every `A_i` saves a factor `B ^ 2`
in at least one of them.

The paper chooses the better order for each class. Here the bounds for the two orders are
multiplied, which bounds the square of the size of a class, and the classes are added up with the
Cauchy–Schwarz inequality. The coordinates outside the sets `A_i` are specified last in the first
order and first in the second one, whereas the paper specifies them first in both.
-/

@[expose] public section

open Finset Function

namespace ErdosHajnal.TwoOrders

variable {d m t B : ℕ}

/-- If there are at least `t * k` coordinates outside `I`, then there are disjoint sets
`A₁, …, A_t` of `k` such coordinates each. -/
theorem exists_blocks (I : Finset (Fin d)) {k : ℕ} (h : t * k + #I ≤ d) :
    ∃ A : Fin t → Finset (Fin d), Pairwise (Disjoint on A) ∧
      ∀ i, Disjoint I (A i) ∧ #(A i) = k := by
  obtain ⟨e⟩ : Nonempty (Fin t × Fin k ↪ ↥Iᶜ) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_coe, card_compl]
    simp only [Fintype.card_fin]
    omega)
  let f (i : Fin t) : Fin k ↪ Fin d :=
    ⟨fun b => e (i, b), fun b b' h => by simpa using e.injective (Subtype.ext h)⟩
  refine ⟨fun i => univ.map (f i), fun i i' hi => ?_, fun i => ⟨?_, by simp⟩⟩
  · refine disjoint_left.2 fun l hl hl' => hi ?_
    obtain ⟨b, -, rfl⟩ := mem_map.1 hl
    obtain ⟨b', -, h⟩ := mem_map.1 hl'
    exact (congrArg Prod.fst (e.injective (Subtype.ext h))).symm
  · refine disjoint_right.2 fun l hl => ?_
    obtain ⟨b, -, rfl⟩ := mem_map.1 hl
    exact mem_compl.1 (e (i, b)).2

/-- The number of choices on the coordinates in `S` for the vertices in `U`. -/
def choicesOn (U : Finset (Fin d → Fin m)) (S : Finset (Fin d)) : ℕ := #(U.image S.restrict)

variable {U V : Finset (Fin d → Fin m)} {P A : Finset (Fin d)} {j : Fin d}

lemma choicesOn_mono (h : U ⊆ V) (S : Finset (Fin d)) : choicesOn U S ≤ choicesOn V S :=
  card_le_card (image_subset_image h)

lemma choicesOn_le (U : Finset (Fin d → Fin m)) (S : Finset (Fin d)) : choicesOn U S ≤ m ^ #S := by
  simpa [choicesOn] using card_le_univ (U.image S.restrict)

/-- If fixing the coordinates on `P` leaves at most `r` choices on `A`, then there are at most `r`
times as many choices on `P ∪ A` as on `P`. -/
lemma choicesOn_union_le {r : ℕ}
    (h : ∀ x ∈ U, choicesOn {y ∈ U | ∀ l ∈ P, y l = x l} A ≤ r) :
    choicesOn U (P ∪ A) ≤ r * choicesOn U P := by
  let p : (↥(P ∪ A) → Fin m) → ↥P → Fin m := fun z l => z ⟨l, mem_union_left A l.2⟩
  let q : (↥(P ∪ A) → Fin m) → ↥A → Fin m := fun z l => z ⟨l, mem_union_right P l.2⟩
  have hp : ∀ z ∈ U.image (P ∪ A).restrict, p z ∈ U.image P.restrict :=
    forall_mem_image.2 fun x hx => mem_image_of_mem P.restrict hx
  refine card_le_mul_card_image_of_maps_to hp r (forall_mem_image.2 fun x hx => ?_)
  refine (card_le_card_of_injOn q ?_ ?_).trans (h x hx)
  · intro z hz
    obtain ⟨hz, hzx⟩ := mem_filter.1 hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    exact mem_image_of_mem _ (mem_filter.2 ⟨hy, fun l hl => congrFun hzx ⟨l, hl⟩⟩)
  · intro z hz z' hz' hA
    have hP := (mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm
    funext ⟨l, hl⟩
    exact (mem_union.1 hl).elim (fun hl => congrFun hP ⟨l, hl⟩) fun hl => congrFun hA ⟨l, hl⟩

lemma choicesOn_union_le_pow (U : Finset (Fin d → Fin m)) (P A : Finset (Fin d)) :
    choicesOn U (P ∪ A) ≤ m ^ #A * choicesOn U P :=
  choicesOn_union_le fun _ _ => choicesOn_le _ A

/-- The exceptional values of `x j`, where `V` is the set of vertices assigned `j` for `A`. They
occur in more than `m ^ #A / B ^ 2` of the pairs consisting of the coordinates on `A` and `x j`. -/
def exceptional (V : Finset (Fin d → Fin m)) (A : Finset (Fin d)) (j : Fin d) (B : ℕ) :
    Finset (Fin m) :=
  {u | m ^ #A / B ^ 2 < choicesOn {x ∈ V | x j = u} A}

section Assigned

/-! In this section `V` is the set of vertices assigned `j` for `A`, and `hV` is the conclusion of
Lemma 4.4. -/

variable (hB : 0 < B)
  (hV : ∀ z : Fin d → Fin m, #({x ∈ V | ∀ l ∈ A.erase j, x l = z l}.image fun x => x j) < B)
include hB hV

/-- At most `B ^ 3` values are exceptional, since there are at most `B * m ^ #A` pairs. -/
lemma card_exceptional_le (hj : j ∉ A) : #(exceptional V A j B) ≤ B ^ 3 := by
  -- count the pairs with an exceptional value
  have h : #(exceptional V A j B) * (m ^ #A / B ^ 2 + 1) ≤ choicesOn V A * B := by
    refine card_mul_le_card_mul (fun u z => ∃ x ∈ V, x j = u ∧ A.restrict x = z)
      (fun u hu => ?_) (forall_mem_image.2 fun y hy => ?_)
    · refine (mem_filter.1 hu).2.trans_le (card_le_card (image_subset_iff.2 fun x hx => ?_))
      obtain ⟨hx, hxu⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_image_of_mem _ hx, x, hx, hxu, rfl⟩
    · refine (card_le_card fun u hu => ?_).trans (hV y).le
      obtain ⟨-, x, hx, rfl, hxy⟩ := mem_filter.1 hu
      rw [erase_eq_of_notMem hj]
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, fun l hl => congrFun hxy ⟨l, hl⟩⟩, rfl⟩
  by_contra! hlt
  refine h.not_gt ?_
  calc
    choicesOn V A * B ≤ m ^ #A * B := by gcongr; exact choicesOn_le V A
    _ ≤ B ^ 2 * (m ^ #A / B ^ 2 + 1) * B := by
      gcongr; exact (Nat.lt_mul_div_succ _ (by positivity)).le
    _ = B ^ 3 * (m ^ #A / B ^ 2 + 1) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos _)

/-- If `j ∈ A`, we can choose the coordinates on `A \ {j}` first. This gives at most
`m ^ (#A - 1) * B ≤ m ^ #A / B ^ 2` choices on `A`. -/
lemma choicesOn_le_of_mem (hm : B ^ 2 * B ≤ m) (hj : j ∈ A) :
    choicesOn V A ≤ m ^ #A / B ^ 2 := by
  have h : choicesOn V (A.erase j ∪ {j}) ≤ B * choicesOn V (A.erase j) := by
    refine choicesOn_union_le fun x _ => ?_
    have e : ({j} : Finset (Fin d)).restrict = (fun u _ => u) ∘ fun x : Fin d → Fin m => x j := by
      funext x ⟨i, hi⟩
      obtain rfl := mem_singleton.1 hi
      rfl
    rw [choicesOn, e, ← image_image]
    exact card_image_le.trans (hV x).le
  rw [union_comm, singleton_union, insert_erase hj] at h
  rw [Nat.le_div_iff_mul_le (by positivity)]
  calc
    choicesOn V A * B ^ 2 ≤ B * m ^ #(A.erase j) * B ^ 2 := by
      gcongr; exact h.trans (by gcongr; exact choicesOn_le _ _)
    _ = B ^ 2 * B * m ^ #(A.erase j) := by ring
    _ ≤ m * m ^ #(A.erase j) := by gcongr
    _ = m ^ #A := by rw [← pow_succ', card_erase_add_one hj]

/-- Let `U` consist of vertices assigned `j` for `A`, without exceptional values if `j ∉ A`. If
`j ∈ P ∪ A`, then the coordinates on `P` leave at most `m ^ #A / B ^ 2` choices on `A`. -/
lemma saving (hm : B ^ 2 * B ≤ m) (hU : U ⊆ V)
    (hex : j ∉ A → ∀ x ∈ U, x j ∉ exceptional V A j B) (hP : j ∈ P ∪ A) :
    B ^ 2 * choicesOn U (P ∪ A) ≤ m ^ #A * choicesOn U P := by
  have h : choicesOn U (P ∪ A) ≤ m ^ #A / B ^ 2 * choicesOn U P := by
    refine choicesOn_union_le fun x hx => ?_
    by_cases hj : j ∈ A
    · exact (choicesOn_mono ((filter_subset _ _).trans hU) A).trans
        (choicesOn_le_of_mem hB hV hm hj)
    · have hxj : choicesOn {y ∈ V | y j = x j} A ≤ m ^ #A / B ^ 2 := by
        simpa [exceptional] using hex hj x hx
      refine (choicesOn_mono (fun y hy => ?_) A).trans hxj
      obtain ⟨hy, hyx⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨hU hy, hyx j ((mem_union.1 hP).resolve_right hj)⟩
  calc
    _ ≤ B ^ 2 * (m ^ #A / B ^ 2) * choicesOn U P := by rw [mul_assoc]; gcongr
    _ ≤ _ := by gcongr; exact Nat.mul_div_le _ _

end Assigned

/-- The two orders for a class `U` with the assigned coordinates `s i`. In the first order the
coordinates outside `T` are already specified, and the sets `A i` with `i ∈ E` follow one after
another. The second order specifies the coordinates in `T` and has these sets at the end, in the
opposite order. If `s i ∉ A i`, then the coordinate `s i` is known on reaching `A i` in the second
order if `s i ∈ T` and in the first order otherwise. -/
lemma two_orders {A : Fin t → Finset (Fin d)} {s : Fin t → Fin d}
    (hA : Pairwise (Disjoint on A))
    (h : ∀ i P, s i ∈ P ∪ A i → B ^ 2 * choicesOn U (P ∪ A i) ≤ m ^ #(A i) * choicesOn U P)
    (E : Finset (Fin t)) (T : Finset (Fin d)) (hT : ∀ i ∈ E, A i ⊆ T) :
    (B ^ 2) ^ #E * choicesOn U univ * choicesOn U T ≤ m ^ (2 * #T) * choicesOn U Tᶜ := by
  induction E using Finset.induction_on generalizing T with
  | empty =>
    have h1 := choicesOn_union_le_pow U Tᶜ T
    rw [union_comm, union_compl] at h1
    calc
      _ = choicesOn U univ * choicesOn U T := by simp
      _ ≤ m ^ #T * choicesOn U Tᶜ * m ^ #T := by gcongr; exact choicesOn_le U T
      _ = _ := by ring
  | insert i E hi ih =>
    have hiT : A i ⊆ T := hT i (mem_insert_self i E)
    have ih := ih (T \ A i) fun k hk => subset_sdiff.2
      ⟨hT k (mem_insert_of_mem hk), hA (ne_of_mem_of_not_mem hk hi)⟩
    rw [show (T \ A i)ᶜ = Tᶜ ∪ A i by ext; simp [imp_iff_or_not, or_comm]] at ih
    have e : T ∪ A i = T := union_eq_left.2 hiT
    obtain ⟨b, c, hbc, hb, hc⟩ : ∃ b c, b * c = B ^ 2 ∧
        b * choicesOn U (Tᶜ ∪ A i) ≤ m ^ #(A i) * choicesOn U Tᶜ ∧
        c * choicesOn U T ≤ m ^ #(A i) * choicesOn U (T \ A i) := by
      by_cases hs : s i ∈ T
      · exact ⟨1, B ^ 2, one_mul _, by simpa using choicesOn_union_le_pow U Tᶜ (A i),
          by simpa [e, hs] using h i (T \ A i)⟩
      · exact ⟨B ^ 2, 1, mul_one _, h i Tᶜ (by simp [hs]),
          by simpa [e] using choicesOn_union_le_pow U (T \ A i) (A i)⟩
    rw [card_insert_of_notMem hi, ← card_sdiff_add_card_eq_card hiT, ← hbc]
    rw [← hbc] at ih
    calc
      _ = b * ((b * c) ^ #E * choicesOn U univ * (c * choicesOn U T)) := by ring
      _ ≤ b * ((b * c) ^ #E * choicesOn U univ * (m ^ #(A i) * choicesOn U (T \ A i))) := by
        gcongr
      _ = m ^ #(A i) * b * ((b * c) ^ #E * choicesOn U univ * choicesOn U (T \ A i)) := by ring
      _ ≤ m ^ #(A i) * b * (m ^ (2 * #(T \ A i)) * choicesOn U (Tᶜ ∪ A i)) :=
        Nat.mul_le_mul_left _ ih
      _ = m ^ #(A i) * m ^ (2 * #(T \ A i)) * (b * choicesOn U (Tᶜ ∪ A i)) := by ring
      _ ≤ m ^ #(A i) * m ^ (2 * #(T \ A i)) * (m ^ #(A i) * choicesOn U Tᶜ) := by gcongr
      _ = _ := by ring

/-- The last display in the proof of Proposition 3.3, squared:
`|W₀| / 2 ≤ d ^ t * m ^ d * (B ^ (-2)) ^ (t / 2)`.
Here `σ i x` is the coordinate assigned to `x` for `A i`, `hσI` and `hσ` are the conclusion of
Lemma 4.4, and `hfreq` is Proposition 4.2(b). -/
theorem card_sq_le {I : Finset (Fin d)} {A : Fin t → Finset (Fin d)}
    {σ : Fin t → (Fin d → Fin m) → Fin d} {W₀ W₁ : Finset (Fin d → Fin m)}
    (hA : Pairwise (Disjoint on A)) (hσI : ∀ i, ∀ x ∈ W₁, σ i x ∉ I)
    (hσ : ∀ i j, ∀ z : Fin d → Fin m,
      #((W₁.filter fun x => σ i x = j ∧ ∀ l ∈ (A i).erase j, x l = z l).image fun x => x j) < B)
    (hfreq : ∀ j ∉ I, ∀ u, B ^ 4 * #{x ∈ W₀ | x j = u} ≤ #W₀) (hW₁ : W₁ ⊆ W₀)
    (h34 : 3 * #W₀ ≤ 4 * #W₁) (hB : 0 < B) (hm : B ^ 2 * B ≤ m)
    (hex : 4 * t * d * B ^ 2 * B ≤ B ^ 4) :
    (B ^ 2) ^ t * #W₀ ^ 2 ≤ (2 * d ^ t) ^ 2 * m ^ (2 * d) := by
  -- the vertices assigned `j` for `A i`
  let V (i : Fin t) (j : Fin d) := {x ∈ W₁ | σ i x = j}
  have hV (i : Fin t) (j : Fin d) (z : Fin d → Fin m) :
      #({x ∈ V i j | ∀ l ∈ (A i).erase j, x l = z l}.image fun x => x j) < B := by
    simpa only [V, filter_filter] using hσ i j z
  -- the vertices with an exceptional value, which are discarded
  let X := univ.biUnion fun i => (I ∪ A i)ᶜ.biUnion fun j =>
    (exceptional (V i j) (A i) j B).biUnion fun u => {x ∈ W₀ | x j = u}
  have hX : #X ≤ t * (d * (B ^ 3 * (#W₀ / B ^ 4))) := by
    refine (card_biUnion_le_card_mul _ _ _ fun i _ => ?_).trans_eq (by rw [card_fin])
    refine (card_biUnion_le_card_mul _ _ _ fun j hj => ?_).trans
      (Nat.mul_le_mul_right _ (card_finset_fin_le _))
    have hj : j ∉ I ∧ j ∉ A i := by simpa using hj
    refine (card_biUnion_le_card_mul _ _ _ fun u _ => ?_).trans
      (Nat.mul_le_mul_right _ (card_exceptional_le hB (hV i j) hj.2))
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact hfreq j hj.1 u
  have hX' : 4 * #X ≤ #W₀ := by
    calc
      4 * #X ≤ 4 * (t * (d * (B ^ 3 * (#W₀ / B ^ 4)))) := by gcongr
      _ = 4 * t * d * B ^ 2 * B * (#W₀ / B ^ 4) := by ring
      _ ≤ B ^ 4 * (#W₀ / B ^ 4) := by gcongr
      _ ≤ #W₀ := Nat.mul_div_le _ _
  have hrem : #W₀ ≤ 2 * #(W₁ \ X) := by have := le_card_sdiff X W₁; omega
  -- one class
  let U (s : Fin t → Fin d) := {x ∈ W₁ \ X | (fun i => σ i x) = s}
  have hU (s : Fin t → Fin d) : (B ^ 2) ^ t * #(U s) ^ 2 ≤ m ^ (2 * d) := by
    have h := two_orders (U := U s) (s := s) (B := B) hA (fun i P => by
      refine saving hB (hV i (s i)) hm (fun x hx => ?_) fun hi x hx hxX => ?_ <;>
        obtain ⟨hxW, rfl⟩ := mem_filter.1 hx <;> obtain ⟨hxW, hX⟩ := mem_sdiff.1 hxW
      · exact mem_filter.2 ⟨hxW, rfl⟩
      · refine hX (mem_biUnion.2 ⟨i, mem_univ i, mem_biUnion.2 ⟨σ i x, ?_, mem_biUnion.2
          ⟨_, hxX, mem_filter.2 ⟨hW₁ hxW, rfl⟩⟩⟩⟩)
        simpa [hi] using hσI i x hxW) univ univ fun i _ => subset_univ _
    have h1 : choicesOn (U s) univ = #(U s) :=
      card_image_of_injective _ fun x y h => funext fun l => congrFun h ⟨l, mem_univ l⟩
    have h2 : choicesOn (U s) univᶜ ≤ 1 := by simpa using choicesOn_le (U s) univᶜ
    rw [h1, card_fin, card_fin, mul_assoc, ← sq] at h
    exact h.trans (by simpa using Nat.mul_le_mul_left _ h2)
  -- the sum over the classes
  calc
    _ ≤ (B ^ 2) ^ t * (2 * ∑ s, #(U s)) ^ 2 := by
      rw [← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]; gcongr
    _ = 4 * ((B ^ 2) ^ t * (∑ s, #(U s)) ^ 2) := by ring
    _ ≤ 4 * ((B ^ 2) ^ t * (d ^ t * ∑ s, #(U s) ^ 2)) := by
      gcongr
      simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun s => #(U s))
    _ = 4 * (d ^ t * ∑ s, (B ^ 2) ^ t * #(U s) ^ 2) := by rw [← mul_sum]; ring
    _ ≤ 4 * (d ^ t * (d ^ t * m ^ (2 * d))) := by
      gcongr
      simpa using sum_le_card_nsmul univ _ _ fun s _ => hU s
    _ = _ := by ring

end ErdosHajnal.TwoOrders
