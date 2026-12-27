module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

/-!
# The two orders (Section 4.4)

Let `𝒜` be a family of disjoint sets `A` of coordinates. Every vertex is assigned one coordinate `j`
for each `A`, and `x j` lies in a short list which depends only on the coordinates on `A \ {j}`.
We discard the vertices with an exceptional value and group the others by their assigned
coordinates. The coordinates of the vertices in one class are specified in two opposite orders of
`𝒜`, and we multiply the two resulting bounds.
-/

@[expose] public section

open Finset

namespace ErdosHajnal.TwoOrders

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

/-- The restriction of a word to a coordinate set. -/
def view (S : Finset ι) (x : ι → α) : S → α := fun i => x i

/-- The number of distinct projections of a set of words. -/
def proj (W : Finset (ι → α)) (S : Finset ι) := #(W.image (view S))

/-- Words with the same projection as `x`. -/
def fiber (W : Finset (ι → α)) (S : Finset ι) (x : ι → α) :=
  W.filter fun y => view S y = view S x

variable {W U : Finset (ι → α)} {P T A E D R : Finset ι} {x y : ι → α}
variable {q r c k t : ℕ}

omit [DecidableEq ι] [DecidableEq α] in
lemma view_eq : view E x = view E y ↔ ∀ i ∈ E, x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

omit [DecidableEq ι] in
lemma mem_fiber : x ∈ fiber W E y ↔ x ∈ W ∧ view E x = view E y := mem_filter

omit [DecidableEq ι] in
lemma proj_pos (h : W.Nonempty) (E : Finset ι) : 0 < proj W E :=
  card_pos.mpr (h.image (view E))

lemma proj_le [Fintype α] (W : Finset (ι → α)) (E : Finset ι) :
    proj W E ≤ Fintype.card α ^ #E := by
  rw [← Fintype.card_coe E, ← Fintype.card_fun]
  exact card_le_univ _

/-- Count extensions of each prefix, allowing an integer scale factor. -/
lemma extend (h : ∀ x ∈ U, q * proj (fiber U P x) D ≤ r) :
    q * proj U (P ∪ D) ≤ r * proj U P := by
  let S := P ∪ D
  let f (z : S → α) : P → α := fun i => z ⟨i, mem_union_left _ i.property⟩
  let g (z : S → α) : D → α := fun i => z ⟨i, mem_union_right _ i.property⟩
  let F := U.image (view S)
  have hm : ∀ z ∈ F, f z ∈ U.image (view P) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x, hx, rfl⟩
  change q * #F ≤ r * proj U P
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  calc
    _ ≤ ∑ _z ∈ U.image (view P), r := by
      apply sum_le_sum
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      refine le_trans (Nat.mul_le_mul_left q ?_) (h x hx)
      apply card_le_card_of_injOn g
      · intro y hy
        obtain ⟨hy, hfy⟩ := mem_filter.mp hy
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨u, mem_fiber.mpr ⟨hu, hfy⟩, rfl⟩
      · intro y hy w hw hyw
        have hfw := (mem_filter.mp hy).2.trans (mem_filter.mp hw).2.symm
        funext i
        rcases mem_union.mp i.property with hi | hi
        · exact congrFun (show f y = f w from hfw) ⟨i, hi⟩
        · exact congrFun hyw ⟨i, hi⟩
    _ = r * proj U P := by simp [proj, mul_comm]

lemma extend_free [Fintype α] (W : Finset (ι → α)) (P D : Finset ι) :
    proj W (P ∪ D) ≤ Fintype.card α ^ #D * proj W P := by
  simpa using extend (q := 1) (U := W) (P := P) (D := D)
    (r := Fintype.card α ^ #D) (fun x _ => by simpa using proj_le (fiber W P x) D)

variable [Fintype α]

/-- Reading block A after a witness j (or containing it) saves a factor c. -/
def Saving (U : Finset (ι → α)) (R A : Finset ι) (c : ℕ) : Prop :=
  ∃ j ∈ R, ∀ P : Finset ι, j ∈ P ∪ A →
    c * proj U (P ∪ A) ≤ Fintype.card α ^ #A * proj U P

lemma two_sided (hp : P ∪ T = R) (ha : A ⊆ T) (hs : Saving U R A c) :
    c * proj U (P ∪ A) * proj U T ≤
      Fintype.card α ^ (2 * #A) * proj U P * proj U (T \ A) := by
  obtain ⟨j, hj, h⟩ := hs
  have e : (T \ A) ∪ A = T := by rw [union_comm, union_sdiff_of_subset ha]
  have h1 := extend_free U P A
  have h2 := extend_free U (T \ A) A
  rw [e] at h2
  rw [two_mul, pow_add]
  by_cases hjp : j ∈ P
  · have hl := Nat.mul_le_mul (h P (mem_union_left _ hjp)) h2
    convert hl using 1; ring
  · have hjt : j ∈ T := (mem_union.mp (hp ▸ hj : j ∈ P ∪ T)).resolve_left hjp
    have hr := h (T \ A) (by rw [e]; exact hjt)
    rw [e] at hr
    have hl := Nat.mul_le_mul h1 hr
    convert hl using 1 <;> ring

/-- Given a block and a missing coordinate, a list is indexed by all other
revealed letters of the block. -/
abbrev Lists (ι α : Type*) [DecidableEq ι] :=
  ∀ A : Finset ι, ∀ j : ι, (↥(A.erase j) → α) → Finset α

variable (H : Lists ι α) {j : ι} {B : ℕ}

/-- The assignments on which the list contains a specified letter. -/
def patterns (A : Finset ι) (j : ι) (v : α) :=
  univ.filter fun z => v ∈ H A j z

/-- Letters occurring in too many lists. -/
def exceptional (A : Finset ι) (j : ι) (c : ℕ) :=
  univ.filter fun v => Fintype.card α ^ #(A.erase j) < c * #(patterns H A j v)

lemma patterns_sum (hB : ∀ z, #(H A j z) ≤ B) :
    ∑ v : α, #(patterns H A j v) ≤ Fintype.card α ^ #(A.erase j) * B := by
  calc
    _ = ∑ v : α, ∑ z : ↥(A.erase j) → α, if v ∈ H A j z then 1 else 0 := by
      simp [patterns]
    _ ≤ ∑ _z : ↥(A.erase j) → α, B := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      simpa using hB z
    _ = _ := by simp

lemma exceptional_card (A : Finset ι) (j : ι) (c : ℕ)
    (hB : ∀ z, #(H A j z) ≤ B) :
    #(exceptional H A j c) ≤ c * B := by
  by_cases he : (exceptional H A j c).Nonempty
  · let n := Fintype.card α ^ #(A.erase j)
    have key : #(exceptional H A j c) * n < c * (n * B) := by
      calc
        _ = ∑ _v ∈ exceptional H A j c, n := by simp
        _ < ∑ v ∈ exceptional H A j c, c * #(patterns H A j v) :=
          sum_lt_sum_of_nonempty he (fun _ hv => (mem_filter.mp hv).2)
        _ ≤ c * (n * B) := by
          rw [← mul_sum]
          apply Nat.mul_le_mul_left
          exact (sum_le_sum_of_subset (subset_univ _)).trans (patterns_sum H hB)
    by_contra! hl
    exact key.not_ge (by
      calc
        c * (n * B) = c * B * n := by ring
        _ ≤ _ := Nat.mul_le_mul_right n hl.le)
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
    exact Nat.zero_le _

lemma extend_inside (hj : j ∈ A) (hB : ∀ z, #(H A j z) ≤ B)
    (hs : ∀ x ∈ U, x j ∈ H A j (view (A.erase j) x)) :
    proj U A ≤ B * Fintype.card α ^ #(A.erase j) := by
  have eq : A.erase j ∪ {j} = A := by rw [union_comm, singleton_union, insert_erase hj]
  have he : 1 * proj U (A.erase j ∪ {j}) ≤ B * proj U (A.erase j) := by
    apply extend
    intro x _
    rw [one_mul]
    refine le_trans ?_ (hB (view (A.erase j) x))
    apply card_le_card_of_injOn (fun z : ↥({j} : Finset ι) → α => z ⟨j, mem_singleton_self _⟩)
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      obtain ⟨hy, heq⟩ := mem_fiber.mp hy
      rw [← heq]
      exact hs y hy
    · intro y _ u _ heq
      funext i
      obtain ⟨i, hi⟩ := i
      obtain rfl := mem_singleton.mp hi
      exact heq
  rw [one_mul, eq] at he
  exact he.trans (Nat.mul_le_mul_left B (proj_le U (A.erase j)))

lemma hit_saving (hj : j ∈ R) (hB : ∀ z, #(H A j z) ≤ B)
    (hm : c * B ≤ Fintype.card α)
    (hs : ∀ x ∈ U, x j ∈ H A j (view (A.erase j) x))
    (he : ∀ x ∈ U, x j ∉ exceptional H A j c) :
    Saving U R A c := by
  refine ⟨j, hj, ?_⟩
  intro P hjp
  apply extend
  intro x hx
  by_cases hjA : j ∈ A
  · have hu : proj (fiber U P x) A ≤ proj U A :=
      card_le_card (image_mono _ (show fiber U P x ⊆ U from filter_subset _ _))
    calc
      _ ≤ c * (B * Fintype.card α ^ #(A.erase j)) :=
        Nat.mul_le_mul_left _ (hu.trans (extend_inside H hjA hB hs))
      _ ≤ Fintype.card α * Fintype.card α ^ #(A.erase j) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hm
      _ = _ := by rw [mul_comm, ← pow_succ, card_erase_add_one hjA]
  · have hjP := (mem_union.mp hjp).resolve_right hjA
    have hcard : c * #(patterns H A j (x j)) ≤ Fintype.card α ^ #(A.erase j) := by
      by_contra! hh
      exact he x hx (mem_filter.mpr ⟨mem_univ _, hh⟩)
    rw [← erase_eq_of_notMem hjA]
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hcard
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hy, heq⟩ := mem_fiber.mp hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← view_eq.mp heq j hjP]
    exact hs y hy

variable {𝒜 : Finset (Finset ι)}

/-- A two-way count with P the processed prefix and T the unused coordinates. -/
lemma telescope_blocks (hu : U.Nonempty) (hs : ∀ A ∈ 𝒜, Saving U R A c)
    (hd : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hT : ∀ A ∈ 𝒜, A ⊆ T) (hp : P ∪ T = R) :
    c ^ #𝒜 * proj U R * proj U T ≤ Fintype.card α ^ (2 * #T) * proj U P := by
  induction 𝒜 using Finset.induction_on generalizing P T with
  | empty =>
    rw [card_empty, pow_zero, one_mul, two_mul, pow_add]
    have h1 := extend_free U P T
    rw [hp] at h1
    have hl := Nat.mul_le_mul h1 (proj_le U T)
    convert hl using 1; ring
  | insert A 𝒜 hA ih =>
    have ha := hT A (mem_insert_self _ _)
    have he : #(T \ A) + #A = #T := by
      rw [card_sdiff_of_subset ha, Nat.sub_add_cancel (card_le_card ha)]
    have h1 := two_sided hp ha (hs A (mem_insert_self _ _))
    have heq : P ∪ A ∪ (T \ A) = R := by
      rw [union_assoc, union_sdiff_of_subset ha, hp]
    have hT' : ∀ E ∈ 𝒜, E ⊆ T \ A := by
      intro E hE
      refine subset_sdiff.mpr ⟨hT E (mem_insert_of_mem hE), ?_⟩
      exact hd (mem_coe.mpr (mem_insert_of_mem hE)) (mem_coe.mpr (mem_insert_self _ _))
        (fun h => hA (h ▸ hE))
    have h2 := ih (fun E hE => hs E (mem_insert_of_mem hE))
      (hd.subset (coe_subset.mpr (subset_insert _ _))) hT' heq
    have hu' := Nat.mul_pos (proj_pos hu (P ∪ A)) (proj_pos hu (T \ A))
    apply Nat.le_of_mul_le_mul_right _ hu'
    have e : 2 * #T = 2 * #A + 2 * #(T \ A) := by omega
    rw [card_insert_of_notMem hA, pow_succ, e, pow_add]
    convert Nat.mul_le_mul h1 h2 using 1 <;> ring

lemma saving_bound_blocks (hu : U.Nonempty)
    (hinj : Set.InjOn (view (α := α) R) ↑U)
    (hs : ∀ A ∈ 𝒜, Saving U R A c)
    (hd : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hR : ∀ A ∈ 𝒜, A ⊆ R) :
    c ^ #𝒜 * #U ^ 2 ≤ Fintype.card α ^ (2 * #R) := by
  have h := telescope_blocks hu hs hd hR (empty_union R)
  have e : proj U R = #U := card_image_of_injOn hinj
  have h0 := proj_le U (∅ : Finset ι)
  rw [card_empty, pow_zero] at h0
  rw [e, mul_assoc, ← sq] at h
  exact h.trans (by simpa using Nat.mul_le_mul_left (Fintype.card α ^ (2 * #R)) h0)

variable (H : Lists ι α)

private lemma scaled_union' {β γ : Type*} [DecidableEq γ] (s : Finset β)
    (f : β → Finset γ) {d n : ℕ} (h : ∀ i ∈ s, d * #(f i) ≤ n) :
    d * #(s.biUnion f) ≤ #s * n := by
  calc
    _ ≤ d * ∑ i ∈ s, #(f i) := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _i ∈ s, n := by rw [mul_sum]; exact sum_le_sum h
    _ = _ := by simp

/-- The words with a letter that occurs in too many lists. -/
def errorsIn [Fintype ι] (W : Finset (ι → α)) (R : Finset ι) (𝒜 : Finset (Finset ι)) (c : ℕ) :=
  𝒜.biUnion fun A => R.biUnion fun j =>
    (exceptional H A j c).biUnion fun v => W.filter fun x => x j = v

lemma errorsIn_bound [Fintype ι] {D : ℕ}
    (hmarg : ∀ j ∈ R, ∀ v, D * #{x ∈ W | x j = v} ≤ #W)
    (hB : ∀ A ∈ 𝒜, ∀ j ∈ R, ∀ z, #(H A j z) ≤ B)
    (hex : 4 * #𝒜 * #R * c * B ≤ D) (hd : 0 < D) :
    4 * #(errorsIn H W R 𝒜 c) ≤ #W := by
  have h : D * #(errorsIn H W R 𝒜 c) ≤ #𝒜 * (#R * (c * B * #W)) := by
    apply scaled_union'
    intro A ha
    apply scaled_union'
    intro j hj
    refine le_trans ?_ (Nat.mul_le_mul_right #W (exceptional_card H A j c (hB A ha j hj)))
    exact scaled_union' _ _ (fun v _ => hmarg j hj v)
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ = 4 * (D * #(errorsIn H W R 𝒜 c)) := by ring
    _ ≤ 4 * (#𝒜 * (#R * (c * B * #W))) := Nat.mul_le_mul_left _ h
    _ = 4 * #𝒜 * #R * c * B * #W := by ring
    _ ≤ D * #W := Nat.mul_le_mul_right _ hex

/-- The other words that hit a list at every prescribed coordinate. -/
def fixedIn [Fintype ι] (W : Finset (ι → α)) (R : Finset ι) (𝒜 : Finset (Finset ι)) (c : ℕ) (σ : ↥𝒜 → ↥R) :=
  W.filter fun x => ∀ A : ↥𝒜,
    x (σ A) ∈ H A (σ A) (view (A.val.erase (σ A)) x) ∧
    x (σ A) ∉ exceptional H A (σ A) c

lemma fixedIn_bound [Fintype ι]
    (hinj : Set.InjOn (view (α := α) R) ↑W)
    (hB : ∀ A ∈ 𝒜, ∀ j ∈ R, ∀ z, #(H A j z) ≤ B)
    (hm : c * B ≤ Fintype.card α)
    (hd : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hR : ∀ A ∈ 𝒜, A ⊆ R)
    (σ : ↥𝒜 → ↥R) :
    c ^ #𝒜 * #(fixedIn H W R 𝒜 c σ) ^ 2 ≤ Fintype.card α ^ (2 * #R) := by
  by_cases he : (fixedIn H W R 𝒜 c σ).Nonempty
  · have hs : fixedIn H W R 𝒜 c σ ⊆ W := filter_subset _ _
    refine saving_bound_blocks he (hinj.mono (coe_subset.mpr hs)) ?_ hd hR
    intro A ha
    let a : ↥𝒜 := ⟨A, ha⟩
    refine hit_saving H (σ a).property (hB A ha (σ a) (σ a).property) hm ?_ ?_
    · exact fun _ hx => ((mem_filter.mp hx).2 a).1
    · exact fun _ hx => ((mem_filter.mp hx).2 a).2
  · simp [not_nonempty_iff_eq_empty.mp he]

private lemma small_union' {β γ : Type*} [Fintype β] [DecidableEq γ] (f : β → Finset γ)
    {L N M : ℕ} (hcnt : ∀ i, L * #(f i) ^ 2 ≤ M)
    (hsmall : (4 * Fintype.card β) ^ 2 * M < L * N ^ 2) :
    4 * #(univ.biUnion f) < N := by
  by_cases hb : (univ : Finset β).Nonempty
  · obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun i => #(f i)) hb
    have hu := card_biUnion_le_card_mul univ f #(f i) hmax
    rw [card_univ] at hu
    by_contra! h
    have h' := h.trans (Nat.mul_le_mul_left 4 hu)
    apply hsmall.not_ge
    calc
      _ ≤ L * (4 * (Fintype.card β * #(f i))) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)
      _ = (4 * Fintype.card β) ^ 2 * (L * #(f i) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hcnt i)
  · simp [not_nonempty_iff_eq_empty.mp hb]
    by_contra! h
    have e : N = 0 := by omega
    simp [e] at hsmall

/-- Fewer than half of the words hit some list in every one of the disjoint blocks. -/
theorem few_hits_blocks [Fintype ι] {D : ℕ}
    (hinj : Set.InjOn (view (α := α) R) ↑W)
    (hd : (𝒜 : Set (Finset ι)).PairwiseDisjoint id) (hR : ∀ A ∈ 𝒜, A ⊆ R)
    (hmarg : ∀ j ∈ R, ∀ v, D * #{x ∈ W | x j = v} ≤ #W)
    (hB : ∀ A ∈ 𝒜, ∀ j ∈ R, ∀ z, #(H A j z) ≤ B)
    (hm : c * B ≤ Fintype.card α)
    (hex : 4 * #𝒜 * #R * c * B ≤ D) (hD : 0 < D)
    (hsmall : (4 * #R ^ #𝒜) ^ 2 * Fintype.card α ^ (2 * #R) < c ^ #𝒜 * #W ^ 2)
    (hu : U ⊆ W)
    (hs : ∀ x ∈ U, ∀ A ∈ 𝒜, ∃ j ∈ R, x j ∈ H A j (view (A.erase j) x)) :
    2 * #U < #W := by
  have he := errorsIn_bound H hmarg hB hex hD
  have hf : 4 * #(univ.biUnion (fixedIn H W R 𝒜 c)) < #W := by
    apply small_union' _ (fixedIn_bound H hinj hB hm hd hR)
    simpa only [Fintype.card_fun, Fintype.card_coe] using hsmall
  have hsub : U ⊆ errorsIn H W R 𝒜 c ∪ univ.biUnion (fixedIn H W R 𝒜 c) := by
    intro x hx
    by_cases hx' : x ∈ errorsIn H W R 𝒜 c
    · exact mem_union_left _ hx'
    have hw : ∀ A : ↥𝒜, ∃ j : ↥R, x j ∈ H A j (view (A.val.erase j) x) := by
      intro A
      obtain ⟨j, hj, hjx⟩ := hs x hx A A.property
      exact ⟨⟨j, hj⟩, hjx⟩
    let σ := fun a => Classical.choose (hw a)
    refine mem_union_right _ (mem_biUnion.mpr ⟨σ, mem_univ _, mem_filter.mpr ⟨hu hx, ?_⟩⟩)
    intro a
    refine ⟨Classical.choose_spec (hw a), fun hexc => hx' ?_⟩
    exact mem_biUnion.mpr ⟨a, a.property, mem_biUnion.mpr ⟨σ a, (σ a).property,
      mem_biUnion.mpr ⟨x (σ a), hexc, mem_filter.mpr ⟨hu hx, rfl⟩⟩⟩⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- A set with at least `k * t` elements contains `t` disjoint sets with `k` elements. -/
theorem exists_blocks (R : Finset ι) {k : ℕ} (hk : 0 < k) (t : ℕ) (h : k * t ≤ #R) :
    ∃ 𝒜 : Finset (Finset ι), #𝒜 = t ∧ (𝒜 : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ A ∈ 𝒜, A ⊆ R ∧ #A = k := by
  induction t generalizing R with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq (show k ≤ #R by omega)
    obtain ⟨𝒜, h1, h2, h3⟩ := ih (R \ A) (by rw [card_sdiff_of_subset hA]; omega)
    have hnot : A ∉ 𝒜 := by
      intro hh
      have hs := (h3 A hh).1
      have he : A = ∅ := by
        refine eq_empty_of_forall_notMem fun i hi => ?_
        exact (mem_sdiff.mp (hs hi)).2 hi
      rw [he, card_empty] at hAk
      omega
    refine ⟨insert A 𝒜, by rw [card_insert_of_notMem hnot, h1], ?_, ?_⟩
    · rw [coe_insert]
      refine h2.insert fun E hE _ => ?_
      exact disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp ((h3 E hE).1 hi')).2 hi
    · intro E hE
      rcases mem_insert.mp hE with rfl | hE
      · exact ⟨hA, hAk⟩
      · exact ⟨(h3 E hE).1.trans sdiff_subset, (h3 E hE).2⟩

end ErdosHajnal.TwoOrders
