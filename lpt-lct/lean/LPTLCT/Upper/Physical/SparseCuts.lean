module

public import LPTLCT.Upper.Conditioning
public import LPTLCT.Upper.Rail.ExpandingPieces
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## A finite grouping criterion for rays

A label belongs to one group and has its own line. Its disjoint rays can
intersect rays of other labels. A passage is witnessed by two intersecting
rays. The conclusion records a small set of rays per prescribed pair of
groups. Available passages in this set cross every separating cut after
any two deletions, allowing different passages for different deletions.
-/

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J]

/-- The finite incidence data for one step of grouping. -/
structure Rays (labels : J → Finset Y) (line : Y → Finset V)
    (rays : Y → Finset (Finset V)) (w : V → ℕ) (g r : ℕ) : Prop where
  size : ∀ i, (labels i).card = g
  separate : ∀ i j, i ≠ j → Disjoint (labels i) (labels j)
  lines : ∀ i, ∀ y ∈ labels i, ∀ j, ∀ z ∈ labels j, y ≠ z → Disjoint (line y) (line z)
  degree : ∀ i, ∀ y ∈ labels i, (rays y).card ≤ r
  disjoint : ∀ i, ∀ y ∈ labels i, (rays y : Set (Finset V)).PairwiseDisjoint id
  heavy : ∀ i, ∀ y ∈ labels i, ∀ A ∈ rays y, r ≤ 4 * ∑ v ∈ A, w v
  many : ∀ i, g * r ≤ 3 * ∑ y ∈ labels i, (rays y).card

/-- An occurrence keeps its group, label and physical support. -/
abbrev Occurrence (J Y V : Type*) := J × Y × Finset V

def Valid (labels : J → Finset Y) (rays : Y → Finset (Finset V))
    (X : Finset J) (e : Occurrence J Y V) : Prop :=
  e.1 ∈ X ∧ e.2.1 ∈ labels e.1 ∧ e.2.2 ∈ rays e.2.1

/-- Even at a singleton endpoint the ray itself has to survive. -/
def Safe (line : Y → Finset V) (g : ℕ) (i j : J) (Z : Finset V)
    (e : Occurrence J Y V) : Prop :=
  Disjoint e.2.2 Z ∧ (1 < g ∨ (e.1 ≠ i ∧ e.1 ≠ j) → Disjoint (line e.2.1) Z)

/-- A small support for passages connecting two prescribed groups. The
oriented cut formulation permits arbitrary unions of the physical supports. -/
def Links (labels : J → Finset Y) (line : Y → Finset V) (rays : Y → Finset (Finset V))
    (g : ℕ) (X : Finset J) (bound : ℕ) (i j : J) : Prop :=
  ∃ S : Finset (Occurrence J Y V), S.card ≤ bound ∧
    (∀ e ∈ S, Valid labels rays X e) ∧
    ∀ Z : Finset V, Z.card ≤ 2 → ∀ q : J → Prop, q i → ¬q j →
      ∃ e ∈ S, ∃ f ∈ S, q e.1 ∧ ¬q f.1 ∧ ¬Disjoint e.2.2 f.2.2 ∧
        Safe line g i j Z e ∧ Safe line g i j Z f

end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Counting decreases on dyadic scales

A step in which at least a `1/A` fraction disappears spends one unit
of an integer budget on the scale containing the current count. All
other scale budgets are nonincreasing. This avoids logarithms of
quantities that may become zero.
-/

def scaleBudget (A h j : ℕ) := A * min h (2 ^ (j+1)) / 2 ^ j

def budget (A L h : ℕ) := ∑ j ∈ range (L+1), scaleBudget A h j

variable {A L h k : ℕ}

theorem scale_mono (A j : ℕ) (le : k ≤ h) : scaleBudget A k j ≤ scaleBudget A h j :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min_right _ le))

theorem budget_mono (A L : ℕ) (le : k ≤ h) : budget A L k ≤ budget A L h :=
  sum_le_sum fun j _ => scale_mono A j le

theorem budget_cap (A L h : ℕ) : budget A L h ≤ (L+1) * (2*A) := by
  have cap (j : ℕ) : scaleBudget A h j ≤ 2 * A := by
    unfold scaleBudget
    have le := Nat.mul_le_mul_left A (min_le_right h (2^(j+1)))
    calc
      _ ≤ A * 2^(j+1) / 2^j := Nat.div_le_div_right le
      _ = 2 * A := by
        rw [show A * 2^(j+1) = 2^j * (2*A) by ring]
        exact Nat.mul_div_cancel_left _ (by positivity)
  simpa only [budget,smul_eq_mul,card_range] using
    sum_le_card_nsmul (range (L+1)) (scaleBudget A h) (2*A) (fun j _ => cap j)

theorem budget_drop (pos : 0 < h) (cap : h ≤ 2 ^ L) (le : k ≤ h)
    (spent : A*k + h ≤ A*h) : budget A L k < budget A L h := by
  let j := Nat.log 2 h
  have b : 2^j ≤ h := Nat.pow_log_le_self 2 pos.ne'
  have c : h < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) h
  have ij : j ∈ range (L+1) := by
    have jl : j ≤ L := by
      exact (Nat.log_mono_right (b := 2) cap).trans_eq (Nat.log_pow (by decide) L)
    exact mem_range.mpr (Nat.lt_succ_of_le jl)
  apply sum_lt_sum (fun i _ => scale_mono A i le)
  refine ⟨j,ij,?_⟩
  unfold scaleBudget
  rw [min_eq_left (le.trans c.le),min_eq_left c.le]
  have front : A * k / 2 ^ j + 1 = (A*k + 2 ^ j) / 2 ^ j :=
    (Nat.add_div_right _ (by positivity)).symm
  exact Nat.lt_of_succ_le (front.le.trans (Nat.div_le_div_right
    ((Nat.add_le_add_left b _).trans spent)))

end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Incidences of the rays

Occurrences are distinguished by their labels and groups, even when
their physical vertex sets coincide. At a fixed physical point the
occurrences in one group have distinct labels. A point of a line, on
the other hand, determines at most one label globally.
-/

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J]

def owned (R : Finset (Occurrence J Y V)) (i : J) :=
  R.filter fun e => e.1 = i

def hits (R : Finset (Occurrence J Y V)) (v : V) :=
  R.filter fun e => v ∈ e.2.2

def onLine (line : Y → Finset V) (R : Finset (Occurrence J Y V)) (v : V) :=
  R.filter fun e => v ∈ line e.2.1

def bundle (rays : Y → Finset (Finset V)) (i : J) (y : Y) : Finset (Occurrence J Y V) :=
  (rays y).image fun A => (i,y,A)

variable {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r : ℕ}
    {R : Finset (Occurrence J Y V)} {e : Occurrence J Y V} {i : J} {y : Y} {v : V}

omit [DecidableEq V] [DecidableEq Y] in
@[simp] theorem mem_owned : e ∈ owned R i ↔ e ∈ R ∧ e.1 = i := mem_filter

omit [DecidableEq Y] [DecidableEq J] in
@[simp] theorem mem_hits : e ∈ hits R v ↔ e ∈ R ∧ v ∈ e.2.2 := mem_filter

omit [DecidableEq Y] [DecidableEq J] in
@[simp] theorem mem_onLine : e ∈ onLine line R v ↔ e ∈ R ∧ v ∈ line e.2.1 := mem_filter

@[simp] theorem mem_bundle :
    e ∈ bundle rays i y ↔ e.1 = i ∧ e.2.1 = y ∧ e.2.2 ∈ rays y := by
  rcases e with ⟨x,z,A⟩
  simp [bundle,eq_comm]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

theorem bundle_card (rays : Y → Finset (Finset V)) (i : J) (y : Y) :
    (bundle rays i y).card = (rays y).card := by
  unfold bundle
  apply card_image_of_injective
  exact fun A B eq => congrArg (fun u : Occurrence J Y V => u.2.2) eq

variable [Fintype J]

def allRays (labels : J → Finset Y) (rays : Y → Finset (Finset V)) :
    Finset (Occurrence J Y V) :=
  univ.biUnion fun i => (labels i).biUnion (bundle rays i)

@[simp] theorem mem_allRays :
    e ∈ allRays labels rays ↔ e.2.1 ∈ labels e.1 ∧ e.2.2 ∈ rays e.2.1 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,he⟩ := mem_biUnion.mp hi
    obtain ⟨rfl,rfl,ha⟩ := mem_bundle.mp he
    exact ⟨hz,ha⟩
  · rintro ⟨y,A⟩
    exact mem_biUnion.mpr ⟨e.1,mem_univ _,mem_biUnion.mpr
      ⟨e.2.1,y,mem_bundle.mpr ⟨rfl,rfl,A⟩⟩⟩

theorem owned_all (labels : J → Finset Y) (rays : Y → Finset (Finset V)) (i : J) :
    (owned (allRays labels rays) i).card = ∑ y ∈ labels i, (rays y).card := by
  have eq : owned (allRays labels rays) i = (labels i).biUnion (bundle rays i) := by
    ext e
    simp only [mem_owned,mem_allRays,mem_biUnion,mem_bundle]
    constructor
    · rintro ⟨⟨hy,hA⟩,rfl⟩
      exact ⟨e.2.1,hy,rfl,rfl,hA⟩
    · rintro ⟨z,hz,rfl,rfl,hA⟩
      exact ⟨⟨hz,hA⟩,rfl⟩
  have sep : (labels i : Set Y).PairwiseDisjoint (bundle rays i) := by
    intro z _ z' _ ne
    exact disjoint_left.mpr fun _ h h' =>
      ne ((mem_bundle.mp h).2.1.symm.trans (mem_bundle.mp h').2.1)
  rw [eq,card_biUnion sep]
  exact sum_congr rfl fun z _ => bundle_card _ _ z

omit [DecidableEq V] [DecidableEq Y] in
theorem sum_owned (R : Finset (Occurrence J Y V)) :
    ∑ i, (owned R i).card = R.card := by
  simp only [owned,card_filter]
  rw [sum_comm]
  simp

namespace Rays

variable (data : Rays labels line rays w g r)

include data

theorem max_owned (sub : R ⊆ allRays labels rays) (i : J) :
    (owned R i).card ≤ g * r := by
  have le : owned R i ⊆ owned (allRays labels rays) i := filter_subset_filter _ sub
  refine (card_le_card le).trans ?_
  rw [owned_all,← data.size i]
  simpa only [smul_eq_mul] using sum_le_card_nsmul (labels i) _ r (data.degree i)

theorem total_high : (allRays labels rays).card ≤ Fintype.card J * g * r := by
  rw [← sum_owned,mul_assoc]
  simpa only [card_univ,smul_eq_mul] using sum_le_card_nsmul (univ : Finset J)
    (fun i => (owned (allRays labels rays) i).card) (g*r)
      (fun i _ => data.max_owned Subset.rfl i)

theorem total_low : Fintype.card J * g * r ≤ 3 * (allRays labels rays).card := by
  rw [← sum_owned,mul_sum,mul_assoc]
  simpa only [sum_const,card_univ,smul_eq_mul,owned_all] using
    sum_le_sum (s := (univ : Finset J)) (fun i _ => data.many i)

theorem unique_at (sub : R ⊆ allRays labels rays)
    {f : Occurrence J Y V} (he : e ∈ hits R v) (hf : f ∈ hits R v)
    (same : e.2.1 = f.2.1) : e = f := by
  obtain ⟨ey,ea⟩ := mem_allRays.mp (sub (mem_hits.mp he).1)
  obtain ⟨fy,fa⟩ := mem_allRays.mp (sub (mem_hits.mp hf).1)
  have sameGroup : e.1 = f.1 := by
    by_contra ne
    exact disjoint_left.mp (data.separate _ _ ne) ey (same.symm ▸ fy)
  have sameSupport : e.2.2 = f.2.2 := by
    by_contra ne
    exact disjoint_left.mp (data.disjoint _ _ ey ea (same.symm ▸ fa) ne)
      (mem_hits.mp he).2 (mem_hits.mp hf).2
  exact Prod.ext sameGroup (Prod.ext same sameSupport)

theorem few_hits (sub : R ⊆ allRays labels rays) (v : V) (i : J) :
    (owned (hits R v) i).card ≤ g := by
  rw [← data.size i]
  refine card_le_card_of_injOn (fun e => e.2.1) ?_ ?_
  · intro e he
    obtain ⟨h,rfl⟩ := mem_owned.mp he
    exact (mem_allRays.mp (sub (mem_hits.mp h).1)).1
  · intro e he f hf same
    exact data.unique_at sub (mem_owned.mp he).1 (mem_owned.mp hf).1 same

theorem same_label (sub : R ⊆ allRays labels rays)
    {f : Occurrence J Y V} (he : e ∈ onLine line R v) (hf : f ∈ onLine line R v) :
    e.2.1 = f.2.1 := by
  by_contra ne
  obtain ⟨hr,hv⟩ := mem_onLine.mp he
  obtain ⟨hr',hv'⟩ := mem_onLine.mp hf
  exact disjoint_left.mp (data.lines _ _ (mem_allRays.mp (sub hr)).1 _ _
    (mem_allRays.mp (sub hr')).1 ne) hv hv'

theorem line_card (sub : R ⊆ allRays labels rays) (v : V) :
    (onLine line R v).card ≤ r := by
  rcases (onLine line R v).eq_empty_or_nonempty with eq | ⟨e,he⟩
  · simp [eq]
  have inc : onLine line R v ⊆ bundle rays e.1 e.2.1 := by
    intro f hf
    have same := data.same_label sub hf he
    have ey := (mem_allRays.mp (sub (mem_onLine.mp he).1)).1
    obtain ⟨fy,fa⟩ := mem_allRays.mp (sub (mem_onLine.mp hf).1)
    have sameGroup : f.1 = e.1 := by
      by_contra ne
      exact disjoint_left.mp (data.separate _ _ ne) fy (same.symm ▸ ey)
    exact mem_bundle.mpr ⟨sameGroup,same,same ▸ fa⟩
  refine (card_le_card inc).trans ?_
  rw [bundle_card]
  exact data.degree _ _ (mem_allRays.mp (sub (mem_onLine.mp he).1)).1

theorem batch_left (sub : R ⊆ allRays labels rays)
    (meeting : ∃ z, ∀ f ∈ R, z ∈ f.2.2) (i : J) : (owned R i).card ≤ g := by
  obtain ⟨z,hz⟩ := meeting
  have eq : hits R z = R := filter_true_of_mem (fun f hf => hz f hf)
  exact eq ▸ data.few_hits sub z i

theorem batch_line (sub : R ⊆ allRays labels rays)
    (meeting : ∃ z, ∀ f ∈ R, z ∈ f.2.2) (v : V) : (onLine line R v).card ≤ 1 := by
  obtain ⟨z,hz⟩ := meeting
  apply card_le_one.mpr
  intro e he f hf
  have eh := (mem_onLine.mp he).1
  have fh := (mem_onLine.mp hf).1
  exact data.unique_at sub (mem_hits.mpr ⟨eh,hz _ eh⟩) (mem_hits.mpr ⟨fh,hz _ fh⟩)
    (data.same_label sub he hf)

end Rays

end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Greedy batches of rays

At each step use a point lying on a maximum number of as yet unassigned
rays. In particular, whenever a substantial fraction of the chosen batch
passes through a fixed point, a substantial fraction of all the remaining
rays through that point disappears. The budget keeps this estimate
uniform over the points.
-/

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J]
  {R B : Finset (Occurrence J Y V)} {P : Finset (Finset (Occurrence J Y V))}
  {D A L : ℕ}

/-- Batches in which the fraction of rays through a fixed point reaches
the threshold `1/A`. -/
def exceptional (A : ℕ) (P : Finset (Finset (Occurrence J Y V))) (z : V) :=
  P.filter fun B => B.card ≤ A * (hits B z).card

structure Packing (R : Finset (Occurrence J Y V)) (D A L : ℕ)
    (P : Finset (Finset (Occurrence J Y V))) : Prop where
  sub : ∀ B ∈ P, B ⊆ R
  disjoint : (P : Set (Finset (Occurrence J Y V))).PairwiseDisjoint id
  large : ∀ B ∈ P, D ≤ B.card
  common : ∀ B ∈ P, ∃ z, ∀ f ∈ B, z ∈ f.2.2
  leftover : ∀ z, (hits (R \ P.biUnion id) z).card ≤ D
  rare : ∀ z, (exceptional A P z).card ≤ budget A L (hits R z).card

omit [DecidableEq Y] [DecidableEq J] in
theorem hits_bound (R : Finset (Occurrence J Y V)) (z : V) :
    (hits R z).card ≤ R.card := card_filter_le _ _

theorem hits_split (sub : B ⊆ R) (z : V) :
    (hits (R \ B) z).card + (hits B z).card = (hits R z).card := by
  have eq : hits (R \ B) z = hits R z \ hits B z := by
    ext e
    simp only [mem_hits,mem_sdiff]
    tauto
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

theorem Packing.new_rare (tail : Packing (R \ B) D A L P)
    (sub : B ⊆ R) (cap : R.card ≤ 2^L) (peak : ∀ z, (hits R z).card ≤ B.card)
    (positive : 0 < B.card) (z : V) :
    (exceptional A (insert B P) z).card ≤ budget A L (hits R z).card := by
  have old := tail.rare z
  have sum := hits_split sub z
  have noninc : (hits (R \ B) z).card ≤ (hits R z).card := by omega
  by_cases h : B.card ≤ A * (hits B z).card
  · have decrease : A * (hits (R \ B) z).card + (hits R z).card ≤ A * (hits R z).card := by
      calc
        _ ≤ A * (hits (R \ B) z).card + A * (hits B z).card :=
          Nat.add_le_add_left ((peak z).trans h) _
        _ = _ := by rw [← mul_add,sum]
    have hit : 0 < (hits R z).card := by
      have d : 0 < (hits B z).card := Nat.pos_of_mul_pos_left (positive.trans_le h)
      omega
    have lt := budget_drop hit ((hits_bound R z).trans cap) noninc decrease
    have eq : exceptional A (insert B P) z = insert B (exceptional A P z) := by
      simp [exceptional,filter_insert,h]
    rw [eq]
    exact (card_insert_le _ _).trans (Nat.succ_le_of_lt (old.trans_lt lt))
  · have eq : exceptional A (insert B P) z = exceptional A P z := by
      simp [exceptional,filter_insert,h]
    rw [eq]
    exact old.trans (budget_mono _ _ noninc)

theorem Packing.prepend (tail : Packing (R \ B) D A L P)
    (sub : B ⊆ R) (cap : R.card ≤ 2^L) (peak : ∀ z, (hits R z).card ≤ B.card)
    (hD : 0 < D) (big : D ≤ B.card) (through : ∃ z, ∀ f ∈ B, z ∈ f.2.2) :
    Packing R D A L (insert B P) := by
  have away (C) (h : C ∈ P) : Disjoint B C := by
    exact disjoint_left.mpr fun _ hb hc => (mem_sdiff.mp (tail.sub _ h hc)).2 hb
  refine ⟨?_,?_,?_,?_,?_,tail.new_rare sub cap peak (hD.trans_le big)⟩
  · intro C hc
    exact (mem_insert.mp hc).elim (fun eq => eq.symm ▸ sub)
      (fun h => (tail.sub _ h).trans sdiff_subset)
  · intro C hc E he ne
    rcases mem_insert.mp hc with rfl | oldc <;> rcases mem_insert.mp he with rfl | olde
    · exact (ne rfl).elim
    · exact away _ olde
    · exact (away _ oldc).symm
    · exact tail.disjoint oldc olde ne
  · intro C hc
    exact (mem_insert.mp hc).elim (fun eq => eq.symm ▸ big) (tail.large C)
  · intro C hc
    exact (mem_insert.mp hc).elim (fun eq => eq.symm ▸ through) (tail.common C)
  · intro z
    have eq : R \ (insert B P).biUnion id = (R \ B) \ P.biUnion id := by
      ext e
      simp only [mem_sdiff,biUnion_insert,id_eq,mem_union]
      tauto
    rw [eq]
    exact tail.leftover z

variable [Fintype V]

/-- Group as many rays as possible subject to the batch threshold. -/
theorem pack (R : Finset (Occurrence J Y V)) (hD : 0 < D) (A : ℕ) (cap : R.card ≤ 2^L) :
    ∃ P, Packing R D A L P := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases small : ∀ z, (hits R z).card ≤ D
    · exact ⟨∅,by
        refine ⟨by simp,by simp,by simp,by simp,?_,?_⟩
        · simpa using small
        · simp [exceptional]⟩
    push Not at small
    obtain ⟨z,hz⟩ := small
    obtain ⟨v,_,top⟩ := exists_max_image univ (fun v => (hits R v).card)
      (show (univ : Finset V).Nonempty from ⟨z,mem_univ _⟩)
    have peak (v' : V) : (hits R v').card ≤ (hits R v).card := top v' (mem_univ _)
    have big : D ≤ (hits R v).card := hz.le.trans (peak z)
    have sub : hits R v ⊆ R := filter_subset _ _
    have lt := sdiff_ssubset sub (card_pos.mp (hD.trans_le big))
    obtain ⟨P,tail⟩ := ih _ lt ((card_le_card sdiff_subset).trans cap)
    exact ⟨_,tail.prepend sub cap peak hD big ⟨v,fun _ h => (mem_hits.mp h).2⟩⟩

omit [DecidableEq Y] [DecidableEq J] in
/-- Counting vertices with multiplicity gives the exact total ray weight. -/
theorem weight_sum (w : V → ℕ) (R : Finset (Occurrence J Y V)) :
    ∑ e ∈ R, ∑ z ∈ e.2.2, w z = ∑ z, (hits R z).card * w z := by
  simp only [hits,card_filter,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_congr rfl
  intro e _
  simp [ite_mul]

variable [Fintype J]
variable {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r : ℕ}

theorem Packing.leftover_small (p : Packing (allRays labels rays) D A L P)
    (data : Rays labels line rays w g r) :
    (allRays labels rays \ P.biUnion id).card * r ≤ 4 * D * ∑ z, w z := by
  let U := allRays labels rays \ P.biUnion id
  calc
    U.card * r = ∑ _ ∈ U, r := by simp
    _ ≤ ∑ e ∈ U, 4 * ∑ z ∈ e.2.2, w z := by
      apply sum_le_sum
      intro e he
      obtain ⟨y,b⟩ := mem_allRays.mp (mem_sdiff.mp he).1
      exact data.heavy _ _ y _ b
    _ = 4 * ∑ z, (hits U z).card * w z := by rw [← mul_sum,weight_sum]
    _ ≤ 4 * (D * ∑ z, w z) := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      exact sum_le_sum fun z _ => Nat.mul_le_mul_right _ (p.leftover z)
    _ = _ := by ring

theorem Packing.assigned_lower (p : Packing (allRays labels rays) D A L P)
    (data : Rays labels line rays w g r) (hr : 0 < r)
    (small : 100 * D * (∑ z, w z) ≤ Fintype.card J * g * r ^ 2) :
    Fintype.card J * g * r ≤ 4 * (P.biUnion id).card := by
  have sub : P.biUnion id ⊆ allRays labels rays := by
    intro e he
    obtain ⟨B,hb,b⟩ := mem_biUnion.mp he
    exact p.sub _ hb b
  have parts := card_sdiff_add_card_eq_card sub
  have few := p.leftover_small data
  have lower := Nat.mul_le_mul_right r data.total_low
  have eq := congrArg (· * r) parts
  apply Nat.le_of_mul_le_mul_right _ hr
  linarith [Nat.zero_le (Fintype.card J*g*r^2)]

end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## The weighted graph of passages

An edge label records a batch and an ordered pair of its ray occurrences.
The weight is zero within one group, and otherwise is the reciprocal
of the batch size. Summing over a rectangle of choices gives the same
quantity as multiplying the two counts in each batch and dividing by
the size of the batch.
-/

noncomputable section

variable {V Y J : Type*}

abbrev Edge (P : Finset (Finset (Occurrence J Y V))) :=
  ↥(P.sigma fun B => B ×ˢ B)

variable {P : Finset (Finset (Occurrence J Y V))}

namespace Edge

def batch (e : Edge P) := e.val.1
def first (e : Edge P) := e.val.2.1
def last (e : Edge P) := e.val.2.2
def src (e : Edge P) := e.first.1
def dst (e : Edge P) := e.last.1

theorem mem (e : Edge P) : e.batch ∈ P := (mem_sigma.mp e.property).1

theorem first_mem (e : Edge P) : e.first ∈ e.batch :=
  (mem_product.mp (mem_sigma.mp e.property).2).1

theorem last_mem (e : Edge P) : e.last ∈ e.batch :=
  (mem_product.mp (mem_sigma.mp e.property).2).2

def share (e : Edge P) : ℝ := 1 / e.batch.card

theorem share_nonneg (e : Edge P) : 0 ≤ e.share := by unfold share; positivity

def weight [DecidableEq J] (e : Edge P) : ℝ := if e.src = e.dst then 0 else e.share

theorem weight_nonneg [DecidableEq J] (e : Edge P) : 0 ≤ e.weight := by
  unfold weight
  split
  · exact le_rfl
  · exact e.share_nonneg

theorem weight_le [DecidableEq J] (e : Edge P) : e.weight ≤ e.share := by
  unfold weight
  split
  · exact e.share_nonneg
  · exact le_rfl

end Edge

theorem edge_sum (P : Finset (Finset (Occurrence J Y V)))
    (f : Finset (Occurrence J Y V) → Occurrence J Y V → Occurrence J Y V → ℝ) :
    ∑ e : Edge P, f e.batch e.first e.last = ∑ B ∈ P, ∑ a ∈ B, ∑ b ∈ B, f B a b := by
  let h : (Σ _ : Finset (Occurrence J Y V), Occurrence J Y V × Occurrence J Y V) → ℝ :=
    fun e => f e.1 e.2.1 e.2.2
  change ∑ e : Edge P, h e.val = _
  rw [sum_coe_sort, sum_sigma]
  exact sum_congr rfl fun B _ => sum_product _ _ _

theorem rectangle (P : Finset (Finset (Occurrence J Y V)))
    (l r : Occurrence J Y V → Prop) [DecidablePred l] [DecidablePred r] :
    (∑ e : Edge P, if l e.first ∧ r e.last then e.share else 0) =
      ∑ B ∈ P, ((B.filter l).card : ℝ) * (B.filter r).card / B.card := by
  unfold Edge.share
  rw [edge_sum P (fun B a b => if l a ∧ r b then 1 / (B.card : ℝ) else 0)]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_boole l,← sum_boole r,sum_mul_sum,sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun b _ => ?_
  by_cases hl : l a <;> by_cases hr : r b <;> simp [hl,hr]

variable [DecidableEq J]

/-- The combined weight of parallel passages. -/
abbrev matrix (P : Finset (Finset (Occurrence J Y V))) :=
  Mix.theta (Edge.src (P := P)) Edge.dst Edge.weight

theorem matrix_nonneg (P : Finset (Finset (Occurrence J Y V))) (x y : J) :
    0 ≤ matrix P x y := sum_nonneg fun e _ => Edge.weight_nonneg e

theorem matrix_diag (P : Finset (Finset (Occurrence J Y V))) (x : J) :
    matrix P x x = 0 := by
  apply sum_eq_zero
  intro e he
  obtain ⟨hx,hy⟩ := (mem_filter.mp he).2
  exact ite_eq_left (hx.trans hy.symm)

theorem matrix_off (P : Finset (Finset (Occurrence J Y V))) {x y : J} (ne : x ≠ y) :
    matrix P x y = ∑ B ∈ P, ((owned B x).card : ℝ) * (owned B y).card / B.card := by
  unfold matrix Mix.theta owned
  rw [sum_filter,← rectangle]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e.src = x ∧ e.dst = y
  · have near : e.src ≠ e.dst := fun eq => ne (h.1.symm.trans (eq.trans h.2))
    rw [ite_eq_left h,Edge.weight,ite_eq_right near]
    exact (ite_eq_left h).symm
  · exact (ite_eq_right h).trans (ite_eq_right h).symm

theorem matrix_symm (P : Finset (Finset (Occurrence J Y V))) (x y : J) :
    matrix P x y = matrix P y x := by
  by_cases ne : x = y
  · rw [ne]
  rw [matrix_off P ne,matrix_off P (Ne.symm ne)]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

variable [Fintype J]

theorem matrix_row (P : Finset (Finset (Occurrence J Y V))) (x : J) :
    ∑ y, matrix P x y =
      ∑ B ∈ P, ((owned B x).card : ℝ) * (B.filter fun e => e.1 ≠ x).card / B.card := by
  unfold matrix Mix.theta owned
  simp_rw [sum_filter]
  rw [sum_comm,← rectangle]
  refine sum_congr rfl fun e _ => ?_
  change (∑ y : J, if e.src = x ∧ e.dst = y then e.weight else 0) =
    if e.src = x ∧ e.dst ≠ x then e.share else 0
  by_cases src : e.src = x
  · by_cases dst : e.dst = x
    · simp [src,dst,Edge.weight]
    · simp [src,dst,Ne.symm dst,Edge.weight]
  · simp [src]

end
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Partitions of a real weighted graph

The weight matrix can have parallel-edge contributions of different
denominators. Recursively split along deficient cuts and discard isolated
singletons. Charging only the smaller side bounds the total loss even in
a very unbalanced sequence of cuts.
-/

namespace Cut

variable {J : Type*} [DecidableEq J]
  {m : J → J → ℝ} {Y U W : Finset J} {P Q : Finset (Finset J)} {α : ℝ}

def mass (m : J → J → ℝ) (Y U : Finset J) := ∑ x ∈ Y, ∑ y ∈ U, m x y

/-- The lower bound only needs to be checked from the smaller side. -/
structure Good (m : J → J → ℝ) (α : ℝ) (Y : Finset J) : Prop where
  two : 2 ≤ Y.card
  lower : ∀ U W : Finset J, Disjoint U W → U ∪ W = Y → U.card ≤ W.card →
    α * U.card ≤ mass m U W

structure Family (m : J → J → ℝ) (α : ℝ) (Y : Finset J)
    (P : Finset (Finset J)) : Prop where
  sub : ∀ X ∈ P, X ⊆ Y
  disj : (P : Set (Finset J)).PairwiseDisjoint id
  good : ∀ X ∈ P, Good m α X

omit [DecidableEq J] in
theorem mass_symm (symm : ∀ x y, m x y = m y x) (U W : Finset J) :
    mass m U W = mass m W U := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => symm y x

omit [DecidableEq J] in
theorem mass_nonneg (nn : ∀ x y, 0 ≤ m x y) (U W : Finset J) :
    0 ≤ mass m U W := sum_nonneg fun x _ => sum_nonneg fun y _ => nn x y

omit [DecidableEq J] in
theorem mass_small (diag : ∀ x, m x x = 0) (small : Y.card ≤ 1) :
    mass m Y Y = 0 := by
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  rw [card_le_one.mp small _ hx _ hy,diag]

theorem mass_partition (symm : ∀ x y, m x y = m y x) (dis : Disjoint U W)
    (u : U ∪ W = Y) : mass m Y Y = mass m U U + mass m W W + 2 * mass m U W := by
  subst Y
  have eq := mass_symm symm W U
  unfold mass at eq ⊢
  simp_rw [sum_union dis,sum_add_distrib]
  linarith

theorem Family.apart (a : Family m α U P) (b : Family m α W Q) (dis : Disjoint U W) :
    Disjoint P Q := by
  refine disjoint_left.mpr fun X hu hw => ?_
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (a.good X hu).two)
  exact disjoint_left.mp dis (a.sub X hu hx) (b.sub X hw hx)

theorem Family.combine (a : Family m α U P) (b : Family m α W Q) (dis : Disjoint U W)
    (u : U ∪ W = Y) : Family m α Y (P ∪ Q) := by
  subst Y
  refine ⟨?_,?_,?_⟩
  · intro X hx
    exact (mem_union.mp hx).elim
      (fun h => (a.sub X h).trans subset_union_left)
      (fun h => (b.sub X h).trans subset_union_right)
  · intro X hx Z hz ne
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hz with k | k
    · exact a.disj h k ne
    · exact dis.mono (a.sub _ h) (b.sub _ k)
    · exact dis.symm.mono (b.sub _ h) (a.sub _ k)
    · exact b.disj h k ne
  · intro X hx
    exact (mem_union.mp hx).elim (a.good X) (b.good X)

private theorem add_budget {H : ℕ} (symm : ∀ x y, m x y = m y x)
    (dis : Disjoint U W) (u : U ∪ W = Y) (parts : Disjoint P Q)
    (cheap : mass m U W < α * U.card)
    (left : mass m U U ≤ ∑ X ∈ P, mass m X X + 2 * α * H * U.card)
    (right : mass m W W ≤ ∑ X ∈ Q, mass m X X + 2 * α * (H+1 : ℕ) * W.card) :
    mass m Y Y ≤ ∑ X ∈ P ∪ Q, mass m X X + 2 * α * (H+1 : ℕ) * Y.card := by
  have cardY : Y.card = U.card + W.card := by rw [← u,card_union_of_disjoint dis]
  rw [mass_partition symm dis u,sum_union parts,cardY]
  push_cast at right ⊢
  linarith

/-- Simultaneously bound the lost mass and all cuts inside surviving parts. -/
theorem partition (m : J → J → ℝ) (symm : ∀ x y, m x y = m y x)
    (nn : ∀ x y, 0 ≤ m x y) (diag : ∀ x, m x x = 0) (ha : 0 ≤ α)
    (Y : Finset J) {H : ℕ} (cap : Y.card ≤ 2^H) :
    ∃ P, Family m α Y P ∧
      mass m Y Y ≤ ∑ X ∈ P, mass m X X + 2 * α * H * Y.card := by
  induction Y using Finset.strongInductionOn generalizing H with
  | _ Y ih =>
    by_cases two : 2 ≤ Y.card
    · by_cases g : Good m α Y
      · refine ⟨{Y},⟨by simp,by simp,by simp [g]⟩,?_⟩
        rw [sum_singleton]
        exact le_add_of_nonneg_right (by positivity)
      have fail : ¬ ∀ U W : Finset J, Disjoint U W → U ∪ W = Y → U.card ≤ W.card →
          α * U.card ≤ mass m U W := fun lower => g ⟨two,lower⟩
      push Not at fail
      obtain ⟨U,W,dis,u,small,cheap⟩ := fail
      have cardY : U.card + W.card = Y.card := by rw [← card_union_of_disjoint dis,u]
      have leftpos : 0 < U.card := by
        by_contra! no
        rw [Nat.eq_zero_of_le_zero no,Nat.cast_zero,mul_zero] at cheap
        exact (mass_nonneg nn _ _).not_gt cheap
      have leftSub : U ⊂ Y := by
        rw [← u]
        obtain ⟨x,hx⟩ := card_pos.mp (leftpos.trans_le small)
        exact ⟨subset_union_left,fun sub =>
          disjoint_left.mp dis (sub (mem_union_right _ hx)) hx⟩
      have rightSub : W ⊂ Y := by
        rw [← u]
        obtain ⟨x,hx⟩ := card_pos.mp leftpos
        exact ⟨subset_union_right,fun sub =>
          disjoint_left.mp dis hx (sub (mem_union_left _ hx))⟩
      cases H with
      | zero => rw [pow_zero] at cap; omega
      | succ H =>
        have smaller : U.card ≤ 2^H := by rw [pow_succ] at cap; omega
        obtain ⟨P,a,left⟩ := ih U leftSub smaller
        obtain ⟨Q,b,right⟩ := ih W rightSub (show W.card ≤ 2^(H+1) by omega)
        exact ⟨_,a.combine b dis u,add_budget symm dis u (a.apart b dis) cheap left right⟩
    · refine ⟨∅,⟨by simp,by simp,by simp⟩,?_⟩
      rw [mass_small diag (show Y.card ≤ 1 by omega),sum_empty,zero_add]
      positivity

/-- The two sides of a cut inside the subtype have the required volume. -/
theorem Good.cut {X : Finset J} (good : Good m α X) (symm : ∀ x y, m x y = m y x)
    (S : Finset X) : α * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
      ∑ x ∈ S, ∑ y ∈ Sᶜ, m x y := by
  have d := Sparse.ambient_disjoint S
  have u := Sparse.ambient_union S
  have aux : α * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
      mass m (Sparse.ambient S) (Sparse.ambient Sᶜ) := by
    rcases le_total S.card Sᶜ.card with h | h
    · have bound := good.lower _ _ d u (by simpa only [Sparse.ambient_card] using h)
      rw [min_eq_left (by exact_mod_cast h)]
      simpa only [Sparse.ambient_card] using bound
    · have bound := good.lower _ _ d.symm ((union_comm _ _).trans u)
        (by simpa only [Sparse.ambient_card] using h)
      rw [min_eq_right (by exact_mod_cast h),mass_symm symm]
      simpa only [Sparse.ambient_card] using bound
  unfold mass Sparse.ambient at aux
  simp_rw [sum_image Subtype.val_injective.injOn] at aux
  exact aux

end Cut
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Size and retained volume of the expanding parts

A pair of groups carries at most a fraction `g/D` of the row budget.
Consequently the cut around a single group gives the desired lower bound
on the order of its part. The sum of the retained orders is estimated
from above-bounded rows and the total mass lost in the splitting.
-/

namespace Cut

variable {J : Type*} [Fintype J] {m : J → J → ℝ} {ν : ℝ} {g D L : ℕ}

structure Estimates (m : J → J → ℝ) (ν : ℝ) (g D : ℕ) : Prop where
  symm : ∀ x y, m x y = m y x
  nonneg : ∀ x y, 0 ≤ m x y
  diag : ∀ x, m x x = 0
  row : ∀ x, ∑ y, m x y ≤ ν
  pair : ∀ x y, (D : ℝ) * m x y ≤ g * ν
  dense : Fintype.card J * ν ≤ 8 * mass m univ univ

namespace Estimates

variable (est : Estimates m ν g D)
include est

theorem partial_row (x : J) (X : Finset J) : ∑ y ∈ X, m x y ≤ ν :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ X)
    (fun y _ _ => est.nonneg x y)).trans (est.row x)

theorem upper (X : Finset J) : mass m X X ≤ X.card * ν := by
  simpa only [mass,nsmul_eq_mul] using
    sum_le_card_nsmul X (fun x => ∑ y ∈ X, m x y) ν (fun x _ => est.partial_row x X)

theorem row_part (X : Finset J) (x : X) : ∑ y : X, m x y ≤ ν := by
  rw [sum_coe_sort X (m x.1)]
  exact est.partial_row _ X

variable [DecidableEq J]

theorem part_size (hL : 0 < L) (pos : 0 < ν) {X : Finset J}
    (good : Good m (1 / (L : ℝ)^2 * ν) X) : D ≤ g * L ^ 2 * X.card := by
  have two := good.two
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  have dis : Disjoint ({x} : Finset J) (X.erase x) := by simp
  have lo := good.lower _ _ dis (by simp [hx])
    (by rw [card_singleton,card_erase_of_mem hx]; omega)
  simp only [card_singleton,Nat.cast_one,mul_one,mass,sum_singleton] at lo
  have bound : (D : ℝ) * (1 / (L : ℝ)^2 * ν) ≤ X.card * (g * ν) := by
    have sub : ∑ y ∈ X.erase x, m x y ≤ ∑ y ∈ X, m x y :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun y _ _ => est.nonneg _ y)
    refine (mul_le_mul_of_nonneg_left (lo.trans sub) (Nat.cast_nonneg D)).trans ?_
    rw [mul_sum]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul X (fun y => (D : ℝ) * m x y)
      (g * ν) (fun y _ => est.pair x y)
  have result : (D : ℝ) ≤ (g : ℝ) * L ^ 2 * X.card := by
    have lpos : 0 < (L : ℝ) := by exact_mod_cast hL
    field_simp at bound
    linarith
  exact_mod_cast result

omit est [DecidableEq J] in
private theorem modest (hL : 256 ≤ L) (pos : 0 < ν) (n : ℕ) :
    16 * (2 * (1 / (L : ℝ)^2 * ν) * L * n) ≤ (n : ℝ) * ν := by
  have big : 256 ≤ (L : ℝ) := by exact_mod_cast hL
  have small : 32 ≤ (L : ℝ) := by linarith
  have lp : 0 < (L : ℝ) := by linarith
  field_simp
  nlinarith

/-- Keep expanding parts accounting for at least one thirty-second of
all vertices. The denominator leaves slack in the loss estimate. -/
theorem parts (hL : 256 ≤ L) (size : Fintype.card J ≤ 2^L) (pos : 0 < ν) :
    ∃ P, Family m (1 / (L : ℝ)^2 * ν) univ P ∧
      Fintype.card J ≤ 32 * ∑ X ∈ P, X.card := by
  have hp : 0 < L := by omega
  obtain ⟨P,fam,loss⟩ := partition m est.symm est.nonneg est.diag
    (show 0 ≤ 1 / (L : ℝ)^2 * ν by positivity)
    univ (show (univ : Finset J).card ≤ 2^L by simpa)
  refine ⟨P,fam,?_⟩
  have hi : ∑ X ∈ P, mass m X X ≤ (∑ X ∈ P, (X.card : ℝ)) * ν := by
    rw [sum_mul]
    exact sum_le_sum fun X _ => est.upper X
  have low := est.dense
  rw [card_univ] at loss
  have small := modest hL pos (Fintype.card J)
  have result : (Fintype.card J : ℝ) ≤ 32 * ∑ X ∈ P, (X.card : ℝ) := by
    apply le_of_mul_le_mul_right _ pos
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) pos.le]
  exact_mod_cast result

end Estimates

end Cut
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Degree, multiplicity and density of the passage graph

In a batch of order at least twice the group size, at least half of
every occurrence's potential outgoing weight goes to other groups.
Summing these estimates gives the density needed by the cut argument.
-/

noncomputable section

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J]
  {R : Finset (Occurrence J Y V)} {P : Finset (Finset (Occurrence J Y V))}
  {D A L : ℕ}

namespace Packing

theorem cover (p : Packing R D A L P) : P.biUnion id ⊆ R := by
  intro e he
  obtain ⟨B,hb,b⟩ := mem_biUnion.mp he
  exact p.sub _ hb b

theorem tally (p : Packing R D A L P) (f : Occurrence J Y V → Prop) [DecidablePred f] :
    ∑ B ∈ P, ((B.filter f).card : ℝ) = ((P.biUnion id).filter f).card := by
  rw [filter_biUnion,card_biUnion,Nat.cast_sum]
  · rfl
  intro B hb C hc ne
  exact (p.disjoint hb hc ne).mono (filter_subset _ _) (filter_subset _ _)

theorem tally_owned (p : Packing R D A L P) (i : J) :
    ∑ B ∈ P, ((owned B i).card : ℝ) = (owned (P.biUnion id) i).card :=
  p.tally (fun e => e.1 = i)

variable [Fintype J]
variable {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r : ℕ}

variable (p : Packing (allRays labels rays) D A L P)
  (data : Rays labels line rays w g r)

include p data

theorem assigned_cap (x : J) :
    ∑ B ∈ P, ((owned B x).card : ℝ) ≤ (g : ℝ) * r := by
  rw [p.tally_owned]
  exact_mod_cast data.max_owned p.cover x

theorem degree_high (hD : 0 < D) (x : J) :
    ∑ y, matrix P x y ≤ (g : ℝ) * r := by
  rw [matrix_row]
  apply le_trans _ (p.assigned_cap data x)
  apply sum_le_sum
  intro B hb
  have h : 0 < (B.card : ℝ) := by exact_mod_cast hD.trans_le (p.large _ hb)
  apply (div_le_iff₀ h).mpr
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast (card_filter_le B (fun e => e.1 ≠ x))) (by positivity)

theorem degree_low (hD : 0 < D) (room : 2 * g ≤ D) (x : J) :
    ((owned (P.biUnion id) x).card : ℝ) ≤ 2 * ∑ y, matrix P x y := by
  rw [← p.tally_owned,matrix_row,mul_sum]
  apply sum_le_sum
  intro B hb
  have h : 0 < (B.card : ℝ) := by exact_mod_cast hD.trans_le (p.large _ hb)
  have count := card_filter_add_card_filter_not (s := B) (fun e => e.1 = x)
  change (owned B x).card + (B.filter (fun e => e.1 ≠ x)).card = B.card at count
  have own := data.batch_left (p.sub B hb) (p.common B hb) x
  have cap := p.large B hb
  have half : (B.card : ℝ) ≤ 2 * (B.filter (fun e => e.1 ≠ x)).card := by
    exact_mod_cast (show B.card ≤ 2 * (B.filter (fun e => e.1 ≠ x)).card by omega)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h).mpr
  linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) (owned B x).card)]

theorem pair_cap (hD : 0 < D) (x y : J) :
    (D : ℝ) * matrix P x y ≤ g * ((g : ℝ) * r) := by
  by_cases eq : x = y
  · rw [eq,matrix_diag,mul_zero]; positivity
  rw [matrix_off _ eq,mul_sum]
  have target := mul_le_mul_of_nonneg_left (p.assigned_cap data x) (Nat.cast_nonneg (α := ℝ) g)
  rw [mul_sum] at target
  apply le_trans _ target
  apply sum_le_sum
  intro B hb
  have h : 0 < (B.card : ℝ) := by exact_mod_cast hD.trans_le (p.large _ hb)
  have own : ((owned B y).card : ℝ) ≤ g := by
    exact_mod_cast data.batch_left (p.sub B hb) (p.common B hb) y
  have cap : (D : ℝ) ≤ B.card := by exact_mod_cast p.large B hb
  rw [← mul_div_assoc]
  apply (div_le_iff₀ h).mpr
  calc
    _ ≤ (B.card : ℝ) * ((owned B x).card * (g : ℝ)) :=
      mul_le_mul cap (mul_le_mul_of_nonneg_left own (by positivity)) (by positivity) h.le
    _ = _ := by ring

variable [Fintype V]

theorem estimates (hD : 0 < D) (room : 2 * g ≤ D) (hr : 0 < r)
    (small : 100 * D * (∑ z, w z) ≤ Fintype.card J * g * r ^ 2) :
    Cut.Estimates (matrix P) ((g : ℝ) * r) g D := by
  refine ⟨matrix_symm P,matrix_nonneg P,matrix_diag P,p.degree_high data hD,
    p.pair_cap data hD,?_⟩
  have size : (Fintype.card J : ℝ) * g * r ≤ 4 * (P.biUnion id).card := by
    exact_mod_cast p.assigned_lower data hr small
  have bound := sum_le_sum (s := (univ : Finset J)) (fun x _ => p.degree_low data hD room x)
  have eq : ∑ i, ((owned (P.biUnion id) i).card : ℝ) = (P.biUnion id).card := by
    exact_mod_cast sum_owned (P.biUnion id)
  rw [eq,← mul_sum] at bound
  unfold Cut.mass
  linarith

end Packing

end
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Edges made unusable by a deletion

An arrival always requires an intact line. A departure from a singleton
group only requires its ray to be intact. This asymmetry permits a walk
to start even when its starting line is hit.
-/

noncomputable section

variable {V Y J : Type*} [DecidableEq V]
  {line : Y → Finset V} {g r D A L : ℕ}
  {R B : Finset (Occurrence J Y V)} {P : Finset (Finset (Occurrence J Y V))}

def departure (line : Y → Finset V) (g : ℕ) (z : V) (e : Occurrence J Y V) : Prop :=
  z ∈ e.2.2 ∨ (1 < g ∧ z ∈ line e.2.1)

def arrival (line : Y → Finset V) (z : V) (e : Occurrence J Y V) : Prop :=
  z ∈ e.2.2 ∨ z ∈ line e.2.1

instance departureDec (line : Y → Finset V) (g : ℕ) (z : V) :
    DecidablePred (departure (J := J) line g z) :=
  fun _ => by unfold departure; infer_instance

instance arrivalDec (line : Y → Finset V) (z : V) :
    DecidablePred (arrival (J := J) line z) :=
  fun _ => by unfold arrival; infer_instance

def blocked (line : Y → Finset V) (g : ℕ) (z : V) (e : Edge P) : Prop :=
  departure line g z e.first ∨ arrival line z e.last

instance blockedDec (line : Y → Finset V) (g : ℕ) (z : V) :
    DecidablePred (blocked (P := P) line g z) :=
  fun _ => by unfold blocked; infer_instance

variable [DecidableEq J]

def exposure (P : Finset (Finset (Occurrence J Y V))) (line : Y → Finset V)
    (g : ℕ) (x : J) (z : V) :=
  ∑ e : Edge P, if e.src = x ∧ blocked line g z e then e.share else 0

theorem exposure_nonneg (P : Finset (Finset (Occurrence J Y V))) (line : Y → Finset V)
    (g : ℕ) (x : J) (z : V) : 0 ≤ exposure P line g x z := by
  refine sum_nonneg fun e _ => ?_
  split
  · exact e.share_nonneg
  · exact le_rfl

theorem exposure_split (P : Finset (Finset (Occurrence J Y V))) (line : Y → Finset V)
    (g : ℕ) (x : J) (z : V) :
    exposure P line g x z ≤
      (∑ B ∈ P, ((B.filter fun a => a.1 = x ∧ departure line g z a).card : ℝ)) +
      ∑ B ∈ P, ((owned B x).card : ℝ) * (B.filter (arrival line z)).card / B.card := by
  let l : Occurrence J Y V → Prop := fun a => a.1 = x ∧ departure line g z a
  have source : (∑ e : Edge P, if l e.first ∧ True then e.share else 0) ≤
      ∑ B ∈ P, ((B.filter fun a => a.1 = x ∧ departure line g z a).card : ℝ) := by
    rw [rectangle P l (fun _ => True)]
    apply sum_le_sum
    intro B _
    simp only [filter_true]
    by_cases pos : 0 < B.card
    · exact (mul_div_cancel_right₀ _ (by exact_mod_cast pos.ne' : (B.card : ℝ) ≠ 0)).le
    · have eq : B = ∅ := card_eq_zero.mp (by omega)
      simp [eq]
  unfold exposure owned
  rw [← rectangle]
  refine le_trans ?_ (add_le_add source le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  change (if e.src = x ∧ blocked line g z e then e.share else 0) ≤
    (if (e.src = x ∧ departure line g z e.first) ∧ True then e.share else 0) +
    (if e.src = x ∧ arrival line z e.last then e.share else 0)
  have nn := e.share_nonneg
  by_cases hx : e.src = x <;> by_cases hl : departure line g z e.first <;>
    by_cases hr : arrival line z e.last <;> simp [blocked,hx,hl,hr,nn]

variable [DecidableEq Y] [Fintype J]
  {labels : J → Finset Y} {rays : Y → Finset (Finset V)} {w : V → ℕ}

namespace Rays

variable (data : Rays labels line rays w g r)
include data

/-- Only one group label can lose a particular line. -/
theorem departures (sub : R ⊆ allRays labels rays) (x : J) (z : V)
    (ha : A ≤ r) (size : g = 1 ∨ A ≤ g) :
    A * (R.filter fun e => e.1 = x ∧ departure line g z e).card ≤ 2 * (g * r) := by
  have contact := data.few_hits sub z x
  have cover : R.filter (fun e => e.1 = x ∧ departure line g z e) ⊆
      owned (hits R z) x ∪ (if 1 < g then onLine line R z else ∅) := by
    intro e he
    obtain ⟨hr,eq,h⟩ := mem_filter.mp he
    rcases h with hit | ⟨enough,hit⟩
    · exact mem_union_left _ (mem_owned.mpr ⟨mem_hits.mpr ⟨hr,hit⟩,eq⟩)
    · rw [ite_eq_left enough]
      exact mem_union_right _ (mem_onLine.mpr ⟨hr,hit⟩)
  have left : A * (owned (hits R z) x).card ≤ g * r := by
    rw [mul_comm]
    exact Nat.mul_le_mul contact ha
  have right : A * (if 1 < g then onLine line R z else ∅).card ≤ g * r := by
    split
    · exact Nat.mul_le_mul (size.resolve_left (by omega)) (data.line_card sub z)
    · simp
  refine (Nat.mul_le_mul_left _ ((card_le_card cover).trans (card_union_le _ _))).trans ?_
  rw [mul_add,two_mul]
  exact Nat.add_le_add left right

theorem arrivals (sub : B ⊆ allRays labels rays)
    (meet : ∃ z, ∀ f ∈ B, z ∈ f.2.2) (z : V) :
    (B.filter (arrival line z)).card ≤ (hits B z).card + 1 := by
  have s : B.filter (arrival line z) ⊆ hits B z ∪ onLine line B z := by
    intro e he
    obtain ⟨mem,h⟩ := mem_filter.mp he
    exact h.elim (fun h => mem_union_left _ (mem_hits.mpr ⟨mem,h⟩))
      (fun h => mem_union_right _ (mem_onLine.mpr ⟨mem,h⟩))
  exact (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (data.batch_line sub meet z) _))

end Rays

end
end LargeTransversals.Upper.Cluster

end
