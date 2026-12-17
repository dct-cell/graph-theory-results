module

public import LPTLCT.Upper.Rail.ThreeContacts

@[expose] public section

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper.Rail

variable {I : Type} [Fintype I] [DecidableEq I] {h d L : ℕ}

abbrev Box (I : Type) := I × Finset I

/-- An ordered subset of the labels, with two positions per label.
The prefix criterion ensures the path runs between both ends. -/
structure Pattern (z : I × Fin h → ℕ) where
  used : Finset I
  take : I → Fin 2 → Fin h
  distinct : ∀ i ∈ used, Function.Injective (take i)
  woven : Woven (fun x : (↥used) × Fin 2 => z (x.1.val,take x.1.val x.2))

def ManyPattern : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L : ℕ} (z : I × Fin h → ℕ),
    Function.Injective z → 1 ≤ L → 128*L^2 ≤ h → Fintype.card I*h ≤ 2^L →
      ∃ p : Pattern z, Fintype.card I ≤ 10^4*L^2*p.used.card

/-- Prospective jumps, which enclose the marks in the corresponding cells.
A box is specified by the jump and the set of remaining labels in it. -/
structure Table (z : I × Fin h → ℕ) (L d : ℕ) where
  r : ℕ
  scale : Fintype.card I ≤ L*r
  upper : r ≤ Fintype.card I
  jumps : Finset I
  low : I → Fin h
  high : I → Fin h
  order : ∀ i ∈ jumps, z (i,low i) < z (i,high i)
  apart : ∀ i ∈ jumps, ∀ j ∈ jumps, i ≠ j →
    z (i,high i) < z (j,low j) ∨ z (j,high j) < z (i,low i)
  labels : Finset I
  disjoint : Disjoint labels jumps
  num : labels.card ≤ r
  boxes : Finset (Box I)
  size : ∀ b ∈ boxes, b.2.card = d
  sub : ∀ b ∈ boxes, b.2 ⊆ labels
  jump : ∀ b ∈ boxes, b.1 ∈ jumps
  split : ∀ b ∈ boxes, ∀ c ∈ boxes, b.1 = c.1 → b ≠ c → Disjoint b.2 c.2
  degree : ∀ i ∈ labels, (boxes.filter fun b => i ∈ b.2).card ≤ d
  few : boxes.card ≤ r
  mass : r ≤ 4*boxes.card
  mark : Box I → I → Fin h
  inside : ∀ b ∈ boxes, ∀ i ∈ b.2, z (b.1,low b.1) < z (i,mark b i) ∧
    z (i,mark b i) < z (b.1,high b.1)
  separate : ∀ b ∈ boxes, ∀ c ∈ boxes, b ≠ c →
    (∀ i ∈ b.2, ∀ j ∈ c.2, z (i,mark b i) < z (j,mark c j)) ∨
    (∀ i ∈ b.2, ∀ j ∈ c.2, z (j,mark c j) < z (i,mark b i))

variable {z : I × Fin h → ℕ}

/-- An abstract collection of paths, each closed through an exposed box. -/
structure Lines (T : Table z L d) where
  active : Finset I
  visible : Finset I
  boxes : Finset (Box I)
  port : I → Fin 2 → Box I
  sub : active ⊆ T.labels
  kept : boxes ⊆ T.boxes
  incident : ∀ i ∈ active, ∀ a, port i a ∈ boxes ∧ i ∈ (port i a).2
  inj : ∀ i ∈ active, Function.Injective (port i)
  two : ∀ b ∈ boxes, (active.filter fun i => ∃ a, port i a = b).card = 2
  flat : ∀ C : I → Prop,
    (∀ i ∈ active, ∀ j ∈ active, ∀ a a', port i a = port j a' →
      (port i a).1 ∉ visible → C i → C j) →
    ∀ i ∈ active, ∀ j ∈ active, ∀ a a', port i a = port j a' → C i → C j
  reaches : ∀ C : I → Prop,
    (∀ i ∈ active, ∀ a, (port i a).1 ∈ visible → C i) →
    (∀ i ∈ active, ∀ j ∈ active, ∀ a a', port i a = port j a' →
      (port i a).1 ∉ visible → C i → C j) →
    ∀ i ∈ active, C i
  many : T.r ≤ 10000*L*active.card

def MakeTable : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L : ℕ} (z : I × Fin h → ℕ),
    Function.Injective z → 1 ≤ L → 128*L^2 ≤ h → Fintype.card I*h ≤ 2^L →
    (∃ p : Pattern z, Fintype.card I ≤ 10^4*L^2*p.used.card) ∨
      Nonempty (Table z L (64*L))

def MakeLines : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ},
    1 ≤ L → d = 64*L → Fintype.card I*h ≤ 2^L → 2 ≤ h →
    ∀ T : Table z L d, Nonempty (Lines T)

def Weave : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ},
    Function.Injective z → ∀ (T : Table z L d) (A : Lines T),
    ∃ p : Pattern z, A.active.card ≤ p.used.card

end PolyRail

end

end

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper.Rail

variable {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ}

/-- A dyadic scale and residue class, recorded by their surviving cells for each label. -/
structure Marks (z : I × Fin h → ℕ) (L d : ℕ) where
  labels : Finset I
  scale : Fintype.card I ≤ L * labels.card
  cells : I → Finset ℕ
  degree : ∀ i ∈ labels, (cells i).card ≤ d
  mass : labels.card * d ≤ 3 * ∑ i ∈ labels, (cells i).card
  lo : I → ℕ → Fin h
  hi : I → ℕ → Fin h
  inside : ∀ i ∈ labels, ∀ j ∈ labels, ∀ c ∈ cells i, c ∈ cells j →
    z (i, lo i c) < z (j, hi j c)
  apart : ∀ i ∈ labels, ∀ j ∈ labels, ∀ c ∈ cells i, ∀ e ∈ cells j, c < e →
    z (i, hi i c) < z (j, lo j e)

def MakeMarks : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L : ℕ} (z : I × Fin h → ℕ),
    Function.Injective z → 1 ≤ L → 128*L^2 ≤ h → Fintype.card I*h ≤ 2^L →
    Nonempty (Marks z L (64*L))

/-- Prospective jumps and the labels retained inside each of them, before cutting boxes. -/
structure Frame (z : I × Fin h → ℕ) (L d : ℕ) where
  r : ℕ
  scale : Fintype.card I ≤ L*r
  upper : r ≤ Fintype.card I
  jumps : Finset I
  low : I → Fin h
  high : I → Fin h
  order : ∀ i ∈ jumps, z (i,low i) < z (i,high i)
  apart : ∀ i ∈ jumps, ∀ j ∈ jumps, i ≠ j →
    z (i,high i) < z (j,low j) ∨ z (j,high j) < z (i,low i)
  labels : Finset I
  disjoint : Disjoint labels jumps
  num : labels.card ≤ r
  marks : I → Finset I
  mark : I → I → Fin h
  sub : ∀ j ∈ jumps, marks j ⊆ labels
  inside : ∀ j ∈ jumps, ∀ i ∈ marks j,
    z (j,low j) < z (i,mark j i) ∧ z (i,mark j i) < z (j,high j)
  degree : ∀ i ∈ labels, (jumps.filter fun j => i ∈ marks j).card ≤ d
  mass : r*d + 4*jumps.card*d ≤ 4 * ∑ j ∈ jumps, (marks j).card
  bound : (∑ j ∈ jumps, (marks j).card) ≤ r*d

def MakeBoxes : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ},
    Function.Injective z → 0 < d → Frame z L d → Nonempty (Table z L d)

end PolyRail

end

end

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper.Rail

variable {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ}
  {z : I × Fin h → ℕ}

/-- A partial selection, after processing the cells in `P`. Every mark
of a surviving label in a processed cell has an earlier chosen mark. -/
structure Selection (M : Marks z L d) (P : Finset ℕ) where
  jumps : Finset I
  cell : I → ℕ
  sub : jumps ⊆ M.labels
  source : ∀ i ∈ jumps, cell i ∈ M.cells i
  past : ∀ i ∈ jumps, cell i ∈ P
  single : Set.InjOn cell ↑jumps
  first : ∀ i ∈ M.labels, i ∉ jumps → ∀ c ∈ M.cells i, c ∈ P →
    ∃ j ∈ jumps, cell j = c ∧ z (j,M.lo j c) < z (i,M.lo i c)

namespace Selection

variable {M : Marks z L d} {P : Finset ℕ}

/-- Insert a new cell, using its earliest still available mark. -/
theorem step (hz : Function.Injective z) (S : Selection M P) {c : ℕ} (hc : c ∉ P) :
    Nonempty (Selection M (insert c P)) := by
  let free := (M.labels \ S.jumps).filter fun i => c ∈ M.cells i
  by_cases ne : free.Nonempty
  · obtain ⟨a,ha,minimal⟩ := exists_min_image free (fun i => z (i,M.lo i c)) ne
    obtain ⟨ha',hac⟩ := mem_filter.mp ha
    obtain ⟨ham,fresh⟩ := mem_sdiff.mp ha'
    let pick := Function.update S.cell a c
    have pa : pick a = c := Function.update_self _ _ _
    have old (i) (hi : i ∈ S.jumps) : pick i = S.cell i :=
      Function.update_of_ne (show i ≠ a from fun e => fresh (e ▸ hi)) _ _
    have outside (i) (hi : i ∈ S.jumps) : pick i ≠ pick a := by
      rw [old _ hi,pa]
      exact fun e => hc (e ▸ S.past i hi)
    refine ⟨⟨insert a S.jumps,pick,insert_subset ham S.sub,?_,?_,?_,?_⟩⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rwa [pa]
      · rw [old _ hi]
        exact S.source _ hi
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_insert.mpr (.inl pa)
      · rw [old _ hi]
        exact mem_insert_of_mem (S.past _ hi)
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl | h1 <;> rcases mem_insert.mp hj with rfl | h2
      · rfl
      · exact (outside _ h2 e.symm).elim
      · exact (outside _ h1 e).elim
      · rw [old _ h1, old _ h2] at e
        exact S.single h1 h2 e
    · intro i hi keep b hb hp
      have notOld : i ∉ S.jumps := fun h => keep (mem_insert_of_mem h)
      rcases mem_insert.mp hp with rfl | hp
      · have valid : i ∈ free := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,notOld⟩,hb⟩
        refine ⟨a, mem_insert_self _ _, pa, lt_of_le_of_ne (minimal i valid) ?_⟩
        intro e
        exact keep (mem_insert.mpr (.inl (congrArg Prod.fst (hz e)).symm))
      obtain ⟨j,hj,eq,lt⟩ := S.first _ hi notOld b hb hp
      exact ⟨j,mem_insert_of_mem hj,(old _ hj).trans eq,lt⟩
  · refine ⟨⟨S.jumps,S.cell,S.sub,S.source,fun i hi => mem_insert_of_mem (S.past i hi),
        S.single,?_⟩⟩
    intro i hi keep b hb hp
    rcases mem_insert.mp hp with rfl | hp
    · exact (ne ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,keep⟩,hb⟩⟩).elim
    exact S.first _ hi keep b hb hp

theorem exists_for (hz : Function.Injective z) (M : Marks z L d) (P : Finset ℕ) :
    Nonempty (Selection M P) := by
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨⟨∅,fun _ => 0,empty_subset _,by simp,by simp,by simp,by simp⟩⟩
  | @insert c P hc ih =>
    obtain ⟨S⟩ := ih
    exact step hz S hc

def low (S : Selection M P) (i : I) : Fin h := M.lo i (S.cell i)

def high (S : Selection M P) (i : I) : Fin h := M.hi i (S.cell i)

omit [DecidableEq I] in
theorem order (S : Selection M P) (i : I) (hi : i ∈ S.jumps) :
    z (i,S.low i) < z (i,S.high i) :=
  M.inside _ (S.sub hi) _ (S.sub hi) _ (S.source i hi) (S.source i hi)

omit [DecidableEq I] in
theorem apart (S : Selection M P) (i : I) (hi : i ∈ S.jumps)
    (j : I) (hj : j ∈ S.jumps) (ne : i ≠ j) :
    z (i,S.high i) < z (j,S.low j) ∨ z (j,S.high j) < z (i,S.low i) := by
  have diff : S.cell i ≠ S.cell j := fun e => ne (S.single hi hj e)
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact Or.inl (M.apart _ (S.sub hi) _ (S.sub hj) _ (S.source _ hi) _ (S.source _ hj) lt)
  exact Or.inr (M.apart _ (S.sub hj) _ (S.sub hi) _ (S.source _ hj) _ (S.source _ hi) gt)

/-- All chosen jumps together already form an end-to-end pattern. -/
def pattern (S : Selection M P) : Pattern z := by
  let pick (i : I) (a : Fin 2) := if a = 0 then S.low i else S.high i
  let pos (p : I × Fin 2) := z (p.1,pick p.1 p.2)
  have disj : Attach.Intervals S.jumps pos := ⟨S.order,S.apart⟩
  refine ⟨S.jumps,pick,?_,disj.weave.woven⟩
  intro i hi a b e
  have diff : S.low i ≠ S.high i := by
    intro eq
    have := S.order i hi
    rw [eq] at this
    exact lt_irrefl _ this
  fin_cases a <;> fin_cases b <;> simp [pick,diff,diff.symm] at e ⊢

/-- The remaining marks in the cell chosen for jump `j`. -/
def marks (S : Selection M P) (j : I) : Finset I :=
  (M.labels \ S.jumps).filter fun i => S.cell j ∈ M.cells i

/-- Every mark of an unchosen label lies strictly inside its own cell's jump. -/
theorem inside (S : Selection M P) (j : I) (hj : j ∈ S.jumps)
    (i : I) (hi : i ∈ S.marks j) :
    z (j,S.low j) < z (i,M.lo i (S.cell j)) ∧ z (i,M.lo i (S.cell j)) < z (j,S.high j) := by
  obtain ⟨hrem,hc⟩ := mem_filter.mp hi
  obtain ⟨him,hout⟩ := mem_sdiff.mp hrem
  obtain ⟨a,ha,he,lt⟩ := S.first _ him hout _ hc (S.past _ hj)
  have : a = j := S.single ha hj he
  subst a
  exact ⟨lt,M.inside _ him _ (S.sub hj) _ hc (S.source _ hj)⟩

variable (S : Selection M (M.labels.biUnion M.cells))

/-- A surviving label occurs in precisely as many jumps as its original cell count. -/
theorem cells_count (i : I) (hi : i ∈ M.labels \ S.jumps) :
    (S.jumps.filter fun j => S.cell j ∈ M.cells i).card = (M.cells i).card := by
  obtain ⟨him,hout⟩ := mem_sdiff.mp hi
  refine card_bij (fun j _ => S.cell j) (fun j hj => (mem_filter.mp hj).2) ?_ ?_
  · exact fun a ha b hb eq => S.single (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq
  intro c hc
  obtain ⟨j,hj,he,_⟩ := S.first _ him hout _ hc (mem_biUnion.mpr ⟨i,him,hc⟩)
  exact ⟨j,mem_filter.mpr ⟨hj,he.symm ▸ hc⟩,he⟩

theorem degree (i : I) (hi : i ∈ M.labels \ S.jumps) :
    (S.jumps.filter fun j => i ∈ S.marks j).card ≤ d := by
  have eq : (S.jumps.filter fun j => i ∈ S.marks j) =
      S.jumps.filter fun j => S.cell j ∈ M.cells i := by
    ext j
    simp [marks,hi]
  rw [eq,S.cells_count i hi]
  exact M.degree i (mem_sdiff.mp hi).1

/-- Counting first by cells, then by labels. -/
theorem total :
    (∑ j ∈ S.jumps, (S.marks j).card) = ∑ i ∈ M.labels \ S.jumps, (M.cells i).card := by
  calc
    _ = ∑ i ∈ M.labels \ S.jumps,
        (S.jumps.filter fun j => S.cell j ∈ M.cells i).card := by
          simp only [marks,card_filter]
          rw [sum_comm]
    _ = _ := sum_congr rfl S.cells_count

omit [DecidableEq I] in
theorem marks_le (M : Marks z L d) (A : Finset I) (ha : A ⊆ M.labels) :
    (∑ i ∈ A, (M.cells i).card) ≤ A.card * d := by
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul A (fun i => (M.cells i).card) d (fun i hi => M.degree i (ha hi))

theorem mass (small : 100 * S.jumps.card < M.labels.card) :
    M.labels.card*d + 4*S.jumps.card*d ≤ 4 * ∑ j ∈ S.jumps, (S.marks j).card := by
  have all := M.mass
  rw [← sum_sdiff S.sub] at all
  have cost := marks_le M _ S.sub
  have few := Nat.mul_le_mul_right d small.le
  rw [Nat.mul_assoc] at few
  rw [S.total,Nat.mul_assoc]
  omega

def frame (small : 100 * S.jumps.card < M.labels.card) : Frame z L d where
  r := M.labels.card
  scale := M.scale
  upper := card_le_univ _
  jumps := S.jumps
  low := S.low
  high := S.high
  order := S.order
  apart := S.apart
  labels := M.labels \ S.jumps
  disjoint := sdiff_disjoint
  num := card_le_card sdiff_subset
  marks := S.marks
  mark j i := M.lo i (S.cell j)
  sub _ _ := filter_subset _ _
  inside := S.inside
  degree := S.degree
  mass := S.mass small
  bound := by
    rw [S.total]
    exact (marks_le M _ sdiff_subset).trans (Nat.mul_le_mul_right d (card_le_card sdiff_subset))

end Selection

theorem makeTable_of (sc : MakeMarks) (bx : MakeBoxes) : MakeTable := by
  intro I _ _ h L z hz hL hh hbound
  obtain ⟨M⟩ := sc z hz hL hh hbound
  obtain ⟨S⟩ := Selection.exists_for hz M (M.labels.biUnion M.cells)
  by_cases small : 100 * S.jumps.card < M.labels.card
  · exact Or.inr (bx hz (by omega) (S.frame small))
  refine Or.inl ⟨S.pattern,?_⟩
  change Fintype.card I ≤ 10^4 * L^2 * S.jumps.card
  apply M.scale.trans
  apply (Nat.mul_le_mul_left L (le_of_not_gt small)).trans
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end PolyRail

end

end

section

noncomputable section

namespace PolyRail.Scale

open Finset

variable {I : Type} {h L d : ℕ}

/-- Number contacts by their order, independently of any physical gaps. -/
def rank [Fintype I] (z : I → ℕ) (x : I) : ℕ :=
  (univ.filter fun y => z y < z x).card

theorem rank_lt_card [Fintype I] (z : I → ℕ) (x : I) :
    rank z x < Fintype.card I := by
  rw [← card_univ]
  apply card_lt_card
  exact (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, mem_univ _, by simp⟩

theorem rank_lt_rank [Fintype I] {z : I → ℕ} {x y : I} :
    rank z x < rank z y ↔ z x < z y := by
  constructor
  · intro hxy
    by_contra! hyx
    apply hxy.not_ge
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp ha).2 hyx⟩
  intro hxy
  apply card_lt_card
  have sub : (univ.filter fun a => z a < z x) ⊆ (univ.filter fun a => z a < z y) :=
    fun _ ha => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ha).2 hxy⟩
  exact (ssubset_iff_of_subset sub).mpr ⟨x, by simp [hxy], by simp⟩

theorem rank_injective [Fintype I] {z : I → ℕ} (hz : Function.Injective z) :
    Function.Injective (rank z) := by
  intro x y eq
  apply hz
  rcases lt_trichotomy (z x) (z y) with lt | eq' | gt
  · exact ((rank_lt_rank.mpr lt).ne eq).elim
  · exact eq'
  · exact ((rank_lt_rank.mpr gt).ne eq.symm).elim

/-- A largest fibre pays for the whole domain, including the empty case. -/
theorem large_fibre (s : Finset I) (f : I → ℕ) (pos : 0 < L)
    (into : ∀ i ∈ s, f i < L) :
    ∃ b < L, s.card ≤ L * (s.filter fun i => f i = b).card := by
  obtain ⟨b,hb,hmax⟩ := (range L).exists_max_image
    (fun j => (s.filter fun i => f i = j).card) ⟨0,mem_range.mpr pos⟩
  refine ⟨b,mem_range.mp hb,?_⟩
  have hs : s.filter (fun i => f i ∈ range L) = s :=
    filter_true_of_mem (fun i hi => mem_range.mpr (into i hi))
  have sum := sum_le_card_nsmul _ _ _ hmax
  rw [sum_card_fiberwise_eq_card_filter, hs, card_range, smul_eq_mul] at sum
  exact sum

/-- A selected pair followed by a later starting mark cannot overlap it. -/
theorem adjacent (u : Fin h → ℕ) (hu : Function.Injective u) (hh : 0 < h) :
    ∃ (s : Finset (Fin h)) (g : Fin h → Fin h),
      s.card = h - 1 ∧ ∀ a ∈ s, u a < u (g a) ∧
        ∀ c, u a < u c → u (g a) ≤ u c := by
  obtain ⟨top,htop,maximum⟩ := univ.exists_max_image u ⟨⟨0,hh⟩,mem_univ _⟩
  let s := univ.erase top
  have succ (a : Fin h) : ∃ b : Fin h, a ∈ s → u a < u b ∧
      ∀ c, u a < u c → u b ≤ u c := by
    by_cases ha : a ∈ s
    · have ht : u a < u top :=
        lt_of_le_of_ne (maximum a (mem_univ _)) (hu.ne (mem_erase.mp ha).1)
      obtain ⟨b,hb,hmin⟩ := (univ.filter fun c => u a < u c).exists_min_image u
        ⟨top,mem_filter.mpr ⟨htop,ht⟩⟩
      exact ⟨b,fun _ => ⟨(mem_filter.mp hb).2,
        fun c hc => hmin c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩⟩
    exact ⟨a, fun h => (ha h).elim⟩
  choose g hg using succ
  exact ⟨s,g,by simp [s,card_erase_of_mem htop],hg⟩

/-- On each label take exactly d consecutive pairs whose rank gaps share
one dyadic scale. Record the separation of their left endpoints. -/
theorem row (u : Fin h → ℕ) (hu : Function.Injective u) (bound : ∀ a, u a < 2^L)
    (pos : 0 < L) (hh : L*d+1 ≤ h) :
    ∃ (b : ℕ) (s : Finset (Fin h)) (g : Fin h → Fin h),
      b < L ∧ s.card = d ∧ ∀ a ∈ s,
        u a + 2^b ≤ u (g a) ∧ u (g a) < u a + 2 * 2^b ∧
        ∀ c, u a < u c → u (g a) ≤ u c := by
  obtain ⟨t,g,ht,good⟩ := adjacent u hu (by omega)
  let gap (a : Fin h) := u (g a) - u a
  have posGap (a) (ha : a ∈ t) : gap a ≠ 0 :=
    (Nat.sub_pos_of_lt (good a ha).1).ne'
  obtain ⟨b,hb,mass⟩ := large_fibre t (fun a => Nat.log 2 (gap a)) pos
    fun a ha => Nat.log_lt_of_lt_pow (posGap a ha)
      ((Nat.sub_le _ _).trans_lt (bound (g a)))
  have pay : L * d ≤ t.card := by omega
  obtain ⟨s,sub,hs⟩ := exists_subset_card_eq
    (Nat.le_of_mul_le_mul_left (pay.trans mass) pos)
  refine ⟨b,s,g,hb,hs,?_⟩
  intro a ha
  obtain ⟨ha',eq⟩ := mem_filter.mp (sub ha)
  have lower := Nat.pow_log_le_self 2 (posGap a ha')
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (gap a)
  rw [eq] at lower
  rw [eq, pow_succ, Nat.mul_comm] at upper
  have more := (good a ha').1
  refine ⟨?_, ?_, (good a ha').2⟩ <;> unfold gap at * <;> omega

end PolyRail.Scale

end

end

section

noncomputable section

namespace PolyRail

open Finset

namespace Scale

variable {I : Type} {d h L D : ℕ}

/-- A gap in [D,2D) leaves its cell and ends before the third
subsequent cell. -/
def Window (D c x y : ℕ) : Prop :=
  c * D ≤ x ∧ x < c * D + D ∧ c * D + D ≤ y ∧ y < c * D + 3 * D

theorem window_of_gap {x y : ℕ} (pos : 0 < D) (lower : x + D ≤ y)
    (upper : y < x + 2 * D) : Window D (x / D) x y := by
  have lo := Nat.div_mul_le_self x D
  have hi := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (x / D))
  rw [Nat.succ_mul] at hi
  unfold Window
  omega

/-- All d marked left endpoints of a label occupy different cells.
Store the pair by its cell, retaining its original contact indices. -/
theorem row_cells (u : Fin h → ℕ) (hu : Function.Injective u)
    (bound : ∀ a, u a < 2^L) (pos : 0 < L) (hh : L*d+1 ≤ h) :
    ∃ (b : ℕ) (cells : Finset ℕ) (lo hi : ℕ → Fin h), b < L ∧ cells.card = d ∧
      ∀ c ∈ cells, Window (2^b) c (u (lo c)) (u (hi c)) := by
  obtain ⟨b,s,g,hb,hs,pairs⟩ := row u hu bound pos hh
  let cell (a : Fin h) := u a / 2^b
  have win (a) (ha : a ∈ s) : Window (2^b) (cell a) (u a) (u (g a)) :=
    window_of_gap (by positivity) (pairs a ha).1 (pairs a ha).2.1
  have separated (a) (ha : a ∈ s) (c) (hc : c ∈ s) (ord : u a < u c) :
      cell a ≠ cell c := by
    intro eq
    have ha' := (win a ha).2.2.1
    rw [eq] at ha'
    exact ((win c hc).2.1.not_ge (ha'.trans ((pairs a ha).2.2 c ord)))
  have inj : Set.InjOn cell ↑s := by
    intro a ha c hc eq
    rcases lt_trichotomy (u a) (u c) with lt | e | gt
    · exact (separated a ha c hc lt eq).elim
    · exact hu e
    · exact (separated c hc a ha gt eq.symm).elim
  have loc (c : ℕ) : ∃ a : Fin h, c ∈ s.image cell → a ∈ s ∧ cell a = c := by
    by_cases hc : c ∈ s.image cell
    · obtain ⟨a,ha,eq⟩ := mem_image.mp hc
      exact ⟨a, fun _ => ⟨ha,eq⟩⟩
    exact ⟨⟨0, by omega⟩,fun h => (hc h).elim⟩
  choose lo hlo using loc
  refine ⟨b,s.image cell,lo,fun c => g (lo c),hb, (card_image_of_injOn inj).trans hs,?_⟩
  intro c hc
  obtain ⟨ha,eq⟩ := hlo c hc
  have w := win (lo c) ha
  rw [eq] at w
  exact w

/-- Keep one residue class simultaneously for all the labels. -/
theorem residue (labels : Finset I) (cells : I → Finset ℕ)
    (size : ∀ i ∈ labels, (cells i).card = d) :
    ∃ t : ℕ, labels.card * d ≤
      3 * ∑ i ∈ labels, ((cells i).filter fun c => c % 3 = t).card := by
  let mass (t : ℕ) := ∑ i ∈ labels, ((cells i).filter fun c => c % 3 = t).card
  obtain ⟨t,_,best⟩ := (range 3).exists_max_image mass ⟨0,mem_range.mpr (by decide)⟩
  refine ⟨t,?_⟩
  have pay := sum_le_card_nsmul _ _ _ best
  rw [card_range,smul_eq_mul] at pay
  apply le_trans _ pay
  unfold mass
  rw [sum_comm]
  have each (i : I) (hi : i ∈ labels) :
      ∑ t ∈ range 3, ((cells i).filter fun c => c % 3 = t).card = d := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem, size i hi]
    exact fun c _ => mem_range.mpr (Nat.mod_lt c (by decide))
  rw [sum_congr rfl each,sum_const,smul_eq_mul]

end Scale

open Scale

/-- Choose common rank and residue scales, with at least one third of
the selected marks retained. Coordinates need only be injective. -/
theorem makeMarks : MakeMarks := by
  intro I instF instD h L z hz hL hh size
  have enough : L*(64*L)+1 ≤ h := by
    rw [← Nat.mul_assoc,Nat.mul_comm L 64,Nat.mul_assoc,← pow_two]
    have sq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
    omega
  let u (i : I) (a : Fin h) := rank z (i,a)
  have hu (i : I) : Function.Injective (u i) := by
    intro a b eq
    exact (Prod.mk.inj (rank_injective hz eq)).2
  have bound (i : I) (a : Fin h) : u i a < 2^L := by
    have lt := rank_lt_card z (i,a)
    rw [Fintype.card_prod,Fintype.card_fin] at lt
    exact lt.trans_le size
  choose b cells lo hi data using fun i => row_cells (u i) (hu i) (bound i) hL enough
  obtain ⟨B,_,many⟩ := large_fibre univ b hL (fun i _ => (data i).1)
  let labels := univ.filter fun i => b i = B
  obtain ⟨t,mass⟩ := residue labels cells (d := 64*L) (fun i _ => (data i).2.1)
  let kept (i : I) := (cells i).filter fun c => c % 3 = t
  have win (i) (hi' : i ∈ labels) (c) (hc : c ∈ kept i) :
      Window (2^B) c (u i (lo i c)) (u i (hi i c)) := by
    rw [← (mem_filter.mp hi').2]
    exact (data i).2.2 c (mem_filter.mp hc).1
  rw [card_univ] at many
  refine ⟨⟨labels,many,kept,fun i _ => (card_filter_le _ _).trans (data i).2.1.le,
    mass,lo,hi,?_,?_⟩⟩
  · intro i hi' j hj c hc he
    exact rank_lt_rank.mp ((win i hi' c hc).2.1.trans_le (win j hj c he).2.2.1)
  intro i hi' j hj c hc e he hn
  have sameC : c % 3 = t := (mem_filter.mp hc).2
  have sameE : e % 3 = t := (mem_filter.mp he).2
  have sep := Nat.mul_le_mul_right (2^B) (show c + 3 ≤ e by omega)
  rw [Nat.add_mul] at sep
  exact rank_lt_rank.mp (((win i hi' c hc).2.2.2.trans_le sep).trans_le (win j hj e he).1)

end PolyRail

end

end

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper

/-! ## Ordered blocks inside prospective jumps

A full block is tagged by its jump. The tags keep distinct jumps separate
even when they contain exactly the same set of labels. Within a jump each
label occurs at most once, so projection to the jump preserves the degree
bound. -/

variable {I : Type} [DecidableEq I] {d : ℕ}

/-- Combine all rows without identifying any two blocks in different rows. -/
private theorem tag_rows (J : Finset I) (rows : I → Finset (Finset I)) :
    ∃ B : Finset (Box I), (∀ b, b ∈ B ↔ b.1 ∈ J ∧ b.2 ∈ rows b.1) ∧
      B.card = ∑ j ∈ J, (rows j).card := by
  let tag (j : I) := (rows j).image (Prod.mk j)
  have dis : (J : Set I).PairwiseDisjoint tag := by
    intro j _ k _ ne
    refine disjoint_left.mpr ?_
    intro b hb hb'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    obtain ⟨v,_,eq⟩ := mem_image.mp hb'
    exact ne (congrArg Prod.fst eq.symm)
  refine ⟨J.biUnion tag, ?_, ?_⟩
  · rintro ⟨j,b⟩
    simp [tag]
  · rw [card_biUnion dis]
    exact sum_congr rfl fun j _ => card_image_of_injective (rows j)
      (fun _ _ eq => congrArg Prod.snd eq)

/-- The surviving labels are distinct within a row. -/
private theorem row_bound {a : I → ℕ} {A : Finset I} (R : Sparse.Groups a d A) :
    R.L.card * d ≤ A.card := by
  calc
    _ = ∑ b ∈ R.L, b.card := (sum_const_nat R.size).symm
    _ = (R.L.biUnion id).card := (card_biUnion R.disjoint).symm
    _ ≤ _ := card_le_card (biUnion_subset.mpr R.sub)

/-- Lose at most one incomplete block per jump. -/
theorem makeBoxes : MakeBoxes := by
  intro I _ _ h L d z inj hd F
  let pos (j i : I) := z (i, F.mark j i)
  have distinct (j : I) : Function.Injective (pos j) :=
    fun _ _ eq => congrArg Prod.fst (inj eq)
  let R (j : I) := Classical.choice (Sparse.groups (pos j) (distinct j) hd (F.marks j))
  obtain ⟨B, mem, card⟩ := tag_rows F.jumps (fun j => (R j).L)
  have sub (b : Box I) (hb : b ∈ B) : b.2 ⊆ F.marks b.1 :=
    (R b.1).sub b.2 ((mem b).mp hb).2
  have jump (b : Box I) (hb : b ∈ B) : b.1 ∈ F.jumps := ((mem b).mp hb).1
  have split : ∀ b ∈ B, ∀ c ∈ B, b.1 = c.1 → b ≠ c → Disjoint b.2 c.2 := by
    rintro ⟨j,b⟩ hb ⟨k,c⟩ hc eq ne
    change j = k at eq
    subst k
    exact (R j).disjoint ((mem _).mp hb).2 ((mem _).mp hc).2
      (fun e => ne (congrArg (Prod.mk j) e))
  have few : B.card ≤ F.r := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [card, sum_mul]
    exact (sum_le_sum fun j _ => row_bound (R j)).trans F.bound
  have kept : (∑ j ∈ F.jumps, (F.marks j).card) ≤ B.card*d + F.jumps.card*d := by
    calc
      _ ≤ ∑ j ∈ F.jumps, ((R j).L.card*d + d) := by
        apply sum_le_sum
        intro j _
        rw [mul_comm _ d, ← Nat.mul_succ]
        exact (R j).count.le
      _ = _ := by rw [card, sum_mul, sum_add_distrib, sum_const_nat (fun _ _ => rfl)]
  have mass : F.r ≤ 4*B.card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_assoc]
    have lower := F.mass
    rw [mul_assoc] at lower
    omega
  refine ⟨{
    r := F.r
    scale := F.scale
    upper := F.upper
    jumps := F.jumps
    low := F.low
    high := F.high
    order := F.order
    apart := F.apart
    labels := F.labels
    disjoint := F.disjoint
    num := F.num
    boxes := B
    size := fun b hb => (R b.1).size b.2 ((mem b).mp hb).2
    sub := fun b hb => (sub b hb).trans (F.sub b.1 (jump b hb))
    jump := jump
    split := split
    degree := ?_
    few := few
    mass := mass
    mark := fun b => F.mark b.1
    inside := fun b hb i hi => F.inside b.1 (jump b hb) i (sub b hb hi)
    separate := ?_
  }⟩
  · intro i hi
    refine le_trans ?_ (F.degree i hi)
    apply card_le_card_of_injOn Prod.fst
    · intro b hb
      obtain ⟨hb', hbi⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨jump b hb', sub b hb' hbi⟩
    · intro b hb c hc eq
      obtain ⟨hb', hbi⟩ := mem_filter.mp hb
      obtain ⟨hc', hci⟩ := mem_filter.mp hc
      exact by_contra fun ne => disjoint_left.mp (split b hb' c hc' eq ne) hbi hci
  · rintro ⟨j,b⟩ hb ⟨k,c⟩ hc ne
    obtain ⟨hj,hb'⟩ := (mem _).mp hb
    obtain ⟨hk,hc'⟩ := (mem _).mp hc
    by_cases eq : j = k
    · subst k
      exact (R j).ordered b hb' c hc' (fun e => ne (congrArg (Prod.mk j) e))
    rcases F.apart j hj k hk eq with lt|gt
    · exact Or.inl fun i hi u hu => (F.inside j hj i ((R j).sub b hb' hi)).2.trans
        (lt.trans (F.inside k hk u ((R k).sub c hc' hu)).1)
    · exact Or.inr fun i hi u hu => (F.inside k hk u ((R k).sub c hc' hu)).2.trans
        (gt.trans (F.inside j hj i ((R j).sub b hb' hi)).1)

end PolyRail

end

end

section

noncomputable section

namespace PolyRail

/-- The dyadic scale, greedy jump selection and consecutive full boxes. -/
theorem makeTable : MakeTable := makeTable_of makeMarks makeBoxes

end PolyRail

end

end
