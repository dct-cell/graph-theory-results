module

public import LPTLCT.Lower.Foundation
public import Mathlib.Data.Nat.Dist

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

/-- A clean family of row segments. Each tile keeps the marks on its usable
middle portion, in their original order. Each such portion has at least B sampled labels. -/
structure Grid (I V : Type*) [DecidableEq I] [DecidableEq V]
    (W U : Finset V) (R Δ B : ℕ) where
  tiles : Finset I
  marks : I → Finset V
  pos : I → V → ℕ
  hsub : ∀ i ∈ tiles, marks i ⊆ W
  inj : ∀ i ∈ tiles, Set.InjOn (pos i) ↑(marks i)
  bound : ∀ i ∈ tiles, (marks i).card ≤ R
  large : ∀ i ∈ tiles, R ≤ 3 * (marks i).card
  density : W.card * Δ ≤ 10 * ∑ i ∈ tiles, (marks i).card
  degree : ∀ y ∈ W, #{i ∈ tiles | y ∈ marks i} ≤ 32 * Δ
  hsample : ∀ i ∈ tiles, B ≤ (marks i ∩ U).card

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B : ℕ}

/-- A family of simple alternating chains. The row segments and connecting
labels are globally distinct. Each path has three interior marked contacts
with widely separated steps, subject to the linkage capacity of each group. -/
structure Packing (A : Grid I V W U R Δ B) (grp : V → Finset V)
    (m n gap sep : ℕ) where
  tile : Fin m → Fin n → I
  label : Fin m → Fin (n+1) → V
  pick : Fin m → Fin 3 → Fin n
  gate : Fin m → Fin 3 → V
  tile_inj : Function.Injective (fun z : Fin m × Fin n => tile z.1 z.2)
  label_inj : Function.Injective (fun z : Fin m × Fin (n+1) => label z.1 z.2)
  gate_inj : Function.Injective (fun z : Fin m × Fin 3 => gate z.1 z.2)
  tile_mem : ∀ i j, tile i j ∈ A.tiles
  label_mem : ∀ i j, label i j ∈ W \ U
  enter : ∀ i j, label i j.castSucc ∈ A.marks (tile i j)
  exit : ∀ i j, label i j.succ ∈ A.marks (tile i j)
  far : ∀ i j, sep ≤ Nat.dist (A.pos (tile i j) (label i j.castSucc))
    (A.pos (tile i j) (label i j.succ))
  mono : ∀ i, StrictMono (pick i)
  spacing : ∀ i a b, a < b → (pick i a).val + gap + 1 ≤ (pick i b).val
  gate_mem : ∀ i a, gate i a ∈ U
  marked : ∀ i a, gate i a ∈ A.marks (tile i (pick i a))
  cap : ∀ y ∈ U, #{z : Fin m × Fin 3 | gate z.1 z.2 ∈ grp y} ≤ 3

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

/-- Explicit numerical conditions for collecting m chains of n steps,
with three chosen steps per chain. In particular, when only one chain is
needed, no bound on the group size is imposed. -/
structure Sizes (K u R Δ B Λ m n gap sep : ℕ) : Prop where
  labels : 0 < K
  width : 0 < R
  degree : R ≤ Δ
  samples : 4 ≤ B
  length : n+2 ≤ sep
  room : 240*sep ≤ R
  height : 100*(n+2) ≤ Δ
  spaced : 2*gap+3 ≤ n
  sparse : 100000*u ≤ K
  few : 100000*m*R ≤ K
  groups : 100000*(m-1)*Λ*R ≤ B*K

variable {K u R Δ B Λ m n gap sep : ℕ}

/-- Cost of discarding all tiles with fewer than three fresh sampled
labels. Each such tile has lost at least half of its sample. -/
private lemma Sizes.group_cost (h : Sizes K u R Δ B Λ m n gap sep)
    {bad : ℕ} (bound : bad*B ≤ (m-1)*3*Λ*(64*Δ)) :
    100000*(bad*R) ≤ 192*(K*Δ) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B from lt_of_lt_of_le (by decide) h.samples)
  calc
    _ = 100000*R*(bad*B) := by ring
    _ ≤ 100000*R*((m-1)*3*Λ*(64*Δ)) := Nat.mul_le_mul_left _ bound
    _ = 192*(100000*(m-1)*Λ*R)*Δ := by ring
    _ ≤ 192*(B*K)*Δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.groups)
    _ = _ := by ring

/-- The incidence surplus still dominates both pruning thresholds after
deleting all previous rows, joining labels and contaminated tiles. -/
lemma Sizes.surplus (h : Sizes K u R Δ B Λ m n gap sep)
    {mass left rows cols bad : ℕ}
    (dense : K*Δ ≤ 10*mass) (wide : rows*R ≤ 3*mass)
    (small : cols ≤ K) (hit : bad*B ≤ (m-1)*3*Λ*(64*Δ))
    (loss : mass ≤ left + (m*n + bad)*R + (u + m*(n+1))*(32*Δ)) :
    rows * (8*sep) + cols * (n+2) < left := by
  have w := h.width
  have d := h.degree
  have ll := h.length
  have rr := h.room
  have positive : 0 < K*Δ := Nat.mul_pos h.labels (by omega)
  have rowPrice := Nat.mul_le_mul_left rows h.room
  have colPrice := Nat.mul_le_mul small h.height
  have lostTiles : 100000*(m*n*R) ≤ K*Δ := by
    calc
      _ = 100000*m*R*n := by ring
      _ ≤ K*Δ := Nat.mul_le_mul h.few (by omega)
  have lostJoin : 100000*(u + m*(n+1))*(32*Δ) ≤ 64*(K*Δ) := by
    have mm := Nat.mul_le_mul_left (100000*m) (show n+1 ≤ R by omega)
    have sum : 100000*(u + m*(n+1)) ≤ 2*K := by
      linarith only [mm,h.sparse,h.few]
    exact (Nat.mul_le_mul_right _ sum).trans_eq (by ring)
  have lostGroups := h.group_cost hit
  linarith only [positive,dense,wide,rowPrice,colPrice,lostTiles,lostJoin,lostGroups,loss]

/-- A concrete common choice of length, gap and separation. -/
theorem sizes_std {K u R Δ B Λ m : ℕ}
    (hk : 0 < K) (hr : 10000 ≤ R) (hd : R ≤ Δ) (hb : 4 ≤ B)
    (hu : 100000*u ≤ K) (hm : 100000*m*R ≤ K)
    (hg : 100000*m*Λ*R ≤ B*K) :
    Sizes K u R Δ B Λ m (R/1000) (R/3000) (R/300) where
  labels := hk
  width := by omega
  degree := hd
  samples := hb
  length := by omega
  room := by omega
  height := by omega
  spaced := by omega
  sparse := hu
  few := hm
  groups := le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le m 1)))) hg

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

omit [DecidableEq I] in
/-- Count the same incidences by their labels. -/
lemma incidence_flip (marks : I → Finset V) (rows : Finset I) (cols : Finset V) :
    (∑ i ∈ rows, (marks i ∩ cols).card) = ∑ y ∈ cols, #{i ∈ rows | y ∈ marks i} := by
  have as_filter (i : I) : marks i ∩ cols = cols.filter (· ∈ marks i) := by
    ext y
    simp [and_comm]
  simp only [as_filter, card_filter]
  rw [sum_comm]

/-- The surplus over the two simultaneous degree thresholds survives
deletion of any deficient vertex. -/
lemma prune (marks : I → Finset V) {a b : ℕ} (rows : Finset I) (cols : Finset V)
    (mass : rows.card * a + cols.card * b < ∑ i ∈ rows, (marks i ∩ cols).card) :
    ∃ S ⊆ rows, ∃ T ⊆ cols, S.Nonempty ∧
      (∀ i ∈ S, a ≤ (marks i ∩ T).card) ∧
      (∀ y ∈ T, b ≤ #{i ∈ S | y ∈ marks i}) := by
  by_cases hr : ∀ i ∈ rows, a ≤ (marks i ∩ cols).card
  · by_cases hc : ∀ y ∈ cols, b ≤ #{i ∈ rows | y ∈ marks i}
    · have ne : rows.Nonempty := by
        by_contra! h
        simp [h] at mass
      exact ⟨rows,Subset.rfl,cols,Subset.rfl,ne,hr,hc⟩
    · push Not at hc
      obtain ⟨y,hy,defect⟩ := hc
      have small := sum_erase_add cols (fun z => #{i ∈ rows | z ∈ marks i}) hy
      have pos : rows.card * a + (cols.erase y).card * b <
          ∑ i ∈ rows, (marks i ∩ cols.erase y).card := by
        rw [incidence_flip]
        rw [incidence_flip, ← card_erase_add_one hy, add_mul, one_mul] at mass
        omega
      obtain ⟨S,sub,T,sub',good⟩ := prune marks rows (cols.erase y) pos
      exact ⟨S,sub,T,sub'.trans (erase_subset _ _),good⟩
  · push Not at hr
    obtain ⟨i,hi,defect⟩ := hr
    have small := sum_erase_add rows (fun j => (marks j ∩ cols).card) hi
    have pos : (rows.erase i).card * a + cols.card * b <
        ∑ j ∈ rows.erase i, (marks j ∩ cols).card := by
      rw [← card_erase_add_one hi, add_mul, one_mul] at mass
      omega
    obtain ⟨S,sub,T,sub',good⟩ := prune marks (rows.erase i) cols pos
    exact ⟨S,sub.trans (erase_subset _ _),T,sub',good⟩
termination_by rows.card + cols.card
decreasing_by
  · have := card_erase_add_one hy
    omega
  · have := card_erase_add_one hi
    omega

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- A row of high degree has a position far from the entrance, even after
excluding all labels visited in the preceding part of the chain. -/
private lemma far_fresh (s seen : Finset V) (p : V → ℕ) (c d : ℕ)
    (inj : Set.InjOn p ↑s) (large : 8*d ≤ s.card) (small : seen.card < d) :
    ∃ y ∈ s, y ∉ seen ∧ d ≤ Nat.dist (p y) c := by
  let near := s.filter fun y => Nat.dist (p y) c < d
  have bound : near.card ≤ 2*d := by
    rw [← card_range (2*d)]
    apply card_le_card_of_injOn (fun y => p y + d - c)
    · intro y h
      have h' := (mem_filter.mp h).2
      rw [Nat.dist] at h'
      apply mem_range.mpr
      change p y + d - c < 2 * d
      omega
    · intro x hx y hy eq
      obtain ⟨mx,dx⟩ := mem_filter.mp hx
      obtain ⟨my,dy⟩ := mem_filter.mp hy
      apply inj mx my
      rw [Nat.dist] at dx dy
      dsimp only at eq
      omega
  obtain ⟨y,hy,avoid⟩ := exists_mem_notMem_of_card_lt_card
    (show (seen ∪ near).card < s.card from lt_of_le_of_lt (card_union_le _ _) (by omega))
  have away := not_or.mp (mt mem_union.mpr avoid)
  exact ⟨y,hy,away.1,le_of_not_gt fun small => away.2 (mem_filter.mpr ⟨hy,small⟩)⟩

private lemma injective_cons {α : Type*} [DecidableEq α] {n : ℕ} {x : α} {f : Fin n → α}
    (inj : Function.Injective f) (hx : x ∉ univ.image f) :
    Function.Injective (Fin.cons x f : Fin (n+1) → α) := by
  intro i j h
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  · simp only [Fin.cons_zero, Fin.cons_succ] at h
    exact (hx (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)).elim
  · simp only [Fin.cons_zero, Fin.cons_succ] at h
    exact (hx (mem_image.mpr ⟨_,mem_univ _,h⟩)).elim
  · simp only [Fin.cons_succ] at h
    exact congrArg Fin.succ (inj h)

omit [DecidableEq I] [DecidableEq V] in
/-- A sequence of fresh rows connected by fresh labels, with the two
connecting labels on each internal row separated by at least d. -/
private structure Thread (rows : Finset I) (marks : I → Finset V)
    (pos : I → V → ℕ) (d l : ℕ) where
  x : Fin (l+1) → I
  y : Fin l → V
  xin : Function.Injective x
  yin : Function.Injective y
  row : ∀ i, x i ∈ rows
  both : ∀ j, y j ∈ marks (x j.castSucc) ∧ y j ∈ marks (x j.succ)
  span : ∀ j k : Fin l, j.val + 1 = k.val →
    d ≤ Nat.dist (pos (x j.succ) (y j)) (pos (x j.succ) (y k))

private lemma thread (rows : Finset I) (marks : I → Finset V) (pos : I → V → ℕ)
    {d L : ℕ} (hne : rows.Nonempty) (hinj : ∀ i ∈ rows, Set.InjOn (pos i) ↑(marks i))
    (hrow : ∀ i ∈ rows, 8*d ≤ (marks i).card)
    (hcol : ∀ y ∈ rows.biUnion marks, L+2 ≤ #{i ∈ rows | y ∈ marks i})
    (hsize : L+2 ≤ d) (l : ℕ) (hl : l ≤ L+1) :
    Nonempty (Thread rows marks pos d l) := by
  induction l with
  | zero =>
    obtain ⟨a,ha⟩ := hne
    exact ⟨⟨fun _ => a,Fin.elim0,fun i j _ => Fin.ext (by omega),
      fun i => Fin.elim0 i, fun _ => ha, fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  | succ l ih =>
    obtain ⟨p⟩ := ih (by omega)
    let a := p.x 0
    let c := if h : 0 < l then pos a (p.y ⟨0,h⟩) else 0
    have ha : a ∈ rows := p.row 0
    have sm : (univ.image p.y).card < d := by
      apply lt_of_le_of_lt card_image_le
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨y,hy,fy,far⟩ :=
      far_fresh (marks a) _ (pos a) c d (hinj a ha) (hrow a ha) sm
    have deg := hcol y (mem_biUnion.mpr ⟨a,ha,hy⟩)
    have fe : (univ.image p.x).card < #{i ∈ rows | y ∈ marks i} := by
      apply lt_of_le_of_lt card_image_le
      rw [card_univ, Fintype.card_fin]
      omega
    obtain ⟨x,hx,fx⟩ := exists_mem_notMem_of_card_lt_card fe
    obtain ⟨mx,my⟩ := mem_filter.mp hx
    refine ⟨⟨Fin.cons x p.x,Fin.cons y p.y,
      injective_cons p.xin fx,injective_cons p.yin fy,?_,?_,?_⟩⟩
    · intro i
      induction i using Fin.cases
      · simpa only [Fin.cons_zero] using mx
      · simpa only [Fin.cons_succ] using p.row _
    · intro j
      induction j using Fin.cases with
      | zero =>
        simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using And.intro my hy
      | succ j =>
        simpa only [Fin.castSucc_succ, Fin.cons_succ] using p.both j
    · intro j k hjk
      induction k using Fin.cases with
      | zero => simp only [Fin.val_zero] at hjk; omega
      | succ k =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.val_zero,Fin.val_succ] at hjk
          have hl0 : 0 < l := by omega
          have hk0 : k = ⟨0,hl0⟩ := by ext; simp; omega
          dsimp only [c] at far
          simp only [hl0, dite_true] at far
          simpa only [Fin.cons_succ, Fin.cons_zero, hk0] using far
        | succ j =>
          simp only [Fin.val_succ] at hjk
          simpa only [Fin.cons_succ] using p.span j k (by omega)

/-- Alternating row-to-row chain for the high-circumference case. -/
theorem high (rows : Finset I) (marks : I → Finset V) (pos : I → V → ℕ)
    {d L : ℕ} (hne : rows.Nonempty) (hinj : ∀ i ∈ rows, Set.InjOn (pos i) ↑(marks i))
    (hrow : ∀ i ∈ rows, 8*d ≤ (marks i).card)
    (hcol : ∀ y ∈ rows.biUnion marks, L+2 ≤ #{i ∈ rows | y ∈ marks i})
    (hsize : L+2 ≤ d) :
    ∃ x : Fin (L+2) → I, ∃ y : Fin (L+1) → V, Function.Injective x ∧
      Function.Injective y ∧ (∀ i, x i ∈ rows) ∧
      (∀ j, y j ∈ marks (x j.castSucc) ∧ y j ∈ marks (x j.succ)) ∧
      ∀ l : Fin L, d ≤ Nat.dist (pos (x l.succ.castSucc) (y l.castSucc))
        (pos (x l.succ.castSucc) (y l.succ)) := by
  obtain ⟨p⟩ := thread rows marks pos hne hinj hrow hcol hsize (L+1) le_rfl
  refine ⟨p.x,p.y,p.xin,p.yin,p.row,p.both,fun l => ?_⟩
  simpa only [Fin.succ_castSucc] using p.span l.castSucc l.succ rfl

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B : ℕ} (A : Grid I V W U R Δ B)

namespace Grid

/-- The sum over all clean middle row segments. -/
def mass := ∑ i ∈ A.tiles, (A.marks i).card

/-- A row must have at least three remaining choices for its contact. -/
def bad (Z : Finset V) := A.tiles.filter fun i => ((A.marks i ∩ U) \ Z).card < 3

lemma room {S : Finset I} (sub : S ⊆ A.tiles) :
    S.card*R ≤ 3*A.mass := by
  calc
    _ = ∑ _ ∈ S, R := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ S, 3*(A.marks i).card :=
      sum_le_sum fun i hi => A.large i (sub hi)
    _ = 3*(∑ i ∈ S, (A.marks i).card) := by rw [mul_sum]
    _ ≤ 3*A.mass := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

lemma cap {S : Finset I} (sub : S ⊆ A.tiles) (Y : Finset V) :
    (∑ i ∈ S, (A.marks i ∩ Y).card) ≤ Y.card*(32*Δ) := by
  rw [incidence_flip]
  have term : ∀ y ∈ Y, #{i ∈ S | y ∈ A.marks i} ≤ 32*Δ := by
    intro y _
    by_cases hy : y ∈ W
    · exact le_trans (card_le_card (filter_subset_filter _ sub)) (A.degree y hy)
    · have empty : S.filter (fun i => y ∈ A.marks i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨m,v⟩ := mem_filter.mp hi
        exact hy (A.hsub i (sub m) v)
      rw [empty,card_empty]
      exact Nat.zero_le _
  simpa only [smul_eq_mul] using sum_le_card_nsmul Y _ (32*Δ) term

/-- Only a small number of segments can lose almost all their samples. -/
lemma bad_card (Z : Finset V) (b : 4 ≤ B) :
    (A.bad Z).card * B ≤ Z.card * (64*Δ) := by
  have term (i : I) (hi : i ∈ A.bad Z) : B ≤ 2*(A.marks i ∩ Z).card := by
    obtain ⟨mi,small⟩ := mem_filter.mp hi
    have hs := A.hsample i mi
    have div := card_sdiff_add_card_inter (A.marks i ∩ U) Z
    have cmp : (A.marks i ∩ U ∩ Z).card ≤ (A.marks i ∩ Z).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hyu,hz⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(mem_inter.mp hyu).1,hz⟩
    omega
  calc
    _ = ∑ _ ∈ A.bad Z, B := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ A.bad Z, 2*(A.marks i ∩ Z).card := sum_le_sum term
    _ = 2*(∑ i ∈ A.bad Z, (A.marks i ∩ Z).card) := by rw [mul_sum]
    _ ≤ 2*(Z.card*(32*Δ)) := Nat.mul_le_mul_left _ (A.cap (filter_subset _ _) Z)
    _ = _ := by ring

lemma lost_rows (X : Finset I) :
    A.mass ≤ (∑ i ∈ A.tiles \ X, (A.marks i).card) + X.card*R := by
  let s := A.tiles ∩ X
  have hs : s ⊆ A.tiles := inter_subset_left
  have eq : A.tiles \ s = A.tiles \ X := by
    ext i
    simp [s]
  have split := sum_sdiff hs (f := fun i => (A.marks i).card)
  rw [eq] at split
  have est : (∑ i ∈ s, (A.marks i).card) ≤ s.card*R := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul s (fun i => (A.marks i).card) R
      (fun i hi => A.bound i (hs hi))
  exact split.ge.trans (Nat.add_le_add_left
    (est.trans (Nat.mul_le_mul_right R (card_le_card inter_subset_right))) _)

lemma lost_labels {S : Finset I} (sub : S ⊆ A.tiles) (Y : Finset V) :
    (∑ i ∈ S, (A.marks i).card) ≤
      (∑ i ∈ S, (A.marks i ∩ (W \ Y)).card) + Y.card*(32*Δ) := by
  have split (i : I) (hi : i ∈ S) : A.marks i \ Y = A.marks i ∩ (W \ Y) := by
    ext y
    constructor
    · intro h
      obtain ⟨hm,hn⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨hm, mem_sdiff.mpr ⟨A.hsub i (sub hi) hm,hn⟩⟩
    · intro h
      obtain ⟨hm,hn⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨hm,(mem_sdiff.mp hn).2⟩
  calc
    _ = ∑ i ∈ S, ((A.marks i ∩ (W \ Y)).card + (A.marks i ∩ Y).card) := by
      apply sum_congr rfl
      intro i hi
      rw [← split i hi, card_sdiff_add_card_inter]
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (A.cap sub Y) _

end Grid

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B Λ m n gap sep : ℕ} (A : Grid I V W U R Δ B)

/-- After one round of exclusions, recover a nonempty bipartite graph
meeting both of the minimum-degree requirements for a fresh chain.
The three kinds of used objects play different roles: X are the tiles,
Y are the joining labels and Z is the union of used contact groups. -/
lemma Grid.keep (h : Sizes W.card U.card R Δ B Λ m n gap sep)
    (X : Finset I) (Y Z : Finset V)
    (hx : X.card ≤ m*n) (hy : Y.card ≤ m*(n+1)) (hz : Z.card ≤ (m-1)*3*Λ) :
    ∃ S ⊆ A.tiles \ (X ∪ A.bad Z), ∃ T ⊆ W \ (U ∪ Y), S.Nonempty ∧
      (∀ i ∈ S, 8*sep ≤ (A.marks i ∩ T).card) ∧
      (∀ y ∈ T, n+2 ≤ #{i ∈ S | y ∈ A.marks i}) := by
  let rows := A.tiles \ (X ∪ A.bad Z)
  let cols := W \ (U ∪ Y)
  have sub : rows ⊆ A.tiles := sdiff_subset
  have rowCost := (A.lost_rows (X ∪ A.bad Z)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right R ((card_union_le _ _).trans (Nat.add_le_add_right hx _))) _)
  have colCost := (A.lost_labels sub (U ∪ Y)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add_left hy _))) _)
  have contaminated := (A.bad_card Z h.samples).trans (Nat.mul_le_mul_right _ hz)
  have total : A.mass ≤ (∑ i ∈ rows, (A.marks i ∩ cols).card) +
      (m*n + (A.bad Z).card)*R + (U.card + m*(n+1))*(32*Δ) := by
    apply (rowCost.trans (Nat.add_le_add_right colCost _)).trans_eq
    exact add_right_comm _ _ _
  have positive := h.surplus (mass := A.mass) A.density (A.room sub)
    (card_le_card (show cols ⊆ W from sdiff_subset)) contaminated total
  exact prune A.marks rows cols positive

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {V : Type*} [DecidableEq V]

/-- An elementary system of distinct representatives when every choice
set has at least the number of requested points. -/
lemma distinct_choices (t : ℕ) (s : Fin t → Finset V) (large : ∀ i, t ≤ (s i).card) :
    ∃ f : Fin t → V, Function.Injective f ∧ ∀ i, f i ∈ s i := by
  induction t with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨f,inj,m⟩ := ih (fun i => s i.succ)
      (fun i => (Nat.le_succ _).trans (large _))
    have few : (univ.image f).card < (s 0).card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_univ,Fintype.card_fin]
      exact large 0
    obtain ⟨a,ha,fresh⟩ := exists_mem_notMem_of_card_lt_card few
    refine ⟨Fin.cons a f, ?_, ?_⟩
    · intro i j he
      induction i using Fin.cases <;> induction j using Fin.cases
      · rfl
      · simp only [Fin.cons_zero,Fin.cons_succ] at he
        exact (fresh (mem_image.mpr ⟨_,mem_univ _,he.symm⟩)).elim
      · simp only [Fin.cons_zero,Fin.cons_succ] at he
        exact (fresh (mem_image.mpr ⟨_,mem_univ _,he⟩)).elim
      · simp only [Fin.cons_succ] at he
        exact congrArg Fin.succ (inj he)
    · intro i
      induction i using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using ha
      | succ i => simpa only [Fin.cons_succ] using m i

/-- Three step indices, leaving at least gap complete steps between
any two consecutive choices. -/
lemma choose_three {n gap : ℕ} (h : 2*gap+3 ≤ n) :
    ∃ p : Fin 3 → Fin n, StrictMono p ∧
      ∀ i j, i < j → (p i).val + gap + 1 ≤ (p j).val := by
  have bound (i : Fin 3) : i.val*(gap+1) < n := by
    have := Nat.mul_le_mul_right (gap+1) (show i.val ≤ 2 by omega)
    omega
  let p : Fin 3 → Fin n := fun i => ⟨i.val*(gap+1),bound i⟩
  have far (i j : Fin 3) (hij : i < j) : (p i).val + gap + 1 ≤ (p j).val := by
    have raw := Nat.mul_le_mul_right (gap+1) (show i.val+1 ≤ j.val from hij)
    rw [add_mul,one_mul] at raw
    exact le_trans (add_assoc _ _ _).le raw
  refine ⟨p,fun i j hij => ?_,far⟩
  change (p i).val < (p j).val
  have := far i j hij
  omega

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B Λ m n gap sep : ℕ} (A : Grid I V W U R Δ B)

/-- One chain, before imposing compatibility with the others. -/
structure Strip (A : Grid I V W U R Δ B) (n gap sep : ℕ) where
  tile : Fin n → I
  label : Fin (n+1) → V
  pick : Fin 3 → Fin n
  gate : Fin 3 → V
  tile_inj : Function.Injective tile
  label_inj : Function.Injective label
  gate_inj : Function.Injective gate
  tile_mem : ∀ j, tile j ∈ A.tiles
  label_mem : ∀ j, label j ∈ W \ U
  enter : ∀ j, label j.castSucc ∈ A.marks (tile j)
  exit : ∀ j, label j.succ ∈ A.marks (tile j)
  far : ∀ j, sep ≤ Nat.dist (A.pos (tile j) (label j.castSucc))
    (A.pos (tile j) (label j.succ))
  mono : StrictMono pick
  spacing : ∀ a b, a < b → (pick a).val + gap + 1 ≤ (pick b).val
  gate_mem : ∀ a, gate a ∈ U
  marked : ∀ a, gate a ∈ A.marks (tile (pick a))

/-- One more strip that avoids the used tiles X, used labels Y and
used contact groups Z. The end rows of the chain obtained from `high`
are discarded, leaving exactly n internal steps. -/
lemma Grid.fresh (h : Sizes W.card U.card R Δ B Λ m n gap sep)
    (X : Finset I) (Y Z : Finset V)
    (hx : X.card ≤ m*n) (hy : Y.card ≤ m*(n+1)) (hz : Z.card ≤ (m-1)*3*Λ) :
    ∃ p : Strip A n gap sep, (∀ j, p.tile j ∉ X) ∧
      (∀ j, p.label j ∉ Y) ∧ (∀ a, p.gate a ∉ Z) := by
  obtain ⟨S,ss,T,tt,nonempty,hrow,hcol⟩ := A.keep h X Y Z hx hy hz
  have sub (i : I) (hi : i ∈ S) := mem_sdiff.mp (ss hi)
  let f := fun i => A.marks i ∩ T
  have inj : ∀ i ∈ S, Set.InjOn (A.pos i) ↑(f i) := by
    intro i hi y hy z hz eq
    exact A.inj i (sub i hi).1 (mem_inter.mp hy).1 (mem_inter.mp hz).1 eq
  have cols : ∀ y ∈ S.biUnion f, n+2 ≤ #{i ∈ S | y ∈ f i} := by
    intro y hy
    obtain ⟨i,_,hy⟩ := mem_biUnion.mp hy
    have my : y ∈ T := (mem_inter.mp hy).2
    simpa only [f,mem_inter,my,and_true] using hcol y my
  obtain ⟨x,y,ix,iy,row,both,far⟩ :=
    high S f A.pos nonempty inj hrow cols h.length
  let tile := fun j : Fin n => x j.succ.castSucc
  have live j := sub _ (row ((j : Fin n).succ.castSucc))
  have live' (j : Fin n) : tile j ∈ A.tiles ∧ tile j ∉ X ∧ tile j ∉ A.bad Z :=
    ⟨(live j).1, not_or.mp (mt mem_union.mpr (live j).2)⟩
  have terminal (j : Fin (n+1)) : y j ∈ W \ U ∧ y j ∉ Y := by
    have kept := tt (mem_inter.mp (both j).1).2
    obtain ⟨mw,apart⟩ := mem_sdiff.mp kept
    obtain ⟨nu,ny⟩ := not_or.mp (mt mem_union.mpr apart)
    exact ⟨mem_sdiff.mpr ⟨mw,nu⟩,ny⟩
  obtain ⟨pick,mono,spacing⟩ := choose_three h.spaced
  let options := fun a => (A.marks (tile (pick a)) ∩ U) \ Z
  have three (a : Fin 3) : 3 ≤ (options a).card := by
    exact le_of_not_gt (fun few => (live' (pick a)).2.2
      (mem_filter.mpr ⟨(live' (pick a)).1,few⟩))
  obtain ⟨gate,gi,gs⟩ := distinct_choices 3 options three
  have gm (a : Fin 3) := mem_inter.mp (mem_sdiff.mp (gs a)).1
  refine ⟨⟨tile,y,pick,gate,?_,iy,gi,fun j => (live' j).1,
    fun j => (terminal j).1,?_,?_,far,mono,spacing,fun a => (gm a).2,fun a => (gm a).1⟩,
    fun j => (live' j).2.1, fun j => (terminal j).2,fun a => (mem_sdiff.mp (gs a)).2⟩
  · intro i j eq
    have aux : i.succ.castSucc = j.succ.castSucc := ix eq
    exact Fin.succ_injective _ (Fin.castSucc_injective _ aux)
  · intro j
    simpa only [tile, Fin.succ_castSucc] using (mem_inter.mp (both j.castSucc).2).1
  · intro j
    exact (mem_inter.mp (both j.succ).1).1

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B Λ m k n gap sep : ℕ}
    {A : Grid I V W U R Δ B} {grp : V → Finset V}

/-- The support and all the contact groups of different strips are
disjoint. Within a single strip, up to three contacts can be in one group. -/
structure Apart (grp : V → Finset V) (p q : Strip A n gap sep) : Prop where
  tile : ∀ j l, p.tile j ≠ q.tile l
  label : ∀ j l, p.label j ≠ q.label l
  group : ∀ a b, grp (p.gate a) ≠ grp (q.gate b)

lemma Apart.symm {p q : Strip A n gap sep} (h : Apart grp p q) : Apart grp q p :=
  ⟨fun j l => (h.tile l j).symm,fun j l => (h.label l j).symm,
    fun a b => (h.group b a).symm⟩

private lemma next_strip (groups : ∀ y ∈ U, (grp y).card ≤ Λ)
    (self : ∀ y ∈ U, y ∈ grp y)
    (h : Sizes W.card U.card R Δ B Λ m n gap sep)
    (f : Fin k → Strip A n gap sep) (hk : k < m) :
    ∃ p : Strip A n gap sep, ∀ j, Apart grp p (f j) := by
  let X := (univ : Finset (Fin k × Fin n)).image (fun z => (f z.1).tile z.2)
  let Y := (univ : Finset (Fin k × Fin (n+1))).image (fun z => (f z.1).label z.2)
  let g := fun z : Fin k × Fin 3 => grp ((f z.1).gate z.2)
  let Z := univ.biUnion g
  have hx : X.card ≤ m*n := by
    apply le_trans card_image_le
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hk.le
  have hy : Y.card ≤ m*(n+1) := by
    apply le_trans card_image_le
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hk.le
  have hz : Z.card ≤ (m-1)*3*Λ := by
    have cost : (∑ z, (g z).card) ≤ k*3*Λ := by
      simpa only [card_univ, Fintype.card_prod, Fintype.card_fin,smul_eq_mul] using
        sum_le_card_nsmul univ (fun z => (g z).card) Λ
          (fun z _ => groups _ ((f z.1).gate_mem z.2))
    exact card_biUnion_le.trans (cost.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨p,pt,pl,pg⟩ := A.fresh h X Y Z hx hy hz
  refine ⟨p,fun j => ⟨?_,?_,?_⟩⟩
  · intro i l he
    exact pt i (mem_image.mpr ⟨(j,l),mem_univ _,he.symm⟩)
  · intro i l he
    exact pl i (mem_image.mpr ⟨(j,l),mem_univ _,he.symm⟩)
  · intro i l he
    have mem := self _ (p.gate_mem i)
    rw [he] at mem
    exact pg i (mem_biUnion.mpr ⟨(j,l),mem_univ _,mem⟩)

/-- Repeat the construction, selecting a fresh strip only after committing
to all the choices on the previous strips. -/
lemma Grid.many (A : Grid I V W U R Δ B) (grp : V → Finset V)
    (groups : ∀ y ∈ U, (grp y).card ≤ Λ) (self : ∀ y ∈ U, y ∈ grp y)
    (h : Sizes W.card U.card R Δ B Λ m n gap sep) (k : ℕ) (hk : k ≤ m) :
    ∃ f : Fin k → Strip A n gap sep, ∀ i j, i ≠ j → Apart grp (f i) (f j) := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f,apart⟩ := ih (by omega)
    obtain ⟨p,fresh⟩ := next_strip groups self h f hk
    refine ⟨Fin.cons p f, ?_⟩
    intro i j ne
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => simpa only [Fin.cons_zero, Fin.cons_succ] using fresh j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ] using (fresh i).symm
      | succ j =>
        simpa only [Fin.cons_succ] using apart i j (fun he => ne (congrArg Fin.succ he))

end LargeTransversals.Upper.Physical.Greedy

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical.Greedy
open Finset

/-!
## Disjoint chains through a missed block

A chain uses distinct row segments with distinct non-sampled connecting
labels. Three sampled labels are selected on widely separated segments.
Every group of sampled labels is used by at most one chain.
-/

variable {I V : Type*} [DecidableEq I] [DecidableEq V]
    {W U : Finset V} {R Δ B Λ m n gap sep : ℕ}

private lemma join_inj {α β γ : Type*} (f : α → β → γ)
    (one : ∀ i, Function.Injective (f i))
    (different : ∀ i j, i ≠ j → ∀ a b, f i a ≠ f j b) :
    Function.Injective (fun z : α × β => f z.1 z.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change f i a = f j b at eq
  have same : i = j := Classical.byContradiction fun ne => different i j ne a b eq
  subst j
  exact Prod.ext rfl (one i eq)

private lemma gate_capacity {A : Grid I V W U R Δ B}
    (grp : V → Finset V)
    (classify : ∀ y ∈ U, ∀ z ∈ U, z ∈ grp y → grp y = grp z)
    (f : Fin m → Strip A n gap sep)
    (apart : ∀ i j, i ≠ j → Apart grp (f i) (f j)) :
    ∀ y ∈ U, #{z : Fin m × Fin 3 | (f z.1).gate z.2 ∈ grp y} ≤ 3 := by
  intro y hy
  let s := univ.filter (fun z : Fin m × Fin 3 => (f z.1).gate z.2 ∈ grp y)
  have tag (z : Fin m × Fin 3) (hz : z ∈ s) :
      grp y = grp ((f z.1).gate z.2) :=
    classify y hy _ ((f z.1).gate_mem z.2) (mem_filter.mp hz).2
  calc
    s.card ≤ (univ : Finset (Fin 3)).card := by
      apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
      intro z hz w hw eq
      apply Prod.ext _ eq
      by_contra ne
      exact (apart z.1 w.1 ne).group z.2 w.2 ((tag z hz).symm.trans (tag w hw))
    _ = 3 := by rw [card_univ,Fintype.card_fin]

/-- Pack m disjoint chains with three globally compatible contacts each.
Taking the groups to be singletons gives the case of a full linkage. -/
theorem pack (A : Grid I V W U R Δ B) (grp : V → Finset V)
    {m n gap sep Λ : ℕ}
    (groups : ∀ y ∈ U, (grp y).card ≤ Λ)
    (classify : ∀ y ∈ U, ∀ z ∈ U, z ∈ grp y → grp y = grp z)
    (self : ∀ y ∈ U, y ∈ grp y)
    (h : Sizes W.card U.card R Δ B Λ m n gap sep) :
    Nonempty (Packing A grp m n gap sep) := by
  obtain ⟨f,apart⟩ := A.many grp groups self h m le_rfl
  exact ⟨{
    tile := fun i => (f i).tile
    label := fun i => (f i).label
    pick := fun i => (f i).pick
    gate := fun i => (f i).gate
    tile_inj := join_inj _ (fun i => (f i).tile_inj)
      (fun i j ne => (apart i j ne).tile)
    label_inj := join_inj _ (fun i => (f i).label_inj)
      (fun i j ne => (apart i j ne).label)
    gate_inj := join_inj _ (fun i => (f i).gate_inj)
      (fun i j ne a b eq => (apart i j ne).group a b (congrArg grp eq))
    tile_mem := fun i => (f i).tile_mem
    label_mem := fun i => (f i).label_mem
    enter := fun i => (f i).enter
    exit := fun i => (f i).exit
    far := fun i => (f i).far
    mono := fun i => (f i).mono
    spacing := fun i => (f i).spacing
    gate_mem := fun i => (f i).gate_mem
    marked := fun i => (f i).marked
    cap := gate_capacity grp classify f apart
  }⟩

end LargeTransversals.Upper.Physical.Greedy

end

end
