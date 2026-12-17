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
