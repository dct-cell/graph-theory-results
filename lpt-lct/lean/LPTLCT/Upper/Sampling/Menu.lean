module

public import LPTLCT.Upper.Sampling.ChoicePart1

@[expose] public section

section

noncomputable section

/-!
# The choices made in a single panel

All sets in a menu use physical coordinates rather than row numbers.
The layer will be built only on the gates that survive the common wall.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit

variable {W : Type*} [DecidableEq W] [Fintype W] {G : SimpleGraph W}
    {F : Set (Finset W)} {X : Finset W} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j : ℕ}

abbrev ParentBook (u : Generation z ξ k M j) :=
  Book k (univ.image u.pos) u.fr.rank (fun q => (u.band q).lo) (fun q => (u.band q).hi)

structure MenuData (u : Generation z ξ k M j) {Δ r b₀ : ℕ}
    {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Cube.Raw z B)
    (sample : Finset (Fin u.m)) (w : Index k)
    (book : TableBook k r b₀ u.positions u.fr.rank u.lo u.hi)
    (V : ℕ → Finset ℕ) (p : ℕ → ℕ) : Prop where
  eligible : ∀ y ∈ raw.raw, V y ⊆ (raw.parents y).image u.pos
  sampled : ∀ y ∈ raw.raw, V y ⊆ sample.image u.pos
  number : ∀ y ∈ raw.raw, (V y).card = logK k ^ 740
  same : ∀ y ∈ raw.raw, ∀ x ∈ V y, ∀ v ∈ V y, (u.atlas w).group x = (u.atlas w).group v
  good : ∀ y ∈ raw.raw, p y ∈ book.good (V y)

variable {Δ r b₀ : ℕ} {u : Generation z ξ k M j}
    {B : Bucket u.rows Δ (Cube.width ξ k)} {raw : Cube.Raw z B}
    {sample : Finset (Fin u.m)} {w : Index k} {book : TableBook k r b₀ u.positions u.fr.rank u.lo u.hi}
    {V : ℕ → Finset ℕ} {p : ℕ → ℕ}

theorem SelectionData.menu (sel : SelectionData u raw r b₀) (w : Index k) :
    MenuData u raw sel.sample (sel.prior w) sel.book (sel.supply w) (sel.anchor w) :=
  ⟨sel.source w,sel.chosen w,sel.card w,sel.same w,sel.good w⟩

namespace MenuData

variable (data : MenuData u raw sample w book V p)
include data

theorem valid (y : ℕ) (hy : y ∈ raw.raw) : Sample k u.positions (V y) := by
  refine ⟨(data.sampled _ hy).trans (image_mono _ (subset_univ _)),?_,?_⟩
  · rw [data.number _ hy]
    exact Nat.div_le_self _ _
  · rw [data.number _ hy]
    exact Nat.le_mul_of_pos_left _ (by decide)

theorem anchor (y : ℕ) (hy : y ∈ raw.raw) : p y ∈ V y :=
  book.sub (data.valid y hy) (data.good y hy)

theorem supplied (y : ℕ) (hy : y ∈ raw.raw) :
    p y ∈ (raw.parents y).image u.pos ∧ p y ∈ sample.image u.pos :=
  ⟨data.eligible y hy (data.anchor y hy),data.sampled y hy (data.anchor y hy)⟩

theorem selected (y : ℕ) (hy : y ∈ raw.raw) (l : Fin 144) (i : Fin 120) :
    book.row (V y) (p y) l i ∈ V y :=
  book.mem (data.valid y hy) (data.good y hy) l i

theorem count {Y : Finset ℕ} (sub : Y ⊆ raw.raw) :
    (Y.image (newPanel (u.atlas w) book z.t.p.length V p).group).card ≤ sample.card * r := by
  exact (newPanel_charge _ _ _ _ _ (Y:=Y) (S:=sample.image u.pos)
    (fun y hy => (data.supplied y (sub hy)).2)).trans (Nat.mul_le_mul_right _ card_image_le)

theorem limit (degrees : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    {Y : Finset ℕ} (sub : Y ⊆ raw.raw) (g : ℕ) :
    (Y.filter fun y => (newPanel (u.atlas w) book z.t.p.length V p).group y = g).card ≤ k := by
  apply newPanel_limit
  intro q
  by_cases h : q ∈ sample.image u.pos
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine (card_le_card ?_).trans (raw.row_degree degrees i)
    intro y hy
    obtain ⟨mem,eq⟩ := mem_filter.mp hy
    have use := (data.supplied y (sub mem)).1
    rw [eq] at use
    obtain ⟨i',hi',e⟩ := mem_image.mp use
    exact mem_filter.mpr ⟨sub mem,u.pos.injective e ▸ hi'⟩
  · have zero : Y.filter (fun y => p y = q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨mem,eq⟩ := mem_filter.mp hy
      exact h (eq ▸ (data.supplied y (sub mem)).2)
    rw [zero,card_empty]
    exact Nat.zero_le _

end MenuData

namespace SelectionData

variable (sel : SelectionData u raw r b₀)
    (e : Cube.Returned z (u.wall sel.sample) k j raw.raw)

theorem groupCharge {Y : Finset ℕ} (sub : Y ⊆ raw.raw) :
    Atlas.size sel.atlas Y ≤ panels k * (sel.sample.card * r) := by
  unfold Atlas.size
  refine (sum_le_sum (fun w _ => (sel.menu w).count sub)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem nextCount : Atlas.size sel.atlas e.good ≤ panels k * (sel.sample.card * r) :=
  sel.groupCharge e.sub

theorem nextCap (degrees : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    (w : Index k) (g : ℕ) :
    (groupFrame (frame u e) (sel.atlas w).group g).roots.card ≤ k :=
  (sel.menu w).limit degrees e.sub g

end SelectionData
end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Physical realization of one panel

All chosen supplier positions come from the common sample. At a retained
gate its own position lies outside the wall. Hence each permitted supplier
can give the actual recorded arrival at the gate.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit

variable {W : Type*} [DecidableEq W] [Fintype W] {G : SimpleGraph W}
    {F : Set (Finset W)} {X : Finset W} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j Δ r b₀ : ℕ} {u : Generation z ξ k M j}
    {B : Bucket u.rows Δ (Cube.width ξ k)} {raw : Cube.Raw z B}
    {sample : Finset (Fin u.m)} {w : Index k}
    {book : TableBook k r b₀ u.positions u.fr.rank u.lo u.hi}
    {V : ℕ → Finset ℕ} {p : ℕ → ℕ}

namespace MenuData

variable (data : MenuData u raw sample w book V p)
    (e : Cube.Returned z (u.wall sample) k j raw.raw)

include data in
theorem history (y : ℕ) (hy : y ∈ e.good) (l : Fin 144) (h : Fin 120) :
    let q := book.row (V y) (p y) l h
    ∃ W', Registered z.t (u.band q) (u.territory q \ u.fr.tail q)
      y (Search.allowance M z.d.length) W' := by
  have hy' := e.sub hy
  have mem := data.selected y hy' l h
  obtain ⟨i,hi,eq⟩ := mem_image.mp (data.eligible _ hy' mem)
  obtain ⟨v,hv,eq'⟩ := mem_image.mp (data.sampled _ hy' mem)
  have si : i ∈ sample := u.pos.injective (eq'.trans eq.symm) ▸ hv
  have exit := (B.path _ (raw.gate y hy') i hi).hy
  rw [B.endpoint] at exit
  dsimp only
  rw [← eq]
  exact u.actual i y (e.room.range y hy) exit (fun h => e.outside y hy (u.cover si h))

def layer :
    Layer z.t z.d.support.toFinset M z.d.length (Search.allowance M z.d.length) (decide (j=0))
      u.fr (frame u e) (u.atlas w).group
      (newPanel (u.atlas w) book z.t.p.length V p).group where
  pool := sample.image u.pos
  band := u.band
  area := u.territory
  option y := book.row (V y) (p y)
  prior := panelPrior (u.atlas w)
  up := menuUp book
  sampled := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.roots i
  supplies y hy i b := data.sampled _ (e.sub hy) (data.selected _ (e.sub hy) i b)
  same := by
    intro y hy i b
    rw [newPanel_prior]
    exact data.same _ (e.sub hy) _ (data.selected _ (e.sub hy) i b) _ (data.anchor _ (e.sub hy))
  inside y hy := book.inj (data.valid _ (e.sub hy)) (data.good _ (e.sub hy))
  ordered := by
    intro y hy v hv same i i' lt a a'
    exact (newPanel_compare (u.atlas w) book z.t.p.length V p
      (data.valid _ (e.sub hy)) (data.valid _ (e.sub hv))
      (data.good _ (e.sub hy)) (data.good _ (e.sub hv)) same i i' lt a a').1
  oriented := by
    intro y hy v hv same i i' lt a a'
    exact (newPanel_compare (u.atlas w) book z.t.p.length V p
      (data.valid _ (e.sub hy)) (data.valid _ (e.sub hv))
      (data.good _ (e.sub hy)) (data.good _ (e.sub hv)) same i i' lt a a').2
  apart := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hy
    exact u.apart i n (fun e => ne (congrArg u.pos e))
  root := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.root i
  aligned := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.aligned i
  length := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.length i
  narrow := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.narrow i
  short := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.short i
  held := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.held i
  links := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.links i
  away := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact u.away i
  separate := by
    intro x hx y hy ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp hy
    exact u.separate i n (fun e => ne (congrArg u.pos e))
  inheritReserve := u.old sample
  inheritAnchors := subset_union_left
  enlarge := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact u.cover hi
  fixed := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_union_right _ (mem_image_of_mem (fun i => u.band (u.pos i)) hi)
  terminal _ _ := rfl
  history := data.history e

def ladder :
    Ladder z M (Search.allowance M z.d.length) (j+1) (frame u e)
      (newPanel (u.atlas w) book z.t.p.length V p).group :=
  (u.ladder w).extend (data.layer e)

theorem zoned : Zoned (newPanel (u.atlas w) book z.t.p.length V p) (data.ladder e) := by
  refine (u.zoned w).extend _ (data.layer e) ?_ ?_
  · intro y hy i h
    rw [newPanel_zero]
    have bound (q : ℕ) (hq : q ∈ u.positions) : u.hi q ≤ z.t.p.length := by
      obtain ⟨l,_,rfl⟩ := mem_image.mp hq
      exact u.length l
    exact book.drawContains (data.valid _ (e.sub hy)) bound (data.good _ (e.sub hy)) i h
  · exact newPanel_succ _ _ _ _ _

end MenuData

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Installing the selected lists in all panels

The choice of the previous panel belongs to the ticket. The new gates,
their ranks, the wall and the stationary positions do not depend on it.
-/

namespace LargeTransversals.Upper.Poly.SelectionData

open Finset Search Inherit

variable {W : Type*} [DecidableEq W] [Fintype W] {G : SimpleGraph W}
    {F : Set (Finset W)} {X : Finset W} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j Δ r b₀ : ℕ} {u : Generation z ξ k M j}
    {B : Bucket u.rows Δ (Cube.width ξ k)} {raw : Cube.Raw z B}
    (sel : SelectionData u raw r b₀)
    (e : Cube.Returned z (u.wall sel.sample) k j raw.raw) (w : Index k)

def nextLadder :
    Ladder z M (Search.allowance M z.d.length) (j+1) (frame u e) (sel.atlas w).group :=
  (sel.menu w).ladder e

theorem nextZoned : Zoned (sel.atlas w) (sel.nextLadder e w) :=
  (sel.menu w).zoned e

end LargeTransversals.Upper.Poly.SelectionData

end

end
