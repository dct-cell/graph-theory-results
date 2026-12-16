module

public import LPTLCT.Upper.Search.FormGrowth

@[expose] public section

section

/-! # The sector order inherited by a left search -/

namespace LargeTransversals.Upper.Search.Split

open Finset

theorem lt_of_sector_lt {d x y : ℕ} (h : sector d x < sector d y) : x < y :=
  lt_of_not_ge (fun h' => h.not_ge (sector_mono d h'))

theorem bit_eq_of_toNat {x d : ℕ} {b : Bool} (h : x / 2^d % 2 = b.toNat) :
    bit d x = b := by
  have h' := (bit_toNat d x).symm.trans h
  cases h₀ : bit d x <;> cases b <;> simp_all

variable {gates keep A : Finset ℕ} {parents pool P : ℕ → Finset ℕ}
  {L d : ℕ} {sign : Bool}

/-- Any further restriction of the selected gates and candidate parents
retains both the within-pair orientation and the order across pairs. -/
def SectorChoice.sectors (h : SectorChoice gates parents L d sign keep pool)
    (ha : A ⊆ keep) (hp : ∀ y ∈ A, P y ⊆ pool y) : Form.Sectors A P where
  idx := Split.sector d
  forward := !sign
  mono := (sector_mono d).monotoneOn _
  same := by
    intro x hx y hy heq p hmem
    have hs := heq.trans (h.sector y (ha hy) p (hp y hy hmem)).symm
    have hb := bit_eq_of_toNat (h.side x (ha hx))
    have hb' := bit_eq_of_toNat (h.opposite y (ha hy) p (hp y hy hmem))
    constructor
    · intro hsign
      exact before_of_bits hs (hb.trans (by cases sign <;> simp_all)) (hb'.trans hsign)
    · intro hsign
      exact before_of_bits hs.symm (hb'.trans hsign) (hb.trans (by cases sign <;> simp_all))
  across := by
    intro x hx y hy hlt p h₁ q h₂
    have hs := h.sector x (ha hx) p (hp x hx h₁)
    have ht := h.sector y (ha hy) q (hp y hy h₂)
    exact ⟨lt_of_sector_lt (hlt.trans_eq ht.symm),
      lt_of_sector_lt (hs.trans_lt hlt), lt_of_sector_lt ((hs.trans_lt hlt).trans_eq ht.symm)⟩

end LargeTransversals.Upper.Search.Split

end

section

/-! # From separated linear coordinates to a cyclic layout -/

namespace LargeTransversals.Upper.Search.Split

open Finset Form Pattern

/-- Physical positions occurring in a comparison matrix. -/
def coords (x : Matrix) : Finset ℕ :=
  univ.biUnion fun i => univ.image (x i)

@[simp] theorem mem_coords {v : ℕ} {x : Matrix} :
    v ∈ coords x ↔ ∃ i a, x i a = v := by
  simp [coords]

theorem entry (x : Matrix) (i : Fin 6) (a : Fin 3) : x i a ∈ coords x :=
  mem_coords.mpr ⟨i, a, rfl⟩

theorem coords_nonempty (x : Matrix) : (coords x).Nonempty :=
  ⟨_, entry x 0 0⟩

theorem coords_sub {x : Matrix} {S : Finset ℕ} (h : ∀ i a, x i a ∈ S) :
    coords x ⊆ S := by
  rintro v hv
  obtain ⟨i, a, rfl⟩ := mem_coords.mp hv
  exact h i a

/-- A cyclic cut places the gates first in a single pair and the
complete gate-parent pairs first when there are several pairs. -/
structure Turned (initial : Bool) (N : ℕ) (y p t : Matrix) where
  l : Pattern.Layout
  q : ℕ
  cut : q ≤ N
  kind : l = .initial ↔ initial = true
  arranged : l.Arranged (rotate N q y) (rotate N q p) (rotate N q t)
  base : rotate N q y = y
  parent : ∀ i a j b, rotate N q p i a < rotate N q p j b ↔ p i a < p j b
  contact : ∀ i a j b, rotate N q t i a < rotate N q t j b ↔ t i a < t j b

namespace Turned

variable {initial : Bool} {N : ℕ} {y p t : Matrix}

private theorem rotated_ne {u v : Matrix}
    (h : ∀ i a j b, v i a < v j b ↔ u i a < u j b) {i j : Fin 6} {a b : Fin 3}
    (hne : u i a ≠ u j b) : v i a ≠ v j b := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ((h _ _ _ _).mpr hlt).ne
  · exact ((h _ _ _ _).mpr hgt).ne'

theorem shape (u : Turned initial N y p t) {sp : Shape} (h : sp.Fits p) :
    sp.Fits (rotate N u.q p) := by
  intro i j hij a b
  obtain ⟨hs, he⟩ := h i j hij a b
  exact ⟨rotated_ne u.parent hs, (u.parent i a j b).trans he⟩

theorem contacts (u : Turned initial N y p t) {inc : Bool} (h : Contacts inc t) :
    Contacts inc (rotate N u.q t) := by
  intro i j hij a
  obtain ⟨hs, he⟩ := h i j hij a
  exact ⟨rotated_ne u.contact hs, (u.contact i a j a).trans he⟩

theorem fits (u : Turned initial N y p t) {sp sd : Shape} {inc : Bool} {det : Matrix}
    (hp : sp.Fits p) (hd : sd.Fits det) (ht : Contacts inc t) :
    ArrayFits u.l sp sd inc (rotate N u.q y) (rotate N u.q p) det (rotate N u.q t) :=
  ⟨u.arranged, u.shape hp, hd, u.contacts ht⟩

end Turned
end LargeTransversals.Upper.Search.Split

end

section

/-!
# Opening the circle at a first coordinate

Rotation of a whole separated set adds the same constant to all its
positions. In particular, the orientation of each receiver gap in the
order table agrees with its orientation on the original track.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset Form

variable {N q : ℕ} {X Y A : Finset ℕ}

theorem Apart.of_image {f : ℕ → ℕ} (h : Apart X (Y.image f))
    (hm : Monotone f) (hf : ∀ x ∈ X, f x = x) : Apart X Y := by
  rcases h with h | h
  · left
    intro x hx y hy
    exact lt_of_not_ge (fun hyx =>
      (h x hx (f y) (mem_image_of_mem f hy)).not_ge ((hm hyx).trans_eq (hf x hx)))
  · right
    intro y hy x hx
    exact lt_of_not_ge (fun hxy =>
      (h (f y) (mem_image_of_mem f hy) x hx).not_ge ((hf x hx).symm.trans_le (hm hxy)))

/-- If the gates and parents interleave then their union is wholly on
one side of the receivers. -/
theorem Apart.union_interleaved (hx : Apart X Y) (ha : Apart A Y)
    (hy : Y.Nonempty)
    (xp : ∃ x ∈ X, ∃ p ∈ A, x < p) (px : ∃ p ∈ A, ∃ x ∈ X, p < x) :
    Apart (X ∪ A) Y := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x, hx₁, p, hp₁, hxp⟩ := xp
  obtain ⟨p', hp₂, x', hx₂, hpx⟩ := px
  rcases hx with h | h <;> rcases ha with g | g
  · left
    intro u hu v hv
    rcases mem_union.mp hu with hu | hu
    · exact h u hu v hv
    · exact g u hu v hv
  · exact False.elim (hpx.not_ge ((h _ hx₂ y hy).trans (g y hy _ hp₂)).le)
  · exact False.elim (hxp.not_ge ((g _ hp₁ y hy).trans (h y hy _ hx₁)).le)
  · right
    intro v hv u hu
    rcases mem_union.mp hu with hu | hu
    · exact h v hv u hu
    · exact g v hv u hu

def TurnBefore (N q : ℕ) (X Y : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, turn N q x < turn N q y

def Stable (N q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, turn N q u < turn N q v ↔ u < v

private theorem shift {S : Finset ℕ} (hq : q ∈ X) (hm : ∀ x ∈ X, q ≤ x)
    (hN : ∀ x ∈ X, x < N) (h : Apart X S) :
    TurnBefore N q X S ∧ ∃ c : ℕ, (c = 0 ∨ c = N) ∧ ∀ s ∈ S, turn N q s = c + s := by
  rcases h with h | h
  · have hs (s) (hs : s ∈ S) : turn N q s = 0 + s := by
      simp [turn, not_lt_of_ge (h _ hq _ hs).le]
    refine ⟨?_, 0, Or.inl rfl, hs⟩
    intro x hx s hmem
    rw [hs s hmem, Nat.zero_add]
    unfold turn
    rw [ite_eq_right (not_lt_of_ge (hm x hx))]
    exact h x hx s hmem
  · have hs (s) (hs : s ∈ S) : turn N q s = N + s := ite_eq_left (h s hs q hq)
    refine ⟨?_, N, Or.inr rfl, hs⟩
    intro x hx s hmem
    rw [hs s hmem]
    unfold turn
    rw [ite_eq_right (not_lt_of_ge (hm x hx))]
    exact (hN x hx).trans_le (Nat.le_add_right _ _)

private theorem stable_of_shift {c : ℕ} {S : Finset ℕ}
    (h : ∀ s ∈ S, turn N q s = c + s) : Stable N q S := by
  intro x hx y hy
  rw [h x hx, h y hy, Nat.add_lt_add_iff_left]

private theorem turn_apart_of_shift {a b : ℕ} (ha : a = 0 ∨ a = N)
    (hb : b = 0 ∨ b = N) (hx : ∀ x ∈ X, turn N q x = a + x)
    (hy : ∀ y ∈ Y, turn N q y = b + y)
    (hX : ∀ x ∈ X, x < N) (hY : ∀ y ∈ Y, y < N) (h : Apart X Y) :
    TurnBefore N q X Y ∨ TurnBefore N q Y X := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · left
    intro x h₁ y h₂
    rw [hx x h₁, hy y h₂]
    have := hX x h₁
    omega
  · subst b
    rcases h with h | h
    · left
      intro x h₁ y h₂
      rw [hx x h₁, hy y h₂, Nat.add_lt_add_iff_left]
      exact h x h₁ y h₂
    · right
      intro y h₂ x h₁
      rw [hx x h₁, hy y h₂, Nat.add_lt_add_iff_left]
      exact h y h₂ x h₁
  · right
    intro y h₂ x h₁
    rw [hx x h₁, hy y h₂]
    have := hY y h₂
    omega

theorem rotateTwo (hne : X.Nonempty) (hx : ∀ x ∈ X, x < N) (h : Apart X Y) :
    ∃ q ≤ N, (∀ x ∈ X, q ≤ x) ∧ TurnBefore N q X Y ∧ Stable N q Y := by
  let q := X.min' hne
  have hq : q ∈ X := min'_mem _ _
  have hm : ∀ x ∈ X, q ≤ x := fun _ h => min'_le _ _ h
  obtain ⟨h₁, _, _, hs⟩ := shift hq hm hx h
  exact ⟨q, (hx _ hq).le, hm, h₁, stable_of_shift hs⟩

theorem rotateThree (hne : X.Nonempty) (hx : ∀ x ∈ X, x < N)
    (ha : ∀ a ∈ A, a < N) (hy : ∀ y ∈ Y, y < N)
    (hxa : Apart X A) (hxy : Apart X Y) (hay : Apart A Y) :
    ∃ q ≤ N, (∀ x ∈ X, q ≤ x) ∧
      ((TurnBefore N q X A ∧ TurnBefore N q A Y) ∨
       (TurnBefore N q X Y ∧ TurnBefore N q Y A)) ∧
      Stable N q A ∧ Stable N q Y := by
  let q := X.min' hne
  have hq : q ∈ X := min'_mem _ _
  have hm : ∀ x ∈ X, q ≤ x := fun _ h => min'_le _ _ h
  obtain ⟨h₁, _, hu, hs⟩ := shift hq hm hx hxa
  obtain ⟨h₂, _, hv, ht⟩ := shift hq hm hx hxy
  refine ⟨q, (hx _ hq).le, hm, ?_, stable_of_shift hs, stable_of_shift ht⟩
  rcases turn_apart_of_shift hu hv hs ht ha hy hay with h | h
  · exact Or.inl ⟨h₁,h⟩
  · exact Or.inr ⟨h₂,h⟩

end LargeTransversals.Upper.Search.Split

end

section

/-!
# Rotation for all three types of separated subproblem

The six selected rows lie in one sector pair or in six strictly ordered
pairs. In the first case we open at the first gate and compare the
remaining two intervals. In the second we open at the first coordinate
of the union of gates and parents. The initial search has a single
interval of sending bases.
-/

namespace LargeTransversals.Upper.Search.Split

open Finset Form Pattern

variable {y p t : Matrix} {N q : ℕ} {z : Scene} {X : Finset ℕ} {M : Edges} {d μ : ℕ}

private theorem rotate_of_fixed (h : ∀ x ∈ coords y, q ≤ x) : rotate N q y = y := by
  funext i a
  exact ite_eq_right (not_lt_of_ge (h _ (entry y i a)))

private theorem Stable.cmp (h : Stable N q (coords t)) :
    ∀ i a j b, rotate N q t i a < rotate N q t j b ↔ t i a < t j b :=
  fun i a j b => h _ (entry t i a) _ (entry t j b)

private theorem Stable.cols (h : Stable N q (coords t)) (ht : ColsOrdered t) :
    ColsOrdered (rotate N q t) :=
  fun a b hab i j => (h.cmp i a j b).mpr (ht a b hab i j)

private theorem TurnBefore.matrices (h : TurnBefore N q (coords y) (coords t)) :
    Pattern.Before (rotate N q y) (rotate N q t) :=
  fun i a j b => h _ (entry y i a) _ (entry t j b)

private theorem hit_range (h : Distinct z X M d μ) (hhit : ∀ i a, (y i a,t i a) ∈ M) :
    (coords y ⊆ X) ∧ (∀ v ∈ coords t, v < 2^d) := by
  refine ⟨coords_sub fun i a => h.send _ (hhit i a), ?_⟩
  intro v hv
  obtain ⟨i, a, rfl⟩ := mem_coords.mp hv
  exact h.reach _ (hhit i a)

/-- The initial two-interval order. -/
theorem turnInitial (h : Distinct z X M d μ)
    (hy : RowsOrdered y) (ht : ColsOrdered t)
    (hhit : ∀ i a, (y i a,t i a) ∈ M)
    (hsep : Apart (coords y) ((coords t).image z.block)) :
    Nonempty (Turned true (2^d) y y t) := by
  have hx := (hit_range h hhit).1
  obtain ⟨q, hq, hm, hbefore, hc⟩ := rotateTwo (coords_nonempty y)
    (fun x hx' => h.range x (hx hx'))
    (hsep.of_image h.ordered fun x hx' => h.fixed x (hx hx'))
  have he := rotate_of_fixed (N := 2^d) hm
  refine ⟨⟨.initial, q, hq, by simp, ⟨?_, hc.cols ht, hbefore.matrices⟩,
    he, ?_, hc.cmp⟩⟩
  · rw [he]
    exact hy
  · rw [he]
    exact fun _ _ _ _ => Iff.rfl

private theorem oneSector (hy : RowsOrdered y) (ht : ColsOrdered t)
    (hY : ∀ v ∈ coords y, v < N)
    (hP : ∀ v ∈ coords p, v < N)
    (hT : ∀ v ∈ coords t, v < N)
    (ha : Apart (coords y) (coords t))
    (hb : Apart (coords p) (coords t))
    (hp : Apart (coords y) (coords p)) :
    Nonempty (Turned false N y p t) := by
  obtain ⟨q,hq,hm,ord,hp',ht'⟩ := rotateThree (coords_nonempty y) hY hP hT hp ha hb
  have he := rotate_of_fixed (N := N) hm
  have hy' : RowsOrdered (rotate N q y) := he.symm ▸ hy
  rcases ord with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨⟨.ypb,q,hq,by simp,⟨hy',ht'.cols ht,h₁.matrices,h₂.matrices⟩,
      he,hp'.cmp,ht'.cmp⟩⟩
  · exact ⟨⟨.ybp,q,hq,by simp,⟨hy',ht'.cols ht,h₁.matrices,h₂.matrices⟩,
      he,hp'.cmp,ht'.cmp⟩⟩

private theorem manySectors (hy : RowsOrdered y) (ht : ColsOrdered t)
    (hY : ∀ v ∈ coords y, v < N) (hP : ∀ v ∈ coords p, v < N)
    (ha : Apart (coords y) (coords t))
    (hb : Apart (coords p) (coords t))
    (h₁ : ∀ i j, i < j → ∀ a b, y i a < p j b)
    (h₂ : ∀ i j, i < j → ∀ a b, p i a < y j b)
    (same : (∀ i a, y i a < p i a) ∨ (∀ i a, p i a < y i a)) :
    Nonempty (Turned false N y p t) := by
  have hs := ha.union_interleaved hb (coords_nonempty t)
    ⟨_,entry y 0 0,_,entry p 1 0,h₁ 0 1 (by decide) 0 0⟩
    ⟨_,entry p 0 0,_,entry y 1 0,h₂ 0 1 (by decide) 0 0⟩
  have hn : (coords y ∪ coords p).Nonempty := (coords_nonempty y).mono subset_union_left
  have hu : ∀ v ∈ coords y ∪ coords p, v < N := by
    intro v hv
    exact (mem_union.mp hv).elim (hY v) (hP v)
  obtain ⟨q,hq,hm,hb',ht'⟩ := rotateTwo hn hu hs
  have he : rotate N q y = y := rotate_of_fixed fun x hx => hm x (mem_union_left _ hx)
  have hf : rotate N q p = p := rotate_of_fixed fun x hx => hm x (mem_union_right _ hx)
  have hp' : ∀ i a j b, rotate N q p i a < rotate N q p j b ↔ p i a < p j b := by
    rw [hf]
    exact fun _ _ _ _ => Iff.rfl
  have hy' : RowsOrdered (rotate N q y) := he.symm ▸ hy
  rcases same with h | h
  · refine ⟨⟨.gatesFirst,q,hq,by simp,⟨hy',ht'.cols ht,?_,?_⟩,he,hp',ht'.cmp⟩⟩
    · rw [he,hf]
      exact ⟨h,h₂⟩
    · exact fun i a j b => hb' _ (mem_union_right _ (entry p i a)) _ (entry t j b)
  · refine ⟨⟨.parentsFirst,q,hq,by simp,⟨hy',ht'.cols ht,?_,?_⟩,he,hp',ht'.cmp⟩⟩
    · rw [he,hf]
      exact ⟨h,h₁⟩
    · exact fun i a j b => hb' _ (mem_union_left _ (entry y i a)) _ (entry t j b)

/-- The two alternatives after thinning by the sending sectors. -/
theorem turnLeft (h : Distinct z X M d μ)
    (hP : ∀ v ∈ X.biUnion z.parents, v < 2^d ∧ z.block v = v)
    (s : Sectors X z.parents)
    (hy : RowsOrdered y) (ht : ColsOrdered t)
    (hhit : ∀ i a, (y i a,t i a) ∈ M)
    (hp : ∀ i a, p i a ∈ z.parents (y i a))
    (hsep : Apart (coords y) ((coords t).image z.block))
    (hsep' : Apart (coords p) ((coords t).image z.block))
    (hidx : (∀ i a j b, s.idx (y i a) = s.idx (y j b)) ∨
      (∀ i j, i < j → ∀ a b, s.idx (y i a) < s.idx (y j b))) :
    Nonempty (Turned false (2^d) y p t) := by
  obtain ⟨hsub, hT⟩ := hit_range h hhit
  have hx (i) (a) : y i a ∈ X := hsub (entry y i a)
  have hp' : coords p ⊆ X.biUnion z.parents :=
    coords_sub fun i a => mem_biUnion.mpr ⟨_, hx i a, hp i a⟩
  have hY : ∀ v ∈ coords y, v < 2^d := fun v hv => h.range v (hsub hv)
  have hP' : ∀ v ∈ coords p, v < 2^d := fun v hv => (hP v (hp' hv)).1
  have ha := hsep.of_image h.ordered fun v hv => h.fixed v (hsub hv)
  have hb := hsep'.of_image h.ordered fun v hv => (hP v (hp' hv)).2
  rcases hidx with hidx | hidx
  · apply oneSector hy ht hY hP' hT ha hb
    have hu := fun i a j b =>
      s.same _ (hx i a) _ (hx j b) (hidx i a j b) _ (hp j b)
    cases hf : s.forward
    · right
      intro u hu' v hv'
      obtain ⟨i,a,rfl⟩ := mem_coords.mp hv'
      obtain ⟨j,b,rfl⟩ := mem_coords.mp hu'
      exact (hu i a j b).2 hf
    · left
      intro u hu' v hv'
      obtain ⟨i,a,rfl⟩ := mem_coords.mp hu'
      obtain ⟨j,b,rfl⟩ := mem_coords.mp hv'
      exact (hu i a j b).1 hf
  · have hu := fun i j hij a b =>
      s.across _ (hx i a) _ (hx j b) (hidx i j hij a b) _ (hp i a) _ (hp j b)
    refine manySectors hy ht hY hP' ha hb
      (fun i j hij a b => (hu i j hij a b).1)
      (fun i j hij a b => (hu i j hij a b).2.1) ?_
    have hv := fun i a => s.same _ (hx i a) _ (hx i a) rfl _ (hp i a)
    cases hf : s.forward
    · exact Or.inr fun i a => (hv i a).2 hf
    · exact Or.inl fun i a => (hv i a).1 hf

end LargeTransversals.Upper.Search.Split

end

section

/-!
# Sector order in the orientation of a connection test

The parent reservoir is indexed by original positions. A working
gate is queried after transporting it back to that order, and the
selected parent is then transported to the working order.
-/

namespace LargeTransversals.Upper.Search.Form.Sectors

open Finset Inherit Pattern

variable {T : Finset ℕ} {parents : ℕ → Finset ℕ}

/-- Only equality of sector indices is used in the connection test. -/
def address (s : Sectors T parents) (rev : Bool) (n x : ℕ) := s.idx (Pattern.flip rev n x)

def gatesFirst (s : Sectors T parents) (rev : Bool) : Bool :=
  if rev then !s.forward else s.forward

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ cap : ℕ}
  {base : Track G P σ} {A : Frame base} {S : Supply base A D cap}

theorem same_flip (s : Sectors T S.parents) (rev : Bool)
    (inside : ∀ y ∈ T, y ≤ base.p.length) :
    ∀ y ∈ T.image (Pattern.flip rev base.p.length), ∀ z ∈ T.image (Pattern.flip rev base.p.length),
      s.address rev base.p.length y = s.address rev base.p.length z →
      ∀ p ∈ S.parents (Pattern.flip rev base.p.length y),
        if s.gatesFirst rev then z < Pattern.flip rev base.p.length p
        else Pattern.flip rev base.p.length p < z := by
  intro y hy z hz eq p hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  have h₁ := inside u hu
  have h₂ := inside v hv
  rw [flip_flip rev h₁] at hp
  simp only [address,flip_flip rev h₁,flip_flip rev h₂] at eq
  have h₃ := A.valid _ (S.sampled (S.options u hp))
  obtain ⟨hf,hb⟩ := s.same v hv u hu eq.symm p hp
  cases rev <;> cases h : s.forward <;>
    simp only [gatesFirst,Pattern.flip,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      Bool.true_eq_false,ite_true,ite_false,true_implies,false_implies] at hf hb ⊢ <;> omega

theorem apart_flip (s : Sectors T S.parents) (rev : Bool)
    (inside : ∀ y ∈ T, y ≤ base.p.length) :
    ∀ y ∈ T.image (Pattern.flip rev base.p.length), ∀ z ∈ T.image (Pattern.flip rev base.p.length),
      y < z → s.address rev base.p.length y ≠ s.address rev base.p.length z →
      ∀ p ∈ S.parents (Pattern.flip rev base.p.length y), ∀ q ∈ S.parents (Pattern.flip rev base.p.length z),
        if s.gatesFirst rev then y < Pattern.flip rev base.p.length p ∧
          Pattern.flip rev base.p.length p < z ∧ z < Pattern.flip rev base.p.length q
        else Pattern.flip rev base.p.length p < y ∧ y < Pattern.flip rev base.p.length q ∧
          Pattern.flip rev base.p.length q < z := by
  intro y hy z hz hlt ne p hp q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  have h₁ := inside u hu
  have h₂ := inside v hv
  rw [flip_flip rev h₁] at hp
  rw [flip_flip rev h₂] at hq
  simp only [address,flip_flip rev h₁,flip_flip rev h₂] at ne
  have h₃ := A.valid _ (S.sampled (S.options u hp))
  have h₄ := A.valid _ (S.sampled (S.options v hq))
  obtain ⟨huf,hub⟩ := s.same u hu u hu rfl p hp
  obtain ⟨hvf,hvb⟩ := s.same v hv v hv rfl q hq
  cases rev
  · change u < v at hlt
    have ho := lt_of_le_of_ne (s.mono hu hv hlt.le) ne
    obtain ⟨a,b,_⟩ := s.across u hu v hv ho p hp q hq
    cases h : s.forward
    · simpa only [gatesFirst,Pattern.flip,h,Bool.false_eq_true,ite_false] using
        And.intro (hub h) (And.intro a (hvb h))
    · simpa only [gatesFirst,Pattern.flip,h,Bool.false_eq_true,ite_false,ite_true] using
        And.intro (huf h) (And.intro b (hvf h))
  · change base.p.length - u < base.p.length - v at hlt
    have hgt : v < u := by omega
    have ho := lt_of_le_of_ne (s.mono hv hu hgt.le) ne.symm
    obtain ⟨a,b,_⟩ := s.across v hv u hu ho q hq p hp
    cases h : s.forward <;>
      simp only [gatesFirst,Pattern.flip,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        Bool.true_eq_false,ite_true,ite_false,true_implies,false_implies]
        at huf hub hvf hvb ⊢ <;> omega

end LargeTransversals.Upper.Search.Form.Sectors

end
