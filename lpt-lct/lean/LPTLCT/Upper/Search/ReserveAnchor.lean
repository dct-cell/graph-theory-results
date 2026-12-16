module

public import LPTLCT.Upper.Search.GridTerrain
public import LPTLCT.Upper.Search.CountWork
public import Mathlib.Data.Nat.Basic

@[expose] public section

section

/-!
# One-step reservation estimates

Here g is the basic width, w bounds the length of any extended start,
Z is the retirement threshold, f counts sampled suppliers and s is their
total weight. The two consecutive generations have b,b' occupied blocks,
u,u' reserved vertices and a,a' anchors. The final quantity counts
stationary sites in the next frame.
-/

namespace LargeTransversals.Upper.Search.Reserve

structure Bill (g w Z f s b b' u u' a a' fixed' : ℕ) : Prop where
  blocks : b' ≤ b + f * (Z + 1 + (2 * (w/g) + 3))
  walls : u' ≤ u + s + f * (Z + 1 + (2 * (w/g) + 3)) * g
  marks : a' ≤ a + f
  pins : fixed' ≤ 3 * a'

end LargeTransversals.Upper.Search.Reserve

end

section

noncomputable section

/-!
# The coarse reservation of an area

A recorded range is a set of actual vertices. When carrying the range to
the next generation we keep every rail block it meets. This operation
leaves the exterior unchanged and works in either reading direction.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- Names of all basic blocks touched by an area on the rail. -/
def blocks (t : Track G P σ) (g : ℕ) (U : Finset V) : Finset ℕ :=
  ((U ∩ P).image t.idx).image (Grid.basic t.p.length g)

/-- The rail part is a union of entire basic blocks. -/
def Sealed (t : Track G P σ) (g : ℕ) (U : Finset V) : Prop :=
  ∀ x y, x ≤ t.p.length → y ≤ t.p.length →
    Grid.basic t.p.length g x = Grid.basic t.p.length g y →
    t.p.getVert x ∈ U → t.p.getVert y ∈ U

/-- Add only the missing rail vertices in the touched blocks. -/
def envelope (t : Track G P σ) (g : ℕ) (U : Finset V) : Finset V :=
  U ∪ ((Iic t.p.length).filter fun x => Grid.basic t.p.length g x ∈ blocks t g U).image
    t.p.getVert

variable {t : Track G P σ} {g x y b : ℕ} {U W D : Finset V} {v : V}

theorem mem_blocks : b ∈ blocks t g U ↔
    ∃ x, x ≤ t.p.length ∧ t.p.getVert x ∈ U ∧ Grid.basic t.p.length g x = b := by
  constructor
  · intro hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨hU,hP⟩ := mem_inter.mp hv
    exact ⟨_,t.idx_le hP,(t.getVert_idx hP).symm ▸ hU,rfl⟩
  · rintro ⟨x,hx,hv,rfl⟩
    exact mem_image_of_mem _ (mem_image.mpr
      ⟨_,mem_inter.mpr ⟨hv,t.mem x⟩,t.idx_getVert hx⟩)

theorem blocks_union (t : Track G P σ) (g : ℕ) (U W : Finset V) :
    blocks t g (U ∪ W) = blocks t g U ∪ blocks t g W := by
  ext b
  simp only [mem_union,mem_blocks]
  grind

theorem blocks_biUnion {ι : Type*} (t : Track G P σ) (g : ℕ)
    (S : Finset ι) (A : ι → Finset V) :
    blocks t g (S.biUnion A) = S.biUnion (fun i => blocks t g (A i)) := by
  ext b
  simp only [mem_biUnion,mem_blocks]
  grind

theorem reverse_length (t : Track G P σ) : t.reverse.p.length = t.p.length :=
  Walk.length_reverse t.p

theorem reverse_get (t : Track G P σ) (x : ℕ) :
    t.reverse.p.getVert x = t.p.getVert (t.p.length - x) := Walk.getVert_reverse t.p x

theorem blocks_reverse (t : Track G P σ) (g : ℕ) (U : Finset V) :
    blocks t.reverse g U = (blocks t g U).image (fun b => 2*(t.p.length/g) - b) := by
  ext b
  simp only [blocks, mem_image, mem_inter]
  constructor
  · rintro ⟨i,⟨v,⟨hv,hp⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨v,⟨hv,hp⟩,rfl⟩,rfl⟩,?_⟩
    rw [t.reverse_idx hp, reverse_length,
      Grid.basic_reverse _ (t.idx_le hp)]
  · rintro ⟨_,⟨_,⟨v,⟨hv,hp⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨v,⟨hv,hp⟩,rfl⟩,?_⟩
    rw [t.reverse_idx hp, reverse_length,
      Grid.basic_reverse _ (t.idx_le hp)]

theorem blocks_reverse_card (t : Track G P σ) (g : ℕ) (U : Finset V) :
    (blocks t.reverse g U).card = (blocks t g U).card := by
  rw [blocks_reverse]
  apply card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨i,hi,_,rfl⟩ := mem_blocks.mp hx
  obtain ⟨j,hj,_,rfl⟩ := mem_blocks.mp hy
  have hx' := Grid.basic_bound g hi
  have hy' := Grid.basic_bound g hj
  simp only at eq
  omega

theorem subset_envelope (t : Track G P σ) (g : ℕ) (U : Finset V) :
    U ⊆ envelope t g U := subset_union_left

theorem mem_envelope_rail (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ envelope t g U ↔ Grid.basic t.p.length g x ∈ blocks t g U := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact mem_blocks.mpr ⟨x,hx,h,rfl⟩
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    have hxy := t.hp.getVert_injOn (mem_Iic.mp hy) hx eq
    exact hxy ▸ hb
  · intro h
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_Iic.mpr hx,h⟩))

theorem envelope_sealed (t : Track G P σ) (g : ℕ) (U : Finset V) :
    Sealed t g (envelope t g U) := by
  intro x y hx hy eq
  rw [mem_envelope_rail hx,mem_envelope_rail hy,eq]
  exact id

theorem Sealed.union (u : Sealed t g U) (w : Sealed t g W) : Sealed t g (U ∪ W) := by
  intro x y hx hy eq h
  exact (mem_union.mp h).elim (fun a => mem_union_left _ (u x y hx hy eq a))
    (fun b => mem_union_right _ (w x y hx hy eq b))

theorem Sealed.reverse (u : Sealed t g U) : Sealed t.reverse g U := by
  intro x y hx hy eq
  rw [reverse_length] at hx hy eq
  rw [reverse_get, reverse_get]
  exact u _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) ((Grid.basic_reverse_eq g hx hy).mpr eq)

@[simp] theorem blocks_envelope (t : Track G P σ) (g : ℕ) (U : Finset V) :
    blocks t g (envelope t g U) = blocks t g U := by
  ext b
  constructor
  · intro h
    obtain ⟨x,hx,hv,rfl⟩ := mem_blocks.mp h
    exact (mem_envelope_rail hx).mp hv
  · intro h
    obtain ⟨x,hx,hv,rfl⟩ := mem_blocks.mp h
    exact mem_blocks.mpr ⟨x,hx,subset_envelope _ _ _ hv,rfl⟩

theorem mem_envelope_off (h : v ∉ P) : v ∈ envelope t g U ↔ v ∈ U := by
  refine ⟨fun hv => ?_, fun hv => subset_envelope t g U hv⟩
  rcases mem_union.mp hv with hv | hv
  · exact hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hv
  exact (h (t.mem _)).elim

theorem envelope_disjoint (h : Disjoint P D) (hU : Disjoint U D) :
    Disjoint (envelope t g U) D := by
  apply Finset.disjoint_left.mpr
  intro v hv hd
  have out : v ∉ P := fun hp => Finset.disjoint_left.mp h hp hd
  exact Finset.disjoint_left.mp hU ((mem_envelope_off out).mp hv) hd

theorem rail_card (t : Track G P σ) (hg : 0 < g) (U : Finset V) :
    (U ∩ P).card ≤ (blocks t g U).card * g := by
  let part (b) := (Iic t.p.length).filter fun x => Grid.basic t.p.length g x = b
  have sub : U ∩ P ⊆ ((blocks t g U).biUnion part).image t.p.getVert := by
    intro u hu
    obtain ⟨h,hp⟩ := mem_inter.mp hu
    have hx := t.idx_le hp
    have hb := (mem_blocks (t := t) (g := g) (U := U)).mpr
      ⟨_,hx,(t.getVert_idx hp).symm ▸ h,rfl⟩
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,hb,
      mem_filter.mpr ⟨mem_Iic.mpr hx,rfl⟩⟩,t.getVert_idx hp⟩
  refine (card_le_card sub).trans (card_image_le.trans (card_biUnion_le.trans ?_))
  calc
    _ ≤ ∑ _ ∈ blocks t g U, g := sum_le_sum fun b _ => Grid.basic_load _ hg b
    _ = _ := by simp

/-- Only new blocks are paid for when enlarging an old reservation. -/
theorem envelope_card (t : Track G P σ) (hg : 0 < g) (U : Finset V) :
    (envelope t g U).card ≤ U.card + (blocks t g U).card * g := by
  have sub : envelope t g U ⊆ U ∪ (envelope t g U ∩ P) := by
    intro v hv
    by_cases hp : v ∈ P
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,hp⟩)
    · exact mem_union_left _ ((mem_envelope_off hp).mp hv)
  have cap := rail_card t hg (envelope t g U)
  rw [blocks_envelope] at cap
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left cap _))

theorem Sealed.closed {A : Grid.Data t} (h : Sealed t A.g A.R) : A.Closed :=
  fun x y hx hy same hv => Or.inr (h x y hx hy same hv)

theorem blocks_empty (t : Track G P σ) (g : ℕ) : blocks t g ∅ = ∅ := by
  simp [blocks]

theorem sealed_empty (t : Track G P σ) (g : ℕ) : Sealed t g ∅ :=
  fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim

end LargeTransversals.Upper.Search.Reserve

end

end

section

noncomputable section

/-!
# One search in the coordinates of its original frame

The local labels are positions in an oriented track. The retained rows
are indexed without repetition by Fin m. All data conserved beyond the
current search use the original coordinates. Only the very first frame
has nonempty tails, the portions of the original links off the track
and the missed cycle.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset SimpleGraph Grow Forbid Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- The three marked positions of each previously sampled label in the
orientation selected for a new search. -/
def fixed {base : Track G P σ} (S : Frame base) (rev : Bool) : Finset ℕ :=
  (S.anchors.biUnion Band.cuts).image (Pattern.flip rev base.p.length)

/-- The hypotheses here are local to the current search. In particular
no assumption about histories or ordering in future rounds is needed. -/
structure Scene (base : Track G P σ) (S : Frame base) (m g d cap w : ℕ) where
  t : Track G P σ
  rev : Bool
  track : t = if rev then base.reverse else base
  C : Config t
  A : State C
  B : Count.Barriers
  W : ℕ → Window
  core : Count.Core C B W g
  safe : A.Safe B.walls
  label : Fin m ↪ ℕ
  labels : ∀ i, label i ∈ C.labels
  roots : ∀ i, Pattern.flip rev base.p.length (label i) ∈ S.roots
  spaced : ∀ i j, i ≠ j → d ≤ 2 * Nat.dist (label i) (label j)
  width : ∀ i, (W (label i)).hi - label i ≤ w
  narrow : ∀ i, 50 * ((W (label i)).hi - label i) ≤ d
  short : ∀ i, (W (label i)).hi - label i ≤ cap
  timed : ∀ i, C.T + ((W (label i)).hi - (W (label i)).lo) + 2 ≤ cap
  refineGrid : ∀ x y, x ≤ t.p.length → y ≤ t.p.length → C.block x = C.block y →
    Grid.basic t.p.length g x = Grid.basic t.p.length g y
  miss : Disjoint P C.D
  old : ∀ v ∈ S.reserve, v ∉ C.D → v ∈ C.stop
  free : ∀ i, Disjoint (t.span (label i) (W (label i)).hi) S.reserve
  locked : ∀ i, S.tail (Pattern.flip rev base.p.length (label i)) ⊆ C.stop
  exterior : ∀ i, Disjoint (S.tail (Pattern.flip rev base.p.length (label i)))
    (S.reserve ∪ C.D ∪ P)
  separate : ∀ i j, i ≠ j →
    Disjoint (S.tail (Pattern.flip rev base.p.length (label i)))
      (S.tail (Pattern.flip rev base.p.length (label j)))

variable {base : Track G P σ} {S : Frame base} {m g d cap w : ℕ}

namespace Scene

variable (s : Scene base S m g d cap w)

/-- The same reversal converts coordinates in either direction. -/
def flip := Pattern.flip s.rev base.p.length

/-- Original position of a supplying base. -/
def pos (i : Fin m) := s.flip (s.label i)

/-- The old band with its three endpoints in the original order. -/
def band (p : ℕ) := Count.band base s.rev s.W (s.flip p)

/-- Territory assigned at a physical position, including the original
link if the frame is at level zero. -/
def territory (p : ℕ) : Finset V :=
  Count.area s.A s.W (s.flip p) ∪ S.tail p

def area (i : Fin m) : Finset V :=
  Count.area s.A s.W (s.label i) ∪ S.tail (s.pos i)

def weight (i : Fin m) := (s.area i).card

/-- All retained vertices, with no repeated charge for the older blocks. -/
def wall (F : Finset (Fin m)) :=
  S.reserve ∪ envelope base g (F.biUnion s.area)

def anchors (F : Finset (Fin m)) :=
  S.anchors ∪ F.image (fun i => s.band (s.pos i))

/-- An option can use any arrival before the horizon. -/
def reaches (i : Fin m) (y : ℕ) : Prop :=
  ∃ r, r < s.C.T ∧ s.A.Contact (s.label i) r (s.flip y)

/-- The next frame can be formed at any valid set of selected coordinates
avoiding the old and newly reserved regions. Its rank is the original
linear order, usable as the provisional detour order. -/
def next (F : Finset (Fin m)) (T : Finset ℕ)
    (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F) : Frame base where
  roots := T
  rank := id
  reserve := s.wall F
  anchors := s.anchors F
  tail := fun _ => ∅
  valid := valid
  free := free
  distinct := Set.injOn_id _

end Scene

end LargeTransversals.Upper.Search.Reserve

end

end

section

noncomputable section

/-!
# Area of a supplying label

The entire initial band and every occupied range belong to the area.
The assigned vertices off the track and the initial link are physical
vertices of the same region. Different labels have disjoint regions.
-/

namespace LargeTransversals.Upper.Search.Reserve.Scene

open Finset Grow Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {base : Track G P σ} {S : Frame base} {m g d cap w : ℕ}
    (s : Scene base S m g d cap w)

theorem length_eq : s.t.p.length = base.p.length := by
  rw [s.track]
  cases s.rev
  · rfl
  · exact reverse_length base

theorem get (x : ℕ) : s.t.p.getVert x = base.p.getVert (s.flip x) := by
  rw [s.track]
  unfold flip Pattern.flip
  cases s.rev
  · rfl
  · exact reverse_get base x

theorem flip_twice {x : ℕ} (hx : x ≤ base.p.length) : s.flip (s.flip x) = x :=
  Pattern.flip_flip s.rev hx

theorem label_bound (i : Fin m) : s.label i ≤ base.p.length :=
  (s.core.root_le (s.labels i)).trans_eq s.length_eq

theorem pos_bound (i : Fin m) : s.pos i ≤ base.p.length :=
  Pattern.flip_le s.rev (s.label_bound i)

@[simp] theorem flip_pos (i : Fin m) : s.flip (s.pos i) = s.label i :=
  s.flip_twice (s.label_bound i)

theorem pos_injective : Function.Injective s.pos := by
  intro i j h
  apply s.label.injective
  simpa only [flip_pos] using congrArg s.flip h

theorem spacing (i j : Fin m) (ne : i ≠ j) :
    d ≤ 2 * Nat.dist (s.pos i) (s.pos j) := by
  have h := s.spaced i j ne
  have hi := s.label_bound i
  have hj := s.label_bound j
  cases hr : s.rev
  · simpa only [pos,flip,Pattern.flip,hr,Bool.false_eq_true,ite_false] using h
  · simp only [pos,flip,Pattern.flip,hr,ite_true,Nat.dist]
    unfold Nat.dist at h
    omega

theorem order_at (i : Fin m) :
    s.label i < (s.W (s.label i)).lo ∧ (s.W (s.label i)).lo ≤ (s.W (s.label i)).hi ∧
      (s.W (s.label i)).hi ≤ base.p.length :=
  ⟨s.core.forward _ (s.labels i), (s.core.bounds _ (s.labels i)).1,
    (s.core.bounds _ (s.labels i)).2.trans_eq s.length_eq⟩

@[simp] theorem band_pos (i : Fin m) :
    s.band (s.pos i) = Count.band base s.rev s.W (s.label i) := by
  rw [band,flip_pos]

@[simp] theorem band_root (i : Fin m) : (s.band (s.pos i)).root = s.pos i := by
  rw [band_pos]
  rfl

theorem aligned (i : Fin m) : (s.band (s.pos i)).Directed (!s.rev) := by
  obtain ⟨lo,hi,bound⟩ := s.order_at i
  rw [band_pos]
  cases h : s.rev <;> simp only [Count.band,Band.Directed,Pattern.flip,Bool.not_false,
    Bool.not_true,ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem band_length (i : Fin m) : (s.band (s.pos i)).hi ≤ base.p.length := by
  rw [Band.hi,band_root,band_pos]
  exact max_le (s.pos_bound i) (Pattern.flip_le _ (s.order_at i).2.2)

theorem band_width (i : Fin m) :
    (s.band (s.pos i)).hi - (s.band (s.pos i)).lo =
      (s.W (s.label i)).hi - s.label i := by
  obtain ⟨lo,hi,bound⟩ := s.order_at i
  rw [band_pos]
  cases h : s.rev <;> simp only [Band.hi,Band.lo,Count.band,Pattern.flip,
    ite_true,Bool.false_eq_true,ite_false] <;> omega

theorem band_span (i : Fin m) :
    (s.band (s.pos i)).span base = s.t.span (s.label i) (s.W (s.label i)).hi := by
  rw [band_pos]
  exact Count.band_span s.track ((s.core.forward _ (s.labels i)).le.trans
    (s.core.bounds _ (s.labels i)).1) (s.core.bounds _ (s.labels i)).2

@[simp] theorem territory_pos (i : Fin m) : s.territory (s.pos i) = s.area i := by
  rw [territory,flip_pos]
  rfl

theorem current (i : Fin m) : Count.area s.A s.W (s.label i) ⊆ s.area i :=
  subset_union_left

theorem kept_cell (i : Fin m) (r : ℕ) : s.A.cell (s.label i) r ⊆ s.area i :=
  (s.core.cell_subset s.safe.toRecorded _ r).trans (s.current i)

theorem held (i : Fin m) : (s.band (s.pos i)).span base ⊆ s.area i := by
  rw [s.band_span]
  exact fun _ hx => s.current i (Count.area_of_start hx)

theorem links (i : Fin m) : S.tail (s.pos i) ⊆ s.area i := subset_union_right

theorem tail_off (i : Fin m) : Disjoint (S.tail (s.pos i)) P :=
  (disjoint_union_right.mp (s.exterior i)).2

theorem current_cases (i : Fin m) {v : V} (h : v ∈ Count.area s.A s.W (s.label i)) :
    v ∈ s.t.span (s.label i) (s.W (s.label i)).hi ∨ (v ∉ s.C.stop ∧ v ∉ s.C.D) := by
  rcases Count.mem_area.mp h with (h | ⟨x,⟨_,slot,hx⟩,rfl⟩) | ⟨hv,_,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨(s.core.toTerrain.range s.safe.toRecorded hx).1.2.1,
      disjoint_left.mp s.miss (s.t.mem x)⟩
  · have valid := s.safe.valid _ hv
    exact Or.inr ⟨valid.2.1,valid.2.2.1.1⟩

theorem current_tail (i j : Fin m) :
    Disjoint (Count.area s.A s.W (s.label i)) (S.tail (s.pos j)) := by
  apply disjoint_left.mpr
  intro v hv ht
  rcases s.current_cases i hv with h | h
  · exact disjoint_left.mp (s.tail_off j) ht (s.t.span_subset _ _ h)
  · exact h.1 (s.locked j ht)

theorem without_tail (i : Fin m) :
    Count.area s.A s.W (s.label i) ⊆ s.area i \ S.tail (s.pos i) :=
  fun _ h => mem_sdiff.mpr ⟨s.current i h,disjoint_left.mp (s.current_tail i i) h⟩

theorem away (i : Fin m) : Disjoint (s.area i) (S.reserve ∪ s.C.D) := by
  refine disjoint_union_left.mpr ⟨disjoint_left.mpr ?_,(disjoint_union_right.mp
    (s.exterior i)).1⟩
  intro v hv hu
  rcases s.current_cases i hv with h | h
  · rcases mem_union.mp hu with old | hd
    · exact disjoint_left.mp (s.free i) h old
    · exact disjoint_left.mp s.miss (s.t.span_subset _ _ h) hd
  · rcases mem_union.mp hu with old | hd
    · exact h.1 (s.old _ old h.2)
    · exact h.2 hd

theorem disjoint (i j : Fin m) (ne : i ≠ j) : Disjoint (s.area i) (s.area j) := by
  have core := s.core.separate s.safe.toRecorded (s.labels i) (s.labels j)
    (s.label.injective.ne ne)
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨core,s.current_tail i j⟩,
      disjoint_union_right.mpr ⟨(s.current_tail j i).symm,s.separate i j ne⟩⟩

theorem mass (F : Finset (Fin m)) :
    (F.biUnion s.area).card = ∑ i ∈ F, s.weight i := by
  exact card_biUnion (fun i _ j _ ne => s.disjoint i j ne)

theorem total [Fintype V] : ∑ i, s.weight i ≤ Fintype.card V := by
  rw [← s.mass]
  exact card_le_univ _

theorem total_real [Fintype V] {K : ℝ} (hk : (Fintype.card V : ℝ) ≤ K) :
    ∑ i, (s.weight i : ℝ) ≤ 5 * K := by
  have total' : ∑ i, (s.weight i : ℝ) ≤ Fintype.card V := by
    exact_mod_cast s.total
  have pos : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith

end LargeTransversals.Upper.Search.Reserve.Scene

end

end

section

noncomputable section

/-!
# Incremental cost of a sampled reservation

Each occupied receiver is contained in one basic block. A whole sampled
band needs only the blocks met by its own interval. Charge the new rail
closure once, independently of the older reserved volume.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset Grow Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {base : Track G P σ} {S : Frame base} {m g d cap w : ℕ}

theorem fixed_card (S : Frame base) (rev : Bool) :
    (fixed S rev).card ≤ 3 * S.anchors.card := by
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ S.anchors, 3 := by
      apply sum_le_sum
      intro b _
      unfold Band.cuts
      exact (card_insert_le _ _).trans (by
        have h := card_insert_le b.port ({b.last} : Finset ℕ)
        rw [card_singleton] at h
        omega)
    _ = _ := by simp [Nat.mul_comm]

namespace Scene

variable (s : Scene base S m g d cap w)

/-- The certified part of a row avoids even its own tail. -/
theorem kept {i : Fin m} {r : ℕ} {U J : Finset V}
    (hU : U ⊆ s.A.cell (s.label i) r)
    (hJ : J ⊆ s.t.span (s.label i) (s.W (s.label i)).hi) :
    U ∪ J ⊆ Count.area s.A s.W (s.label i) :=
  union_subset (hU.trans (s.core.cell_subset s.safe.toRecorded _ _))
    (fun _ h => Count.area_of_start (hJ h))

private theorem blocks_at (i : Fin m) :
    (blocks s.t g (s.area i)).card ≤ s.C.Z + 1 + (2 * (w/g) + 3) := by
  let y := s.label i
  have pick (b) (hb : b ∈ s.A.occ y) :
      ∃ x, x ∈ s.A.coords y ∧ s.C.block x = b := State.mem_occ.mp hb
  choose! rep hr using pick
  let cell (b : ℕ) := Grid.basic s.t.p.length g (rep b)
  let bandBlocks := (Icc y (s.W y).hi).image (Grid.basic s.t.p.length g)
  have subset : blocks s.t g (s.area i) ⊆ (s.A.occ y).image cell ∪ bandBlocks := by
    intro b hb
    obtain ⟨x,hx,hv,rfl⟩ := mem_blocks.mp hb
    have cur : s.t.p.getVert x ∈ Count.area s.A s.W y :=
      (mem_union.mp hv).resolve_right (fun tail =>
        disjoint_left.mp (s.tail_off i) tail (s.t.mem x))
    rcases (Count.point_area (s.core.bounds _ (s.labels i)).2 hx).mp cur with h | ⟨slot,rng⟩
    · exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr h))
    · have occ := s.core.toTerrain.occupied_of_range s.safe.toRecorded rng
      obtain ⟨coord,eq⟩ := hr _ occ
      have le := (State.mem_coords.mp coord).1
      exact mem_union_left _
        (mem_image.mpr ⟨_,occ,s.refineGrid _ _ le hx eq⟩)
  refine (card_le_card subset).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (s.safe.capped _)) ?_))
  have bd : (s.W y).hi - y ≤ w := s.width i
  exact (Grid.basic_interval _ _ _ _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_div_right bd)) _)

theorem area_blocks (i : Fin m) :
    (blocks base g (s.area i)).card ≤ s.C.Z + 1 + (2 * (w/g) + 3) := by
  have eq : (blocks s.t g (s.area i)).card = (blocks base g (s.area i)).card := by
    rw [s.track]
    cases s.rev
    · rfl
    · exact blocks_reverse_card base g _
  exact eq.ge.trans (s.blocks_at i)

theorem sample_blocks (F : Finset (Fin m)) :
    (blocks base g (F.biUnion s.area)).card ≤
      F.card * (s.C.Z + 1 + (2 * (w/g) + 3)) := by
  rw [blocks_biUnion]
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,smul_eq_mul] using sum_le_sum
    (s := F) (fun i _ => s.area_blocks i)

theorem wall_blocks (F : Finset (Fin m)) :
    (blocks base g (s.wall F)).card ≤ (blocks base g S.reserve).card +
      F.card * (s.C.Z + 1 + (2 * (w/g) + 3)) := by
  rw [wall,blocks_union,blocks_envelope]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (s.sample_blocks F) _)

theorem wall_volume (hg : 0 < g) (F : Finset (Fin m)) :
    (s.wall F).card ≤ S.reserve.card + ∑ i ∈ F, s.weight i +
      F.card * (s.C.Z + 1 + (2 * (w/g) + 3)) * g := by
  have h := envelope_card base hg (F.biUnion s.area)
  rw [s.mass] at h
  rw [Nat.add_assoc]
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (s.sample_blocks F)) _)) _)

theorem anchor_count (F : Finset (Fin m)) :
    (s.anchors F).card ≤ S.anchors.card + F.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem bill (hg : 0 < g) (F : Finset (Fin m)) (T : Finset ℕ)
    (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F) (rev : Bool) :
    Bill g w s.C.Z F.card (∑ i ∈ F, s.weight i)
      (blocks base g S.reserve).card (blocks base g (s.wall F)).card
      S.reserve.card (s.wall F).card S.anchors.card (s.anchors F).card
      (fixed (s.next F T valid free) rev).card :=
  ⟨s.wall_blocks F,s.wall_volume hg F,s.anchor_count F,fixed_card _ _⟩

theorem extend (F : Finset (Fin m)) : S.reserve ⊆ s.wall F := subset_union_left

theorem cover {F : Finset (Fin m)} {i : Fin m} (hi : i ∈ F) :
    s.area i ⊆ s.wall F :=
  (subset_biUnion_of_mem s.area hi).trans ((subset_envelope _ _ _).trans subset_union_right)

theorem add_band {F : Finset (Fin m)} {i : Fin m} (hi : i ∈ F) :
    s.band (s.pos i) ∈ s.anchors F :=
  mem_union_right _ (mem_image_of_mem _ hi)

theorem sealed (F : Finset (Fin m)) (h : Sealed base g S.reserve) :
    Sealed base g (s.wall F) := h.union (envelope_sealed _ _ _)

theorem wall_away (F : Finset (Fin m)) (h : Disjoint S.reserve s.C.D) :
    Disjoint (s.wall F) s.C.D := by
  refine disjoint_union_left.mpr ⟨h,envelope_disjoint s.miss ?_⟩
  apply disjoint_left.mpr
  intro v hv hd
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact disjoint_left.mp (s.away i) hi (mem_union_right _ hd)

theorem marked (F : Finset (Fin m)) {x : ℕ} (hx : x ≤ base.p.length)
    (h : base.p.getVert x ∈ s.wall F) :
    Grid.basic base.p.length g x ∈ blocks base g (s.wall F) :=
  mem_blocks.mpr ⟨x,hx,h,rfl⟩

end Scene

end LargeTransversals.Upper.Search.Reserve

end

end

section

noncomputable section

/-!
# Actual histories for earlier parents

An incoming line gives a stop in the oriented search, whereas a parent
and its gate are identified in the original track. Both endpoints of the
line are converted here. The own original link is removed from the
registered territory and is retained for the final detour.
-/

namespace LargeTransversals.Upper.Search.Reserve.Scene

open Finset Grow Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {base : Track G P σ} {S : Frame base} {m g d cap w : ℕ}
    (s : Scene base S m g d cap w)
    {F : Finset (Fin m)} {T : Finset ℕ} {i : Fin m} {p q y : ℕ}

/-- All indices at which the current reservation fixes the older rail,
available before the next family of gates has been chosen. -/
def newFixed (F : Finset (Fin m)) (rev : Bool) : Finset ℕ :=
  ((s.anchors F).biUnion Band.cuts).image (Pattern.flip rev base.p.length)

theorem bill_now (hg : 0 < g) (F : Finset (Fin m)) (rev : Bool) :
    Bill g w s.C.Z F.card (∑ i ∈ F, s.weight i)
      (blocks base g S.reserve).card (blocks base g (s.wall F)).card
      S.reserve.card (s.wall F).card S.anchors.card (s.anchors F).card
      (s.newFixed F rev).card :=
  s.bill hg F ∅ (by simp) (by simp) rev

/-- Original coordinates of the sampled suppliers. -/
def pool (F : Finset (Fin m)) := F.image s.pos

/-- This terminal was reached by the specified sampled supplier. -/
def option (F : Finset (Fin m)) (y p : ℕ) : Prop :=
  ∃ i ∈ F, s.pos i = p ∧ s.reaches i y

theorem pool_sub (F : Finset (Fin m)) : s.pool F ⊆ S.roots := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact s.roots i

theorem pool_mem (op : s.option F y p) : p ∈ s.pool F := by
  obtain ⟨i,hi,rfl,_⟩ := op
  exact mem_image_of_mem _ hi

theorem pool_root (hp : p ∈ s.pool F) : (s.band p).root = p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact s.band_root i

theorem pool_direction (hp : p ∈ s.pool F) : (s.band p).Directed (!s.rev) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact s.aligned i

theorem pool_length (hp : p ∈ s.pool F) : (s.band p).hi ≤ base.p.length := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact s.band_length i

theorem pool_held (hp : p ∈ s.pool F) : (s.band p).span base ⊆ s.territory p := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  rw [territory_pos]
  exact s.held i

theorem pool_away (hp : p ∈ s.pool F) :
    Disjoint (s.territory p) (S.reserve ∪ s.C.D) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  rw [territory_pos]
  exact s.away i

theorem pool_apart (hp : p ∈ s.pool F) (hq : q ∈ s.pool F) (ne : p ≠ q) :
    Disjoint (s.territory p) (s.territory q) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  rw [territory_pos,territory_pos]
  exact s.disjoint i j (fun eq => ne (congrArg _ eq))

theorem pool_cover (hp : p ∈ s.pool F) : s.territory p ⊆ s.wall F := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  rw [territory_pos]
  exact s.cover hi

theorem registered (hy : y ≤ base.p.length) (free : base.p.getVert y ∉ s.wall F)
    (op : s.option F y p) :
    ∃ W, Registered base (s.band p) (s.territory p \ S.tail p) y cap W := by
  obtain ⟨i,hi,rfl,r,early,contact⟩ := op
  have diff : s.flip y ≠ (s.W (s.label i)).lo := by
    intro eq
    have mem : base.p.getVert y ∈ s.t.span (s.label i) (s.W (s.label i)).hi := by
      apply s.t.mem_span.mpr
      refine ⟨s.flip y,?_,?_,?_⟩
      · rw [eq]
        exact (s.order_at i).1.le
      · rw [eq]
        exact (s.order_at i).2.1
      · rw [s.get, s.flip_twice hy]
    exact free (s.cover hi (s.current i (Count.area_of_start mem)))
  obtain ⟨W,ok⟩ := Count.contact_registered s.core s.safe.toRecorded s.track
    contact early diff (s.timed i)
  change Registered base _ _ (s.flip (s.flip y)) cap W at ok
  rw [s.flip_twice hy] at ok
  rw [band_pos,territory_pos]
  exact ⟨W, ok.mono (s.without_tail i)⟩

/-- Immediate parents may be from different classes. Restrict the
parent map to live gates, so the only histories needed are real stops. -/
def supply (F : Finset (Fin m)) (T : Finset ℕ)
    (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F)
    (parents : ℕ → Finset ℕ)
    (real : ∀ y ∈ T, ∀ p ∈ parents y, s.option F y p) :
    Inherit.Supply base S s.C.D cap where
  pool := s.pool F
  band := s.band
  area := s.territory
  parents y := if y ∈ T then parents y else ∅
  sampled := s.pool_sub F
  options := by
    intro y p hp
    by_cases hy : y ∈ T
    · rw [ite_eq_left hy] at hp
      exact s.pool_mem (real y hy p hp)
    · simp [hy] at hp
  root _ := s.pool_root
  aligned _ hp := ⟨_,s.pool_direction hp⟩
  length _ := s.pool_length
  held _ := s.pool_held
  links _ _ := subset_union_right
  away _ hp := by rw [union_comm]; exact s.pool_away hp
  separate _ hp _ hq := s.pool_apart hp hq
  free := by
    intro y p hp
    by_cases hy : y ∈ T
    · exact ⟨fun h => free y hy (s.extend F h),fun _ hq h => free y hy (s.pool_cover hq h)⟩
    · simp [hy] at hp
  history := by
    intro y p hp
    by_cases hy : y ∈ T
    · rw [ite_eq_left hy] at hp
      exact s.registered (valid _ hy) (free _ hy) (real _ hy p hp)
    · simp [hy] at hp

/-- One class with common parent intervals. The choice of T is independent
of the size and coordinates of the sampled pool, except for the stated
availability and order conditions. -/
def step (M : ℕ) (F : Finset (Fin m)) (T : Finset ℕ)
    (valid : ∀ y ∈ T, y ≤ base.p.length)
    (free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F)
    (options : Fin (Inherit.width M) → ℕ → Finset ℕ)
    (real : ∀ j y, y ∈ T → ∀ p ∈ options j y, s.option F y p)
    (number : ∀ j y, y ∈ T → (options j y).card = choices M)
    (ordered : ∀ i j, i < j → ∀ y ∈ T, ∀ z ∈ T,
      ∀ p ∈ options i y, ∀ q ∈ options j z, p < q) :
    Step base s.C.D M d cap S (s.next F T valid free) where
  forward := !s.rev
  pool := s.pool F
  options := options
  band := s.band
  area := s.territory
  sampled := s.pool_sub F
  supplies j y hy p hp := s.pool_mem (real j y hy p hp)
  number := number
  ordered := ordered
  apart := by
    intro p hp q hq ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact s.spacing i j (fun eq => ne (congrArg _ eq))
  root _ := s.pool_root
  aligned _ := s.pool_direction
  length _ := s.pool_length
  narrow := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [band_width]
    exact s.narrow i
  short := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    rw [band_width]
    exact s.short i
  held _ := s.pool_held
  links _ _ := subset_union_right
  away _ := s.pool_away
  separate _ hp _ hq := s.pool_apart hp hq
  inheritReserve := s.extend F
  inheritAnchors := subset_union_left
  enlarge _ := s.pool_cover
  fixed := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact s.add_band hi
  terminal _ _ := rfl
  history j y hy p hp := s.registered (valid _ hy) (free _ hy) (real j y hy p hp)

end LargeTransversals.Upper.Search.Reserve.Scene

end

end

section

noncomputable section

/-!
# Stationary positions and receivers in one generation

Two different estimates are needed. The global receiver count uses
the physical spacing of the bases. The cost of stationary positions
in a restricted family also uses the size of this generation.
-/

namespace LargeTransversals.Upper.Search.Density

open Finset Filter

/-- The generic allowance for pins includes the positions inherited from
earlier generations. The order bound uses the length of the track. -/
structure Data (ξ x p : ℝ) (k scale J n d : ℕ) (Y fixed : Finset ℕ) : Prop where
  xlo : 0 ≤ x
  xhi : x ≤ a ξ
  plo : 0 ≤ p
  phi : p ≤ a ξ - x
  order : (n : ℝ) ≤ (k : ℝ)^(2 + a ξ)
  low : (k : ℝ)^(1 + x - η ξ/5000) ≤ (d : ℝ)
  inside : Y ⊆ Iic n
  spaced : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → d ≤ 2 * Nat.dist i j
  size : (Y.card : ℝ) ≤ (k : ℝ)^(1 + p + η ξ/8)
  stations : (fixed.card : ℝ) ≤ 12 * (J + 1 : ℝ) *
    (1 + Y.card + (k : ℝ)^(p + 1/10))

/-- The third bound applies to the explicit budget used by `Grid.Data.Fits`. -/
structure Bounds (ξ x p : ℝ) (k scale n d : ℕ) (Y fixed : Finset ℕ) : Prop where
  wide : 100 * scale ≤ d
  positive : 0 < d / (100 * scale)
  labels : (Y.card : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/2000)
  stations : (fixed.card : ℝ) ≤ (k : ℝ)^(1 + a ξ - x + η ξ/2000)
  blocks : ((2 * (n / (d / (100 * scale))) + 1 + 2 * fixed.card : ℕ) : ℝ) ≤
    (k : ℝ)^(1 + a ξ - x + η ξ/2000)
  sparse : ((2 * fixed.card : ℕ) : ℝ) ≤ (k : ℝ)^(1 + p + η ξ/4)

def Rates (ξ : ℝ) (k scale J : ℕ) : Prop :=
  ∀ {x p : ℝ} {n d : ℕ} {Y fixed : Finset ℕ},
    Data ξ x p k scale J n d Y fixed → Bounds ξ x p k scale n d Y fixed

variable {ξ x p : ℝ} {k scale n d : ℕ} {Y fixed : Finset ℕ}

theorem Bounds.total (h : Bounds ξ x p k scale n d Y fixed) :
    (((Iic n).image (Grid.refined n (d / (100 * scale)) fixed)).card : ℝ) ≤
      (k : ℝ)^(1 + a ξ - x + η ξ/2000) := by
  refine le_trans ?_ h.blocks
  exact_mod_cast Grid.refined_total n (d / (100 * scale)) fixed

end LargeTransversals.Upper.Search.Density

end

end

section

/-! # Packing bases into the basic grid, with integer rounding -/

namespace LargeTransversals.Upper.Search.Density

open Finset

variable {scale n d g : ℕ} {Y : Finset ℕ}

/-- Floor division loses a factor smaller than two once the cell width
is positive. The last inequality also handles tracks shorter than a cell. -/
theorem widths (s : 0 < scale) (wide : 100 * scale ≤ d) (eq : g = d / (100 * scale)) :
    0 < g ∧ 2 * g ≤ d ∧ d < 200 * scale * g := by
  have pos : 0 < 100 * scale := by omega
  have hg : 0 < g := eq.symm ▸ Nat.div_pos wide pos
  have hdiv := Nat.mod_add_div d (100 * scale)
  rw [← eq] at hdiv
  have hm := Nat.mod_lt d pos
  have h1 : 100 * scale ≤ 100 * scale * g := Nat.le_mul_of_pos_right _ hg
  have h2 : 2 * g ≤ 100 * scale * g := Nat.mul_le_mul_right _ (by omega)
  have he : 200 * scale * g = 2 * (100 * scale * g) := by ring
  omega

theorem coarse_count (s : 0 < scale) (wide : 100 * scale ≤ d)
    (eq : g = d / (100 * scale)) (n : ℕ) :
    (n / g) * d ≤ 200 * scale * n := by
  have h := (widths s wide eq).2.2
  calc
    (n / g) * d ≤ (n/g) * (200 * scale * g) := Nat.mul_le_mul_left _ h.le
    _ = 200 * scale * (g * (n/g)) := by ring
    _ ≤ 200 * scale * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n g)

theorem spaced_injective (positive : 0 < g) (wide : 2 * g ≤ d)
    (spaced : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → d ≤ 2 * Nat.dist i j) :
    Set.InjOn (Grid.basic n g) (Y : Set ℕ) := by
  intro i hi j hj he
  by_contra ne
  have := spaced i hi j hj ne
  have := Grid.basic_dist positive he
  omega

theorem spaced_count (positive : 0 < g) (wide : 2 * g ≤ d)
    (inside : Y ⊆ Iic n)
    (spaced : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → d ≤ 2 * Nat.dist i j) :
    Y.card ≤ 2 * (n/g) + 1 := by
  rw [← card_image_of_injOn (spaced_injective (n := n) positive wide spaced)]
  exact (card_le_card (image_subset_image inside)).trans (Grid.basic_total _ _)

/-- The interval covered by a complete extended start has only a bounded
number of basic receivers, independently of the chosen scale. -/
theorem short_width (s : 0 < scale) (wide : 100 * scale ≤ d)
    (eq : g = d / (100 * scale)) : d / scale / g ≤ 200 := by
  obtain ⟨hg,_,h⟩ := widths s wide eq
  have h₁ : d / scale < 200 * g :=
    (Nat.div_lt_iff_lt_mul s).mpr (h.trans_eq (by ring))
  exact ((Nat.div_lt_iff_lt_mul hg).mpr h₁).le

theorem short_interval (s : 0 < scale) (wide : 100 * scale ≤ d)
    (eq : g = d / (100 * scale)) (n : ℕ) {x : ℕ}
    (span : ∀ y ∈ Y, x ≤ y ∧ y ≤ x + d / scale) :
    (Y.image (Grid.basic n g)).card ≤ 403 := by
  refine (Grid.basic_local n g span).trans ?_
  have := short_width s wide eq
  omega

theorem covering_width (s : 0 < scale) (wide : 100 * scale ≤ d)
    (eq : g = d / (100 * scale)) (r : ℕ) :
    2 * (r*d/g) + 3 ≤ 400 * r * scale + 3 := by
  obtain ⟨hg,_,h⟩ := widths s wide eq
  have h₁ : r*d/g ≤ 200 * r * scale := by
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      r*d/g*g ≤ r*d := Nat.div_mul_le_self _ _
      _ ≤ r * (200 * scale * g) := Nat.mul_le_mul_left _ h.le
      _ = _ := by ring
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 3).trans_eq (by ring)

end LargeTransversals.Upper.Search.Density

end

section

noncomputable section

/-!
# Uniform bounds on station and receiver counts

All arithmetic is uniform over the exponents of the current search.
The degree of the global bound comes from spacing, so it also holds
when the generation exponent reaches its allowed upper endpoint.
-/

namespace LargeTransversals.Upper.Search.Density

open Finset Real Filter

variable {ξ x p : ℝ} {k scale J n d : ℕ} {Y fixed : Finset ℕ}

private def constant (scale J : ℕ) : ℝ :=
  (400 * (scale:ℝ) + 1) + 24 * (J+1 : ℝ) * (400*(scale:ℝ) + 3)

private theorem constant_scale : 100 * (scale:ℝ) ≤ constant scale J := by
  unfold constant
  nlinarith [Nat.cast_nonneg (α := ℝ) scale, Nat.cast_nonneg (α := ℝ) J]

private theorem constant_levels : 72 * (J+1 : ℝ) ≤ constant scale J := by
  unfold constant
  nlinarith [Nat.cast_nonneg (α := ℝ) scale, Nat.cast_nonneg (α := ℝ) J]

private theorem absorb {u v : ℝ} (hk : 1 ≤ (k:ℝ))
    (large : constant scale J ≤ (k:ℝ)^(η ξ/10000)) (h : η ξ/10000 + u ≤ v) :
    constant scale J * (k:ℝ)^u ≤ (k:ℝ)^v := by
  have hp := zero_lt_one.trans_le hk
  refine (mul_le_mul_of_nonneg_right large (rpow_pos_of_pos hp u).le).trans ?_
  rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hk h

namespace Data

variable (r : Data ξ x p k scale J n d Y fixed)
include r

private theorem basic_estimate (hk : 1 ≤ (k:ℝ)) (he : 0 < η ξ)
    (s : 0 < scale) (wide : 100 * scale ≤ d) :
    ((2 * (n / (d / (100 * scale))) + 1 : ℕ) : ℝ) ≤
      (400*(scale:ℝ) + 1) * (k:ℝ)^(1 + a ξ - x + η ξ/5000) := by
  let g := d / (100 * scale)
  let u := 1 + a ξ - x + η ξ/5000
  let v := 1 + x - η ξ/5000
  have hp := zero_lt_one.trans_le hk
  have hcoarse : ((n/g : ℕ) : ℝ) * d ≤ 200 * (scale : ℝ) * n := by
    exact_mod_cast coarse_count s wide (show g = d / (100 * scale) from rfl) n
  have hbound : ((n/g : ℕ) : ℝ) ≤ 200 * (scale:ℝ) * (k:ℝ)^u := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp v)
    calc
      _ ≤ ((n/g : ℕ) : ℝ) * d := mul_le_mul_of_nonneg_left r.low (Nat.cast_nonneg _)
      _ ≤ 200 * (scale:ℝ) * n := hcoarse
      _ ≤ 200 * (scale:ℝ) * (k:ℝ)^(2 + a ξ) :=
        mul_le_mul_of_nonneg_left r.order (by positivity)
      _ = _ := by
        rw [mul_assoc (200 * (scale:ℝ)), ← rpow_add hp,
          show u + v = 2 + a ξ by unfold u v; ring]
  have hu : 1 ≤ (k:ℝ)^u := one_le_rpow hk (by unfold u; linarith [r.xhi])
  change ((2 * (n / g) + 1 : ℕ) : ℝ) ≤ (400*(scale:ℝ) + 1) * (k:ℝ)^u
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith only [hbound,hu]

private theorem sparse_estimate (hk : 1 ≤ (k:ℝ)) (he : 0 < η ξ)
    (large : constant scale J ≤ (k:ℝ)^(η ξ/10000)) :
    ((2 * fixed.card : ℕ) : ℝ) ≤ (k:ℝ)^(1+p+η ξ/4) := by
  let u := 1 + p + η ξ/8
  have hu : 1 ≤ (k:ℝ)^u := one_le_rpow hk (by unfold u; linarith [r.plo])
  have hp : (k:ℝ)^(p+1/10) ≤ (k:ℝ)^u :=
    rpow_le_rpow_of_exponent_le hk (by unfold u; linarith)
  have h₁ : (fixed.card:ℝ) ≤ 12*(J+1:ℝ)*(3*(k:ℝ)^u) := by
    refine r.stations.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hy : (Y.card:ℝ) ≤ (k:ℝ)^u := r.size
    linarith only [hu,hp,hy]
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 72*(J+1:ℝ)*(k:ℝ)^u := by linarith only [h₁]
    _ ≤ constant scale J * (k:ℝ)^u :=
      mul_le_mul_of_nonneg_right constant_levels (by positivity)
    _ ≤ _ := absorb hk large (by unfold u; linarith)

private theorem estimate (hk : 1 ≤ (k:ℝ)) (he : 0 < η ξ)
    (tiny : η ξ ≤ 1) (s : 0 < scale)
    (large : constant scale J ≤ (k:ℝ)^(η ξ/10000)) :
    Bounds ξ x p k scale n d Y fixed := by
  have wide : 100 * scale ≤ d := by
    have h₀ := rpow_le_rpow_of_exponent_le hk
      (show η ξ/10000 ≤ 1+x-η ξ/5000 by linarith [r.xlo])
    have h₁ : 100 * (scale:ℝ) ≤ d :=
      constant_scale.trans (large.trans (h₀.trans r.low))
    exact_mod_cast h₁
  let g := d / (100 * scale)
  let c := 2 * (n/g) + 1
  let u := 1 + a ξ - x + η ξ/5000
  let v := 1 + a ξ - x + η ξ/2000
  obtain ⟨hg,h₂,_⟩ := widths s wide (show g = d / (100 * scale) from rfl)
  have hy : Y.card ≤ c := spaced_count hg h₂ r.inside r.spaced
  have hc : (c:ℝ) ≤ (400*(scale:ℝ)+1)*(k:ℝ)^u := r.basic_estimate hk he s wide
  have hy' : (Y.card:ℝ) ≤ (400*(scale:ℝ)+1)*(k:ℝ)^u := (Nat.cast_le.mpr hy).trans hc
  have hu : 1 ≤ (k:ℝ)^u := one_le_rpow hk (by unfold u; linarith [r.xhi])
  have hp : (k:ℝ)^(p+1/10) ≤ (k:ℝ)^u :=
    rpow_le_rpow_of_exponent_le hk (by unfold u; linarith [r.phi])
  have hf : (fixed.card:ℝ) ≤ 12*(J+1:ℝ)*((400*(scale:ℝ)+3)*(k:ℝ)^u) := by
    refine r.stations.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [hu,hp,hy']
  have ht : ((c + 2 * fixed.card : ℕ) : ℝ) ≤ (k:ℝ)^v := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    refine le_trans ?_ (absorb (u := u) hk large (by unfold u v; linarith))
    unfold constant
    linarith only [hc,hf]
  have hy'' : Y.card ≤ c + 2 * fixed.card := hy.trans (Nat.le_add_right _ _)
  have hf' : fixed.card ≤ c + 2 * fixed.card := by omega
  exact ⟨wide,hg,(Nat.cast_le.mpr hy'').trans ht,(Nat.cast_le.mpr hf').trans ht,
    ht,r.sparse_estimate hk he large⟩

end Data

/-- One threshold works for all track lengths, cycle lengths, labels,
phase exponents and the stationary sets in all subsequent searches. -/
theorem eventually_rates (hξ : 0 < ξ) (hsmall : ξ ≤ 1/1000)
    (scale J : ℕ) (s : 0 < scale) :
    ∀ᶠ k : ℕ in atTop, Rates ξ k scale J := by
  have he : 0 < η ξ := by unfold η; positivity
  have tiny : η ξ ≤ 1 := by unfold η; linarith
  have large : ∀ᶠ k : ℕ in atTop, constant scale J ≤ (k:ℝ)^(η ξ/10000) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (show 0 < η ξ/10000 by positivity)).eventually
        (eventually_ge_atTop _))
  filter_upwards [eventually_ge_atTop (1 : ℕ),large] with k hk hc
  intro x p n d Y fixed r
  exact r.estimate (by exact_mod_cast hk) he tiny s hc

end LargeTransversals.Upper.Search.Density

end

end

section

noncomputable section

/-!
# Fixed endpoints of old bands

Every fixed endpoint is itself reserved. A later search can change
orientation, so record this statement on the original rail and transfer
it to either orientation.
-/

namespace LargeTransversals.Upper.Search.Reserve

open Finset Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {base t : Track G P σ} {S : Frame base} {m g d cap w : ℕ} {rev : Bool}

/-- Each band kept by the frame really occupies a reserved portion of
the track. This implies the corresponding property for all fixed cuts. -/
def Anchored (S : Frame base) : Prop :=
  ∀ b ∈ S.anchors, ∀ x ∈ b.cuts, x ≤ base.p.length ∧ base.p.getVert x ∈ S.reserve

theorem anchored_empty (h : S.anchors = ∅) : Anchored S := by
  intro b hb
  exact (notMem_empty _ (h ▸ hb)).elim

theorem Anchored.fixed_bound (h : Anchored S) {p : ℕ} (hp : p ∈ fixed S rev) :
    p ≤ base.p.length := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
  exact Pattern.flip_le _ (h b hb x hx).1

theorem Anchored.fixed_mem (h : Anchored S)
    (eq : t = if rev then base.reverse else base)
    {p : ℕ} (hp : p ∈ fixed S rev) : t.p.getVert p ∈ S.reserve := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
  obtain ⟨le,hv⟩ := h b hb x hx
  rw [eq]
  cases rev with
  | false => exact hv
  | true =>
    change base.reverse.p.getVert (base.p.length - x) ∈ S.reserve
    rw [reverse_get,Nat.sub_sub_self le]
    exact hv

theorem band_cut_bounds {b : Band} {dir : Bool} (h : b.Directed dir) {x : ℕ}
    (hx : x ∈ b.cuts) : b.lo ≤ x ∧ x ≤ b.hi := by
  simp only [Band.cuts,mem_insert,mem_singleton] at hx
  unfold Band.lo Band.hi
  unfold Band.Directed at h
  split at h <;> omega

namespace Scene

variable (s : Scene base S m g d cap w)
    {F : Finset (Fin m)} {T : Finset ℕ} {i : Fin m}

theorem band_fixed (F : Finset (Fin m)) (h : Anchored S)
    {b : Band} (hb : b ∈ s.anchors F) {x : ℕ} (hx : x ∈ b.cuts) :
    x ≤ base.p.length ∧ base.p.getVert x ∈ s.wall F := by
  rcases mem_union.mp hb with old | new
  · obtain ⟨le,hv⟩ := h b old x hx
    exact ⟨le,s.extend F hv⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp new
  obtain ⟨lo,up⟩ := band_cut_bounds (s.aligned i) hx
  have held : base.p.getVert x ∈ (s.band (s.pos i)).span base :=
    base.mem_span.mpr ⟨x,lo,up,rfl⟩
  exact ⟨up.trans (s.band_length i),s.cover hi (s.held i held)⟩

theorem anchored_next (h : Anchored S)
    {valid : ∀ y ∈ T, y ≤ base.p.length}
    {free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F} :
    Anchored (s.next F T valid free) :=
  fun _ hb _ hx => s.band_fixed F h hb hx

theorem root_fixed (rev : Bool) (hi : i ∈ F) :
    Pattern.flip rev base.p.length (s.pos i) ∈ s.newFixed F rev := by
  apply mem_image_of_mem
  apply mem_biUnion.mpr
  exact ⟨_,s.add_band hi,by rw [Band.cuts,s.band_root]; exact mem_insert_self _ _⟩

theorem root_fixed_next (rev : Bool) (hi : i ∈ F)
    {valid : ∀ y ∈ T, y ≤ base.p.length}
    {free : ∀ y ∈ T, base.p.getVert y ∉ s.wall F} :
    Pattern.flip rev base.p.length (s.pos i) ∈ fixed (s.next F T valid free) rev :=
  s.root_fixed rev hi

theorem fixed_next_mem (h : Anchored S) (eq : t = if rev then base.reverse else base)
    {p : ℕ} (hp : p ∈ s.newFixed F rev) : t.p.getVert p ∈ s.wall F := by
  have valid : ∀ y ∈ (∅ : Finset ℕ), y ≤ base.p.length := by simp
  have free : ∀ y ∈ (∅ : Finset ℕ), base.p.getVert y ∉ s.wall F := by simp
  exact (s.anchored_next h (valid := valid) (free := free)).fixed_mem eq hp

end Scene

end LargeTransversals.Upper.Search.Reserve

end

end
