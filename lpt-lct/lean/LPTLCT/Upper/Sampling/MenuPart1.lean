module

public import LPTLCT.Upper.Parallel.Anchor
public import LPTLCT.Upper.Parallel.Generation
public import Mathlib.Data.Nat.Pairing

@[expose] public section

section

noncomputable section

/-!
# The new panel determined by a ticket function

The anchor and the code fix the whole chain of intervals. Giving
unused group names a default code makes the construction total.
The chain identity does not require a valid sample.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search Cube.Hull

variable {k j r b : ℕ} {U : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}

namespace TableBook

variable (B : TableBook k r b U rank loJ hiJ)

def readCode (g : ℕ) : Fin r :=
  if h : g.unpair.2 < r then ⟨g.unpair.2,h⟩ else B.code ∅ 0

theorem readCode_pair (p : ℕ) (c : Fin r) : B.readCode (Nat.pair p c.val) = c := by
  unfold readCode
  simp only [Nat.unpair_pair,dite_eq_left c.isLt]

def readDraw (N g : ℕ) : Draw :=
  let high := min N (B.hi g.unpair.1 (B.readCode g))
  ⟨g.unpair.1,⟨min high (B.lo g.unpair.1 (B.readCode g)),high,min_le_left _ _⟩⟩

theorem readDraw_pair (N : ℕ) (V : Finset ℕ) (p : ℕ) :
    B.readDraw N (Nat.pair p (B.code V p).val) = B.draw N V p := by
  simp only [readDraw,draw,Nat.unpair_pair,readCode_pair]

end TableBook

/-- Every group points to the old group of its anchor. -/
def panelPrior (A : Panel j) (g : ℕ) := A.group g.unpair.1

variable (A : Panel j) (B : TableBook k r b U rank loJ hiJ) (N : ℕ)
    (V : ℕ → Finset ℕ) (p : ℕ → ℕ)

def newPanel : Panel (j+1) where
  group y := Nat.pair (p y) (B.code (V y) (p y)).val
  zone g := (B.readDraw N g).chain A

theorem newPanel_group (y : ℕ) :
    (newPanel A B N V p).group y = Nat.pair (p y) (B.code (V y) (p y)).val := rfl

theorem newPanel_chain (y : ℕ) :
    (newPanel A B N V p).zone ((newPanel A B N V p).group y) =
      (B.draw N (V y) (p y)).chain A := by
  exact congrArg (fun d => Draw.chain d A) (B.readDraw_pair N (V y) (p y))

theorem newPanel_zero (y : ℕ) :
    (newPanel A B N V p).zone ((newPanel A B N V p).group y) 0 =
      (B.draw N (V y) (p y)).box := by rw [newPanel_chain]; rfl

theorem newPanel_succ (g : ℕ) (l : Fin j) :
    (newPanel A B N V p).zone g l.succ = A.zone (panelPrior A g) l := by
  simp only [newPanel,Draw.chain,Fin.cases_succ,TableBook.readDraw,panelPrior]

theorem newPanel_prior (y : ℕ) :
    panelPrior A ((newPanel A B N V p).group y) = A.group (p y) := by
  simp only [panelPrior,newPanel_group,Nat.unpair_pair]

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# Charging the new groups and comparing their columns

A group is encoded by the physical position of the anchor and one
entry of the finite code alphabet. All comparisons work across lists.
-/

namespace LargeTransversals.Upper.Poly

open Finset Search

variable {k j r b : ℕ} {U : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}
    (A : Panel j) (B : TableBook k r b U rank loJ hiJ) (N : ℕ)
    (V : ℕ → Finset ℕ) (p : ℕ → ℕ)

/-- The orientation of the second order is read back from the group. -/
def menuUp (B : TableBook k r b U rank loJ hiJ) (g : ℕ) := !(B.down (B.readCode g))

theorem newPanel_anchor (y : ℕ) :
    ((newPanel A B N V p).group y).unpair.1 = p y := by
  rw [newPanel_group,Nat.unpair_pair]

theorem newPanel_code (y : ℕ) :
    B.readCode ((newPanel A B N V p).group y) = B.code (V y) (p y) :=
  B.readCode_pair _ _

theorem newPanel_same {y z : ℕ}
    (same : (newPanel A B N V p).group y = (newPanel A B N V p).group z) :
    p y = p z ∧ B.code (V y) (p y) = B.code (V z) (p z) := by
  refine ⟨?_,?_⟩
  · rw [←newPanel_anchor A B N V p y,same,newPanel_anchor]
  · exact (newPanel_code A B N V p y).symm.trans
      ((congrArg B.readCode same).trans (newPanel_code A B N V p z))

theorem newPanel_count (Y : Finset ℕ) :
    (Y.image (newPanel A B N V p).group).card ≤ (Y.image p).card * r := by
  let names := ((Y.image p) ×ˢ (univ : Finset (Fin r))).image
    (fun q => Nat.pair q.1 q.2.val)
  have sub : Y.image (newPanel A B N V p).group ⊆ names := by
    intro g hg
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr ⟨(p y,B.code (V y) (p y)),
      mem_product.mpr ⟨mem_image_of_mem _ hy,mem_univ _⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by
    rw [card_product,card_univ,Fintype.card_fin]))

theorem newPanel_charge {Y S : Finset ℕ} (cover : ∀ y ∈ Y, p y ∈ S) :
    (Y.image (newPanel A B N V p).group).card ≤ S.card * r :=
  (newPanel_count A B N V p Y).trans
    (Nat.mul_le_mul_right _ (card_le_card (image_subset_iff.mpr cover)))

theorem newPanel_limit (Y : Finset ℕ) (limit : ∀ q, (Y.filter fun y => p y = q).card ≤ k)
    (g : ℕ) : (Y.filter fun y => (newPanel A B N V p).group y = g).card ≤ k := by
  refine (card_le_card ?_).trans (limit g.unpair.1)
  intro y hy
  obtain ⟨mem,eq⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem,(newPanel_anchor A B N V p y).symm.trans
    (congrArg (fun x : ℕ => x.unpair.1) eq)⟩

/-- The two orders required at a new layer are constant across all
members of each new panel group. -/
theorem newPanel_compare {y z : ℕ} (hy : Sample k U (V y)) (hz : Sample k U (V z))
    (py : p y ∈ B.good (V y)) (pz : p z ∈ B.good (V z))
    (same : (newPanel A B N V p).group y = (newPanel A B N V p).group z)
    (i i' : Fin 144) (lt : i < i') (a a' : Fin 120) :
    B.row (V y) (p y) i a < B.row (V z) (p z) i' a' ∧
    (if menuUp B ((newPanel A B N V p).group y)
     then rank (B.row (V y) (p y) i a) < rank (B.row (V z) (p z) i' a')
     else rank (B.row (V z) (p z) i' a') < rank (B.row (V y) (p y) i a)) := by
  obtain ⟨he,code⟩ := newPanel_same A B N V p same
  rw [menuUp,newPanel_code]
  rw [← he] at code pz ⊢
  have ord := B.across hy hz py pz code i i' lt a a'
  cases d : B.down (B.code (V y) (p y)) <;> simpa [d] using ord

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-!
# The common frame obtained from the sampled rows

All panels share the same set of physical positions and the same wall.
Even a sampled row unused by the selected tickets retains its protected
start and its entire earlier territory.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {ξ : ℝ} {k M j : ℕ}
    (u : Generation z ξ k M j) {sample : Finset (Fin u.m)} {Y : Finset ℕ}
    (e : Cube.Returned z (u.wall sample) k j Y)

def frame : Frame z.t where
  roots := e.good
  rank := id
  reserve := u.wall sample
  anchors := u.fr.anchors ∪ sample.image (fun i => u.band (u.pos i))
  tail := fun _ => ∅
  valid := e.room.range
  free := e.outside
  distinct := Set.injOn_id _

theorem nextRoutes : Cube.Routes z (frame u e) k (j+1) :=
  e.fee rfl (Subset.refl _)

theorem nextPinned : Reserve.Anchored (frame u e) := by
  intro B hB p hp
  rcases mem_union.mp hB with hs | hs
  · obtain ⟨le,mem⟩ := u.pinned B hs p hp
    exact ⟨le,u.old sample mem⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  obtain ⟨lo,up⟩ := Reserve.band_cut_bounds (u.aligned i) hp
  exact ⟨up.trans (u.length i),u.cover hi (u.held i (z.t.mem_span.mpr ⟨p,lo,up,rfl⟩))⟩

theorem nextAnchors : 3 * (frame u e).anchors.card ≤ 4 * u.m := by
  have le : (frame u e).anchors.card ≤ u.fr.anchors.card + sample.card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have size : sample.card ≤ u.m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have old := u.anchors
  omega

theorem nextSealed :
    Reserve.Sealed z.t (z.d.length/(100*a.scale)) (frame u e).reserve := u.sealed sample

theorem nextMiss : Disjoint (frame u e).reserve z.d.support.toFinset := u.wall_miss sample

end LargeTransversals.Upper.Poly

end

end
