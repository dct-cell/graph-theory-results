module

public import LPTLCT.Upper.Sectors.Conflict

@[expose] public section

section

noncomputable section

/-!
# One positive generation

The common fixed set is chosen before any labels are discarded. This
preserves the receiver partition when the joint search is restricted.
Membership in Y below refers to the reverse orientation, while the
retained labels K and terminals W use the original orientation.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Slot.Ready

variable (v : Ready u)

def fixed := v.windows.pins ∪ Reserve.fixed v.fr true

abbrev initial (cut : ℕ → Finset V) := v.windows.joint M v.fixed v.group cut

abbrev data (cut : ℕ → Finset V) (Y : Finset ℕ) := (v.initial cut).restrict Y

theorem fixed_card : v.fixed.card ≤ 4*v.m := by
  have h := v.windows.pins_card
  rw [v.label_count] at h
  have old := (Reserve.fixed_card v.fr true).trans v.anchors
  exact (card_union_le _ _).trans (by omega)

theorem pins : v.windows.pins ⊆ v.fixed := subset_union_left

theorem fixed_range : ∀ i ∈ v.fixed, i ≤ z.t.p.length := by
  intro i hi
  rcases mem_union.mp hi with h | h
  · exact v.windows.pins_bound h
  · exact v.pinned.fixed_bound h

theorem fixed_old (B : Inherit.Band) (hB : B ∈ v.fr.anchors) (y : ℕ) (hy : y ∈ B.cuts) :
    z.t.p.length-y ∈ v.fixed :=
  mem_union_right _ (mem_image_of_mem (Pattern.flip true z.t.p.length)
    (mem_biUnion.mpr ⟨B,hB,hy⟩))

theorem physical : ReturnWindows.physical z v.labels = v.fr.roots :=
  ReturnWindows.physical_reversed v.room.range

theorem initial_groups (cut : ℕ → Finset V) : (v.initial cut).groups = v.groupsSet := by
  rw [initial,v.windows.joint_groups, v.physical]

theorem sealed (c : First.Context z ξ k M) :
    Reserve.Sealed z.t (mesh M z.d.length) v.fr.reserve := by
  rw [c.mesh_eq]
  exact v.closed

theorem label_root {i : ℕ} (hi : i ∈ v.labels) : z.t.p.length - i ∈ v.fr.roots :=
  v.physical ▸ (show z.t.p.length - i ∈ ReturnWindows.physical z v.labels from
    mem_image_of_mem _ hi)

end Slot.Ready

/-- A fresh run after pruning the exceptional pairs of groups. -/
structure Screen (v : Slot.Ready u) where
  cut : ℕ → Finset V
  Y : Finset ℕ
  front : Finset V
  sub : Y ⊆ v.labels
  enough : v.m ≤ Y.card + 4*v.groupsSet.card^2
  r : Fresh.Run (v.data cut Y) front

namespace Screen

variable {v : Slot.Ready u} (a : Screen v)

abbrev q := v.data a.cut a.Y

theorem groups : a.q.groups ⊆ v.groupsSet := by
  rw [← v.initial_groups a.cut]
  exact Joint.Data.restrict_groups a.sub

theorem labels : a.q.labels.card ≤ v.m := (card_le_card a.sub).trans_eq v.label_count

theorem roots (i : ℕ) (hi : i ∈ a.q.labels) : z.t.p.length - i ∈ v.fr.roots :=
  v.label_root (a.sub hi)

/-- The outputs of terminal selection and the final pruning. -/
structure Pick where
  W : Finset ℕ
  K : Finset ℕ
  sparse : Terminal.Keeps a.r.E (Fresh.target a.q) W
  sub : K ⊆ Fresh.labels a.q
  many : v.m/10 ≤ K.card
  cap : ∀ y ∈ K, (a.r.A.occ (z.t.reverse.p.length-y)).card ≤ Number.cap ξ k a.q.g
  cost : ∀ y ∈ K, (a.r.cut W y).card ≤ b.s / 10 - 1
  volume : ∀ y ∈ K, (a.r.area y).card ≤ Number.volume ξ k
  leave : ∀ y ∈ K, ∀ U ∈ F, ¬ U ⊆ a.r.cell y

end Screen

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Running the three searches

The private cuts used to prune direct conflicts are kept for the joint
search, including after deletion of exceptional labels. The resulting
separator gives a fresh set of records. An exterior meeting among these
records is covered by the same three-pair exclusion.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Slot.Ready u}

/-- These estimates use the actual mesh. In particular the private
cuts are paid for at their original size when bounding occupied slots. -/
structure Screen.Paid (a : Screen v) : Prop where
  sep : a.q.Result (Fintype.card V) (bits k) a.front
  cut : ∀ g, (a.cut g).card ≤ Private.Input.amount (Fintype.card V)
    (mesh M z.d.length) v.labels.card v.fixed.card (Form.factor (bits k) 1)
  exterior : Bisect.Controlled (fun x i => (i,x) ∈ a.r.O) (Fresh.group a.q) 3

namespace Slot.Ready

variable (v : Ready u)

theorem survives (num : Number.Scale ξ k) {Y : Finset ℕ}
    (h : v.m ≤ Y.card + 4*v.groupsSet.card^2) : Y.Nonempty := by
  have small : 4*v.groupsSet.card^2 ≤ v.m/100 :=
    (Nat.mul_le_mul_right _ (show 4 ≤ 24*3*logK k+6+4 by omega)).trans (num.erase v.size)
  have m := num.labels_pos v.size
  exact card_pos.mp (by omega)

theorem screen (c : First.Context z ξ k M) (num : Number.Scale ξ k)
    (lim : Private.Scale ξ (100*η ξ) (Private.multiplier M) k)
    (depth : j+1 ≤ M) : ∃ a : Screen v, a.Paid := by
  have fixed : (v.fixed.card : ℝ) ≤ (k:ℝ)^(2-ξ+100*η ξ/2) :=
    (num.pins v.size (v.fixed_card.trans (by omega))).trans
      (num.mono (by linarith only [num.eta_pos]))
  have sub : ReturnWindows.physical z v.labels ⊆ v.fr.roots := v.physical.le
  obtain ⟨cut,valid,_,_,_,bill⟩ := v.windows.joint_paid c.thresholds.ret c.standard
    c.global lim v.ladder depth sub (Subset.refl _) (v.sealed c) v.pins v.fixed_range fixed
  have no := v.windows.no_three c.thresholds.ret c.standard v.ladder depth valid
    sub (Subset.refl _)
  have same := v.windows.same c.thresholds.ret c.standard c.global v.ladder depth
    sub (Subset.refl _) (v.sealed c) v.pins cut
  obtain ⟨Y,keep,count,ok,direct,external⟩ := Conflict.retain valid rfl same no
  change Y ⊆ v.labels at keep
  have enough : v.m ≤ Y.card + 4*v.groupsSet.card^2 := by
    change (v.labels \ Y).card ≤ 4 * (v.initial cut).groups.card^2 at count
    rw [card_sdiff_of_subset keep,v.initial_groups,v.label_count] at count
    omega
  have depth_order : z.t.reverse.p.length < 2^bits k := by
    rw [Reserve.reverse_length]
    exact Global.track_bound z c.global
  obtain ⟨front,sep⟩ := ok.search direct depth_order
  obtain ⟨run⟩ := Fresh.run ok (v.survives num enough) sep.apart
  exact ⟨⟨cut,Y,front,keep,enough,run⟩,sep,bill,external front run⟩

end Slot.Ready

end LargeTransversals.Upper.Cube

end

end
