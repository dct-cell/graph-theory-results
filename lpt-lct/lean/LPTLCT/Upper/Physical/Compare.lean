module

public import LPTLCT.Upper.Physical.Collect
public import LPTLCT.Upper.Physical.Protect
public import LPTLCT.Upper.Physical.Groups

@[expose] public section

namespace LargeTransversals.Upper.Physical
open Finset SimpleGraph
open scoped Sym2

open Real Filter Search
noncomputable section

/-!
## Two comparisons with the circumference of the same missed block

For the first comparison a sample uses its own lines. The second
allows groups of terminals, with at most three attachments per group.
All widths are chosen after the missed member is known.
-/

open Rate

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X U P J : Finset V} {m s k : ℕ} {ξ x p F v c₀ : ℝ}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}
    (gl : Global G Fm D X ξ x k) (con : Concentrated ξ p k C)
    (d : Donor C)
    (q : Rate.Data ξ p F k d.W.card (Table.rows (d.receivers con.pruned).E).card
      C.gates.card ((s/10 + 16*classLoss k - 1)/(16*classLoss k))
      ((C.degree+15)/16) C.low)
    (rail : Rail.Three (η ξ) c₀) (loss : (k:ℝ)^(-η ξ) ≤ c₀)

include gl con q rail loss

theorem ordinary_comparison
    (sam : (d.receivers con.pruned).Sampled d.W U k
      ((k:ℝ)^(-Rate.sample₁ ξ F)) (η ξ))
    (hp : P ∈ Fm) (safe : Disjoint P (d.Z U ∪ d.W))
    (block : BlockOff G J P) (dj : D ⊆ J) (long : 100*(0+1) ≤ circumference G J)
    (obs : AtBlock ξ v k (circumference G J) (dirt P.card (circumference G J))) :
    Fits ξ p F v := by
  by_contra fail
  obtain ⟨y,c,cy,base⟩ := gl.cycle
  have conn : ConnectedOn G D := base ▸ walk_connectedOn c
  have cov := d.cover con.pruned conn sam.sub (gl.best _ hp) block dj long
    (Finset.disjoint_union_right.mp safe).2 (Finset.disjoint_union_right.mp safe).1
  have budget := q.high obs fail
  have test := q.ordinary_test obs loss budget.dirty
  have pos := q.large.ηpos
  have sub : (k:ℝ)^(Rate.sample₁ ξ F + η ξ / 2) ≤ ↑(Rate.up k (F + 15*η ξ)) :=
    ((up_lo k (F+15*η ξ)).mono q.large (y:=Rate.sample₁ ξ F + η ξ/2) (by unfold Rate.sample₁; linarith only [pos])).val
  have many := d.many_rec con.pruned
  have heavy := (d.receivers con.pruned).heavy_high cov many budget (sam.two_power sub)
  have low : η ξ ≤ Rate.sample₁ ξ F := by
    unfold Rate.sample₁
    linarith only [pos,q.lines.left]
  have proportion := sample_power_count sam.positive test.probability.val
  have size := Rate.sizes q.large test.stock test.width test.degree
    (sam.sparse_power low) test.cost test.groups test.probability
  apply collect_false cov many rail c cy base (d.H_sub_Z U) dj
    (d.attached sam.sub (Rate.down k (count₁ ξ F v)))
    (Λ:=1) (by simp) (by intros a _ b _ e; rw [mem_singleton.mp e]) (by simp)
    ((by decide : 1000 ≤ 10000).trans test.width) _ (sam.scale_power _ test.probability.val)
    heavy test.dirty size test.length
  exact le_trans (by norm_num : (100:ℝ) ≤ 1000000) (sam.power_large.trans proportion)

theorem grouped_comparison {plan : Network.Plan}
    (pack : Network.Package A d.i d.candidate d.S₀ plan)
    (stock : LB k plan.K (1 - f ξ p + δ ξ p - 31*η ξ))
    (limit : UB k plan.limit (δ ξ p - (f ξ p - F)))
    (sam : (d.receivers con.pruned).Sampled pack.leaves U k
      ((k:ℝ)^(-Rate.sample₂ ξ)) (η ξ))
    (hp : P ∈ Fm) (safe : Disjoint P (d.packZ pack U ∪ pack.leaves))
    (block : BlockOff G J P) (dj : D ⊆ J) (long : 100*(0+1) ≤ circumference G J)
    (obs : AtBlock ξ v k (circumference G J) (dirt P.card (circumference G J)))
    (ok : Fits ξ p F v) : False := by
  obtain ⟨y,c,cy,base⟩ := gl.cycle
  have conn : ConnectedOn G D := base ▸ walk_connectedOn c
  have cov := d.packCover pack con.pruned conn sam.sub (gl.best _ hp) block long dj
    (Finset.disjoint_union_right.mp safe).2 (Finset.disjoint_union_right.mp safe).1
  have stock' : LB k pack.leaves.card (1 - f ξ p + δ ξ p - 31*η ξ) := by
    rw [pack.leaves_card]
    exact stock
  have test := q.group_test obs ok loss stock' limit
  have low : η ξ ≤ Rate.sample₂ ξ := by
    unfold Rate.sample₂
    linarith only [q.large.ηpos]
  have size := Rate.sizes q.large test.stock test.width test.degree
    (sam.sparse_power low) test.cost test.groups test.probability
  have inside : D ∪ d.ear.verts ⊆ d.packZ pack U :=
    subset_union_left.trans subset_union_left
  exact collect_sampled_false cov (d.packMany pack con.pruned) rail c cy base
    inside dj (d.packAttached pack sam.sub (Rate.down k (count₂ ξ F)))
    (pack.grp_sizes sam.sub) (pack.grp_classify sam.sub) (pack.grp_self sam.sub)
    ((by decide : 1000 ≤ 10000).trans test.width) sam
    (sample_power_count sam.positive test.probability.val) (q.many obs ok stock').1
    test.dirty size test.length

end
end LargeTransversals.Upper.Physical
