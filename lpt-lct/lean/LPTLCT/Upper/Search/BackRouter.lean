module

public import LPTLCT.Upper.Search.BackPaid

@[expose] public section

noncomputable section

/-! # Physical return invariant of a frame

An original root has one link, with all of its interior vertices in
its private tail. A later gate admits repeated requests in the reserved
region. Keeping these two alternatives explicit avoids charging the
initial linkage in full to any subsequent frame.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

variable {V ι : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {prm : ArmParams}
    {k m g cap w s T slots choices L c c' : ℕ} {ξ β : ℝ}
    {z : Arms G F X σ prm} {wall wall' : Finset V} {b : ι → V}

def BackRoute.widen {x : V} (p : BackRoute z wall c x)
    (sub : wall ⊆ wall') (le : c ≤ c') : BackRoute z wall' c' x :=
  ⟨p.path,p.tip,p.price.trans le,fun v hv ne hd => sub (p.reserved v hv ne hd)⟩

theorem BackNet.widen (net : BackNet z wall L c b)
    (sub : wall ⊆ wall') (le : c ≤ c') : BackNet z wall' L c' b := by
  intro n hn f hf
  obtain ⟨r,ds⟩ := net _ hn _ hf
  exact ⟨fun i => (r i).widen sub le,ds⟩

theorem FanNet.widen (net : FanNet z wall L c b)
    (sub : wall ⊆ wall') (le : c ≤ c') : FanNet z wall' L c' b := by
  intro n hn f
  obtain ⟨r,ds⟩ := net _ hn f
  exact ⟨fun i => (r i).widen sub le,ds⟩

/-- Physical counterpart to the recorded ancestral frame. -/
def FrameRoutes (z : Arms G F X σ prm) (S : Inherit.Frame z.t) (L c : ℕ) : Prop :=
  (Inherit.Ground z S ∧ prm.f ≤ c) ∨ GateFans z S.reserve L c z.t S.roots

namespace FrameRoutes

variable {S : Inherit.Frame z.t}

theorem initial (z : Arms G F X σ prm) (L : ℕ) :
    FrameRoutes z (Inherit.Frame.initial z) L prm.f :=
  Or.inl ⟨Inherit.Frame.initial_ground z,le_rfl⟩

theorem widen (h : FrameRoutes z S L c) (le : c ≤ c') : FrameRoutes z S L c' := by
  rcases h with ⟨g,cost⟩ | net
  · exact Or.inl ⟨g,cost.trans le⟩
  · exact Or.inr (FanNet.widen net le_rfl le)

theorem restrict (h : FrameRoutes z S L c) (Y : Finset ℕ) (sub : Y ⊆ S.roots) :
    FrameRoutes z (S.restrict Y sub) L c := by
  rcases h with ⟨g,cost⟩ | net
  · exact Or.inl ⟨⟨fun i hi => g.roots i (sub hi)⟩,cost⟩
  · exact Or.inr (net.restrict sub)

/-- Only the tails of the indices actually in the request need to be
included in the current wall. -/
theorem ground (h : Inherit.Ground z S) (le : prm.f ≤ c)
    (f : ι → ℕ) (inj : Function.Injective f) (valid : ∀ i, f i ∈ S.roots)
    (tail : ∀ i, S.tail (f i) ⊆ wall) (L : ℕ) :
    BackNet z wall L c (fun i => z.t.p.getVert (f i)) := by
  choose idx eq _ inside using fun i => h.roots _ (valid i)
  have idist : Function.Injective idx := fun i j e =>
    inj ((eq i).symm.trans ((congrArg z.rootPos e).trans (eq j)))
  have incl : InitialWall z wall idx := by
    intro i v hv ne hd
    rcases mem_union.mp (inside i hv) with h | h
    · have hp := (mem_union.mp h).resolve_right hd
      exact (ne ((z.links.link _).right _ hp (Link.mem_verts.mp hv))).elim
    · exact tail i h
  have same : (fun i => z.t.p.getVert (f i)) = (fun i => (z.links.link (idx i)).y) :=
    funext fun i => (congrArg z.t.p.getVert (eq i).symm).trans (z.root_eq _)
  rw [same]
  exact (BackNet.initial z idx idist incl L).widen le_rfl le

theorem supply (h : FrameRoutes z S L c)
    (f : ι → ℕ) (inj : Function.Injective f) (valid : ∀ i, f i ∈ S.roots)
    (old : S.reserve ⊆ wall) (tail : ∀ i, S.tail (f i) ⊆ wall) :
    BackNet z wall L c (fun i => z.t.p.getVert (f i)) := by
  rcases h with ⟨g,price⟩ | net
  · exact ground g price f inj valid tail L
  have distinct : Function.Injective (fun i => z.t.p.getVert (f i)) :=
    fun i j e => inj (z.t.hp.getVert_injOn (S.valid _ (valid i)) (S.valid _ (valid j)) e)
  have fans : FanNet z S.reserve L c (fun i => z.t.p.getVert (f i)) :=
    FanNet.reindex net (fun i => ⟨f i,valid i⟩)
  exact (fans.back distinct).widen old le_rfl

/-- The row system uses the actual contacts on the opened track.  In
the initial case the current scene already ensures that every involved
tail misses the whole track, including all of the terminal pool. -/
theorem returns (h : FrameRoutes z S L c)
    (sc : Reserve.Scene z.t S m g z.d.length cap w)
    (row : Fin m → Row G F z.d.support.toFinset s L)
    (base : ∀ i, (row i).base = z.t.p.getVert (sc.pos i))
    (kept : ∀ i, (row i).C ∪ (row i).J ⊆ Count.area sc.A sc.W (sc.label i))
    (apart : Pairwise fun i j => Disjoint (row i).J (row j).J)
    {pool : Finset V} (onP : pool ⊆ z.P)
    (price : L^5 * c ≤ τ F) (pos : 1 ≤ L) : BackReturns row pool := by
  have eq : (fun i => (row i).base) = (fun i => z.t.p.getVert (sc.pos i)) := funext base
  rcases h with ⟨g,le⟩ | net
  · let tails := univ.biUnion (fun i : Fin m => S.tail (sc.pos i))
    have paths : BackNet z tails L c (fun i => (row i).base) := by
      rw [eq]
      exact ground g le sc.pos sc.pos_injective sc.roots
        (fun i => subset_biUnion_of_mem (fun j : Fin m => S.tail (sc.pos j)) (mem_univ i)) L
    apply BackNet.returns row paths price _ _ pos
    · intro i
      refine Finset.disjoint_left.mpr ?_
      intro v hv hj
      obtain ⟨j,_,ht⟩ := mem_biUnion.mp hv
      exact disjoint_left.mp (sc.current_tail i j) (kept i hj) ht
    · refine disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr ?_,Disjoint.mono_left onP z.miss.symm⟩
      intro v hv ht
      obtain ⟨j,_,h⟩ := mem_biUnion.mp ht
      exact disjoint_left.mp (sc.tail_off j) h (onP hv)
  · have fans : FanNet z S.reserve L c (fun i => (row i).base) := by
      rw [eq]
      exact FanNet.reindex net (fun i => ⟨sc.pos i,sc.roots i⟩)
    refine FanNet.returns row fans price ?_ apart pool
    intro i
    exact Disjoint.mono_right ((kept i).trans (sc.current i))
      (disjoint_union_right.mp (sc.away i)).1.symm

end FrameRoutes

namespace Proposal

variable {S : Inherit.Frame z.t} {sc : Reserve.Scene z.t S m g z.d.length cap w}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R (Delta ξ β k) T} (H : Proposal z sc B slots choices)

/-- Instantiate the restricted old wall only after sampling. -/
theorem routes (h : FrameRoutes z S (logK k) c)
    (base : ∀ i, (R.row i).base = z.t.p.getVert (sc.pos i)) : H.Routes c := by
  let f := fun i : ↥H.sample => sc.pos i.val
  have eq : (fun i : ↥H.sample => (R.row i.val).base) =
      (fun i : ↥H.sample => z.t.p.getVert (f i)) := funext (fun i => base i.val)
  unfold Routes
  rw [eq]
  exact h.supply f (fun _ _ e => Subtype.ext (sc.pos_injective e)) (fun i => sc.roots i.val)
    subset_union_left (fun i => (subset_biUnion_of_mem (fun j : Fin m => S.tail (sc.pos j)) i.property).trans subset_union_right)

theorem Delivery.routes {H : Proposal z sc B slots choices}
    (D : H.Delivery c c') : FrameRoutes z D.frame (logK k) c := Or.inr D.fans

end Proposal

end LargeTransversals.Upper.Search

end
