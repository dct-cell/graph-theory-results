module

public import LPTLCT.Upper.Wiring.Realization
public import LPTLCT.Upper.Search.InheritReplay

@[expose] public section

section

noncomputable section

/-!
# Data of a fixed choice of ancestral connections

The index of an area or band refers to the slot occupied by the parent.
The index in a parent letter refers to its child. The wiring permutation
relates these two indices within a role and one layer.
-/

namespace LargeTransversals.Upper.Cube.Replay

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Restore
open Search.Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {j t : ℕ}

/-- The physical information required for replay, before any choice of
top markers to resolve. The most recent parent layer has index zero. -/
structure Data (z : Arms G F X σ a) (lo hi : Index j t → ℕ)
    (π : Wiring.Step j t) (r : Rank t) (fr : Frame z.t) (E : Finset V) (cap : ℕ) where
  arm : Fin (2*t) → Fin a.q
  arm_pos : z.rootPos ∘ arm = Wiring.pos lo r
  order : StrictMono (fun k => z.d.tail.support.idxOf (z.links.link (arm k)).x)
  arm_cover : ∀ k, ∀ x ∈ (z.links.link (arm k)).verts, x ∉ z.P →
    x ∉ z.d.support.toFinset →
    x ∈ region fr E ∨ (j = 0 ∧ x ∈ fr.tail (Wiring.pos lo r k))
  band : Fin j → Bool → Fin t → Inherit.Band
  area : Fin j → Bool → Fin t → Finset V
  aligned : ∀ l b i, (band l b i).Directed (decide (j ≤ l.val+1))
  slot : ∀ l b i, (lo (.slot l b i), hi (.slot l b i)) =
    if l.val + 1 < j then ((band l b i).port, (band l b i).root)
    else ((band l b i).root, (band l b i).port)
  bound : ∀ l b i, (band l b i).hi ≤ z.t.p.length
  fixed : ∀ l b i, band l b i ∈ fr.anchors
  held : ∀ l b i, (band l b i).span z.t ⊆ area l b i
  clean : ∀ l b i, area l b i ⊆ region fr E
  away : ∀ l b i, Disjoint (area l b i) z.d.support.toFinset
  separate : ∀ l b i k c n, (l,b,i) ≠ (k,c,n) → Disjoint (area l b i) (area k c n)
  stop : ∀ l b i k c n, l ≤ k →
    z.t.p.getVert (hi (childIndex l b i)) ∉ area k c n
  history : ∀ l b i, ∃ W,
    Registered z.t (band l b (π l b i)) (area l b (π l b i)) (hi (childIndex l b i)) cap W ∧
    ∀ k, ∀ x ∈ (z.links.link (arm k)).verts, Sum.inl x ∉ W.exterior

namespace Data

variable {z : Arms G F X σ a} {lo hi : Index j t → ℕ} {π : Wiring.Step j t}
    {r : Rank t} {fr : Frame z.t} {E : Finset V} {cap : ℕ}
    (h : Data z lo hi π r fr E cap)

def selected : Finset Inherit.Band :=
  univ.image fun p : Fin j × Bool × Fin t => h.band p.1 p.2.1 p.2.2

theorem mem_selected (l : Fin j) (b : Bool) (i : Fin t) : h.band l b i ∈ h.selected :=
  mem_image.mpr ⟨(l,b,i),mem_univ _,rfl⟩

theorem on_selected {B : Inherit.Band} (m : B ∈ h.selected) :
    ∃ l b i, B = h.band l b i := by
  obtain ⟨⟨l,b,i⟩,_,e⟩ := mem_image.mp m
  exact ⟨l,b,i,e.symm⟩

theorem sites :
    Selected z.t fr E (h.selected.biUnion Inherit.Band.cuts) h.selected := by
  constructor
  · intro B m
    obtain ⟨l,b,i,rfl⟩ := h.on_selected m
    exact h.fixed l b i
  · intro B m
    obtain ⟨l,b,i,rfl⟩ := h.on_selected m
    exact h.bound l b i
  · intro B m
    exact subset_biUnion_of_mem _ m
  · intro B m
    obtain ⟨l,b,i,rfl⟩ := h.on_selected m
    exact (h.held l b i).trans (h.clean l b i)
  · intro B m
    obtain ⟨l,b,i,rfl⟩ := h.on_selected m
    exact ⟨_,h.aligned l b i⟩

include h in
theorem slot_mem (l : Fin j) (b : Bool) (i : Fin t) :
    z.t.p.getVert (lo (.slot l b i)) ∈ region fr E ∧
      z.t.p.getVert (hi (.slot l b i)) ∈ region fr E := by
  have m := h.mem_selected l b i
  have u := h.slot l b i
  have root := h.sites.covers m (i := (h.band l b i).root)
    ⟨min_le_left _ _,le_max_left _ _⟩
  have port := h.sites.covers m (i := (h.band l b i).port)
    ⟨min_le_right _ _,le_max_right _ _⟩
  split at u
  · obtain ⟨e,f⟩ := Prod.mk.inj u
    rwa [e,f,and_iff_right port]
  · obtain ⟨e,f⟩ := Prod.mk.inj u
    rwa [e,f,and_iff_right root]

theorem outside {u : V ⊕ ℕ} {p : (Over G).Walk u u} {cs : List Cut}
    (real : Provisional z h.arm cs (Wiring.base j) p)
    (x : V) (off : x ∉ z.P) (mem : .inl x ∈ p.support) :
    x ∈ z.d.support ∨ x ∈ region fr E ∨ (j = 0 ∧ ∃ k, x ∈ fr.tail (Wiring.pos lo r k)) := by
  rcases real.outside x off mem with on | ⟨k,hk⟩
  · exact Or.inl on
  by_cases hd : x ∈ z.d.support.toFinset
  · exact Or.inl (List.mem_toFinset.mp hd)
  exact Or.inr ((h.arm_cover _ _ hk off hd).imp_right fun ⟨eq,ht⟩ => ⟨eq,k,ht⟩)

end Data

end LargeTransversals.Upper.Cube.Replay

end

end

section

noncomputable section

/-!
# Which old incidences the provisional cuts preserve

Only the two ends of each current cut must avoid the protected part
of the older reservation. A later gap may remove a whole old slot.
It cannot remove an issuing interval because its own port survives.
-/

namespace LargeTransversals.Upper.Cube.Replay

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Restore Search.Wiring

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {σ j t : ℕ}

structure Fit (T : Track G P σ) (fr : Frame T) (E : Finset V)
    (O : Order j t) (lo hi : Index j t → ℕ) : Prop where
  gates : ∀ b i, T.p.getVert (lo (.gate b i)) ∉ region fr E ∧
    T.p.getVert (hi (.gate b i)) ∉ region fr E
  gaps : ∀ i, O.has i = true → T.p.getVert (lo (.gap i)) ∉ region fr E ∧
    T.p.getVert (hi (.gap i)) ∉ region fr E

namespace Data

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X σ a} {O : Order j t} {lo hi : Index j t → ℕ}
    {w : Index j t → ℕ × ℕ} {π : Wiring.Step j t}
    {r : Rank t} {fr : Frame z.t} {E : Finset V} {cap : ℕ}
    (h : Data z lo hi π r fr E cap)
    {l : Fin j} {b : Bool} {i : Fin t}

theorem ends (l : Fin j) (b : Bool) (i : Fin t) :
    (lo (.slot l b i) = (h.band l b i).root ∧ hi (.slot l b i) = (h.band l b i).port) ∨
    (lo (.slot l b i) = (h.band l b i).port ∧ hi (.slot l b i) = (h.band l b i).root) := by
  have e := h.slot l b i
  split at e
  · exact Or.inr (Prod.mk.inj e)
  · exact Or.inl (Prod.mk.inj e)

theorem at_port (l : Fin j) (b : Bool) (i : Fin t) :
    slotPort lo hi l b i = (h.band l b i).port := by
  have e := h.slot l b i
  unfold slotPort
  split at e <;> simp_all only [Prod.mk.injEq,↓reduceIte]

theorem inside (l : Fin j) (b : Bool) (i : Fin t) :
    z.t.p.getVert (lo (.slot l b i)) ∈ h.area l b i ∧
    z.t.p.getVert (hi (.slot l b i)) ∈ h.area l b i := by
  have mem : ∀ x ∈ (h.band l b i).cuts, z.t.p.getVert x ∈ h.area l b i := by
    intro x hx
    have bounds := mem_Icc.mp ((h.aligned l b i).cuts hx)
    exact h.held l b i (z.t.mem_span.mpr ⟨_,bounds.1,bounds.2,rfl⟩)
  rcases h.ends l b i with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e,f] <;>
    exact ⟨mem _ (by simp [Band.cuts]),mem _ (by simp [Band.cuts])⟩

theorem foreign (fit : Fit z.t fr E O lo hi) {u : Index j t}
    (hu : u ∈ O.line) (ne : u ≠ .slot l b i) :
    z.t.p.getVert (lo u) ∉ h.area l b i ∧ z.t.p.getVert (hi u) ∉ h.area l b i := by
  have clean := h.clean l b i
  cases u with
  | gate c n => exact ⟨fun m => (fit.gates c n).1 (clean m),fun m => (fit.gates c n).2 (clean m)⟩
  | gap n =>
    have out := fit.gaps n ((O.mem _).mp hu)
    exact ⟨fun m => out.1 (clean m),fun m => out.2 (clean m)⟩
  | slot k c n =>
    have diff : (k,c,n) ≠ (l,b,i) := by
      intro eq
      obtain ⟨rfl,e⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ne rfl
    have ds := Finset.disjoint_left.mp (h.separate k c n l b i diff)
    exact ⟨ds (h.inside k c n).1,ds (h.inside k c n).2⟩

theorem protected_slot (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    {x : ℕ} (mem : z.t.p.getVert x ∈ h.area l b i)
    (off : x ∉ (h.band l b i).points) :
    ∀ e, ¬ port (cuts O lo hi w) e x := by
  intro e p
  obtain ⟨u,hu,hx⟩ := (wired.ports e x).mp p
  by_cases eq : u = .slot l b i
  · subst u
    apply off
    apply (h.aligned l b i).inside
    have ends := h.ends l b i
    unfold Between
    omega
  · obtain ⟨left,right⟩ := h.foreign fit hu eq
    rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact left mem
    · exact right mem

theorem trim_keep (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    {x k : ℕ} (hx : Between (h.band l b i).port (h.band l b i).last x)
    (hk : Cross (h.band l b i).port x k) : keep (cuts O lo hi w) k := by
  have dir := h.aligned l b i
  have low := dir.trim_range hx hk
  have ends := h.ends l b i
  rw [wired.keep]
  intro u hu
  by_cases eq : u = .slot l b i
  · subst u
    have avoid := dir.no_trim hx hk
    unfold Cross at avoid
    omega
  have alive : alive (cuts O lo hi w) (h.band l b i).port := by
    have occ : Index.slot l b i ∈ O.line := (O.mem _).mpr trivial
    rcases ends with ⟨_,e⟩ | ⟨e,_⟩
    · rw [← e]
      exact wired.layout.alive_port (cuts_right (lo := lo) (hi := hi) (w := w) occ rfl)
    · rw [← e]
      exact wired.layout.alive_port (cuts_left (lo := lo) (hi := hi) (w := w) occ rfl)
  have stays := (wired.alive _).mp alive u hu
  have hp := mem_Icc.mp (dir.cuts (show (h.band l b i).port ∈ (h.band l b i).cuts
    from by simp [Band.cuts]))
  have out (y : ℕ) (hy : z.t.p.getVert y ∉ h.area l b i) :
      y < (h.band l b i).lo ∨ (h.band l b i).hi < y := by
    by_contra! mid
    exact hy (h.held l b i (z.t.mem_span.mpr ⟨y,mid.1,mid.2,rfl⟩))
  have m := h.foreign fit hu eq
  have left := out _ m.1
  have right := out _ m.2
  omega

end Data

end LargeTransversals.Upper.Cube.Replay

end

end

section

noncomputable section

/-! # Ordering the parental resolutions from the newest layer to the oldest -/

namespace LargeTransversals.Upper.Cube.Replay

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Restore Search.Wiring

abbrev Key (j t : ℕ) := Fin j × Bool × Fin t

def keys (j t : ℕ) : List (Key j t) :=
  (univ : Finset (Key j t)).toList.mergeSort (fun x y => decide (x.1 ≤ y.1))

variable {j t : ℕ}

theorem mem_keys (x : Key j t) : x ∈ keys j t :=
  List.mem_mergeSort.mpr (mem_toList.mpr (mem_univ _))

theorem keys_ordered (j t : ℕ) :
    (keys j t).Pairwise (fun x y => x ≠ y ∧ x.1 ≤ y.1) := by
  have unique : (keys j t).Pairwise (· ≠ ·) := List.nodup_mergeSort.mpr (nodup_toList _)
  apply unique.and
  have sorted := List.pairwise_mergeSort (le := fun x y : Key j t => decide (x.1 ≤ y.1))
    (fun _ _ _ e f => decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f)))
    (fun x y => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (univ : Finset (Key j t)).toList
  exact sorted.imp fun h => of_decide_eq_true h

theorem keys_length (j : ℕ) (small : t ≤ 3) : (keys j t).length ≤ 6*j := by
  rw [keys,List.length_mergeSort,length_toList,card_univ]
  simp only [Key,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact (Nat.mul_le_mul_left j (Nat.mul_le_mul_left 2 small)).trans_eq (by ring)

namespace Data

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {O : Order j t} {lo hi : Index j t → ℕ}
    {w : Index j t → ℕ × ℕ} {π : Wiring.Step j t}
    {r : Rank t} {fr : Frame z.t} {E : Finset V} {cap : ℕ}
    (h : Data z lo hi π r fr E cap)

/-- Each task is indexed by its issuing child. -/
def work (l : Fin j) (b : Bool) (i : Fin t) :
    Work (z.t.p.map (embed G)) := (h.history l b i).choose

theorem registered (l : Fin j) (b : Bool) (i : Fin t) :
    Registered z.t (h.band l b (π l b i)) (h.area l b (π l b i)) (hi (childIndex l b i))
      cap (h.work l b i) := (h.history l b i).choose_spec.1

theorem off_link (l : Fin j) (b : Bool) (i : Fin t) :
    ∀ k, ∀ x ∈ (z.links.link (h.arm k)).verts, Sum.inl x ∉ (h.work l b i).exterior :=
  (h.history l b i).choose_spec.2

def job (x : Key j t) : Batch.Job z.t :=
  (parentLetter x.1.val x.2.1 x.2.2 + 1, h.work x.1 x.2.1 x.2.2)

def jobs : Batch z.t := (keys j t).map h.job

theorem job_mem (x : Key j t) : h.job x ∈ h.jobs :=
  List.mem_map_of_mem (mem_keys x)

theorem mem_job {u : Batch.Job z.t} (m : u ∈ h.jobs) : ∃ x, u = h.job x := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact ⟨x,rfl⟩

theorem length (ht : t ≤ 3) : h.jobs.length ≤ 6*j := by
  rw [jobs,List.length_map]
  exact keys_length j ht

theorem bill (ht : t ≤ 3) : (h.jobs.map (Batch.cost z.t)).sum ≤ 6*j*cap := by
  refine (GateUse.loss_le z.t h.jobs ?_).trans (Nat.mul_le_mul_right _ (h.length ht))
  intro u hu
  obtain ⟨⟨l,b,i⟩,rfl⟩ := h.mem_job hu
  exact (h.registered l b i).short

theorem apart_jobs (ht : t ≤ 3) : h.jobs.Pairwise (Batch.Apart z.t) := by
  rw [jobs,List.pairwise_map]
  refine (keys_ordered j t).imp ?_
  rintro ⟨l,b,i⟩ ⟨k,c,n⟩ ⟨ne,le⟩
  change (l,b,i) ≠ (k,c,n) at ne
  have diff : (l,b,π l b i) ≠ (k,c,π k c n) := by
    intro e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    obtain ⟨rfl,e⟩ := Prod.mk.inj e
    obtain rfl := (π l b).injective e
    exact ne rfl
  have dis := Finset.disjoint_left.mp (h.separate _ _ _ _ _ _ diff)
  have left := h.registered l b i
  have right := h.registered k c n
  constructor
  · intro e
    have letter : parentLetter l.val b i = parentLetter k.val c n := Nat.succ.inj e
    obtain ⟨e₁,e₂,e₃⟩ := (parent_eq_iff ht).mp letter
    exact ne (Prod.ext (Fin.ext e₁) (Prod.ext e₂ e₃))
  · apply Finset.disjoint_left.mpr
    intro v lv rv
    obtain ⟨x,hx,_,rfl⟩ := left.exterior v lv
    obtain ⟨y,hy,_,e⟩ := right.exterior _ rv
    exact dis hx ((Sum.inl.inj e).symm ▸ hy)
  · intro x active old
    have here := (right.rail x old).2
    rcases active with now | stop
    · exact dis (left.rail x now).2 here
    · have eq := stop.trans left.stop
      exact h.stop l b i k c (π k c n) le (eq ▸ here)

end Data

end LargeTransversals.Upper.Cube.Replay

end

end

section

noncomputable section

/-!
# Recovering the old transmission histories after the current test

An intact issuing interval is needed throughout. For an ordinary slot
it is enough that both incidences at each surviving position are sound.
-/

namespace LargeTransversals.Upper.Cube.Replay.Data

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Restore Search.Wiring

variable {j t : ℕ} {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {O : Order j t} {lo hi : Index j t → ℕ}
    {w : Index j t → ℕ × ℕ} {π : Wiring.Step j t}
    {r : Rank t} {fr : Frame z.t} {E : Finset V} {cap : ℕ}
    (h : Data z lo hi π r fr E cap)
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v} {spent : ℕ}

theorem provide (ht : 0 < t) (wired : WiredSites O lo hi z.t.p.length w r) :
    ∃ (u : V ⊕ ℕ) (p : (Over G).Walk u u),
      Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p :=
  Splice.even_provision z h.arm _ _ wired.layout
    (h.arm_pos.symm ▸ wired.exposed) (by omega) (by omega) h.order

theorem ready (ht : t ≤ 3) (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    (parents : ParentPorts (cuts O lo hi w) lo hi π)
    (real : Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p)
    (after : AfterAt 6 z.t fr E h.selected p q spent)
    (l : Fin j) (b : Bool) (i : Fin t) : Batch.Ready z.t q (h.job (l,b,i)) := by
  have reg := h.registered l b i
  have pin (x : ℕ) (mem : port (cuts O lo hi w) (parentLetter l.val b i) x) :
      s((z.t.p.map (embed G)).getVert x,.inr (parentLetter l.val b i + 1)) ∈ q.edges := by
    rw [Walk.getVert_map,embed_apply]
    exact after.retained _ (Nat.lt_succ_of_le (parent_ge l.val b i)) _
      (real.ordinary _ (parent_lt ht l.isLt b i) _ mem) (Sym2.mem_iff.mpr (.inr rfl))
  refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,_,eq⟩ := reg.exterior y hy
    exact ⟨x,eq⟩
  · intro y hy
    obtain ⟨x,_,off,eq⟩ := reg.exterior y hy
    exact outside_of_real ⟨x,off,eq⟩
  · apply pin
    exact (parents l b i _).mpr (Or.inr (reg.port.trans (h.at_port l b (π l b i)).symm))
  · apply pin
    exact (parents l b i _).mpr (Or.inl reg.stop)
  · intro x hx k low up
    have cross : Cross (h.band l b (π l b i)).port x k := by
      rw [← reg.port]
      exact ⟨low,up⟩
    have start := reg.start x hx
    have trim := (h.aligned l b (π l b i)).trim_range start cross
    rw [rail_edge_eq]
    exact after.keep _ (h.mem_selected _ _ _) _ trim.1 trim.2
      (real.rails k (trim.2.trans_le (h.bound _ _ _)) (h.trim_keep fit wired start cross))
  · intro m x rng
    have lim := in_range_le rng
    have used := (reg.rail x (Or.inr ⟨m,rng⟩)).2
    exact after.sound x lim (h.clean _ _ _ used) (real.sound x lim
      (h.protected_slot fit wired used (reg.slots m x rng)))
  · apply Finset.disjoint_left.mpr
    intro y hy used
    obtain ⟨x,hx,nx,rfl⟩ := reg.exterior y hy
    have old := after.clear x (h.clean _ _ _ hx) nx (List.mem_toFinset.mp used)
    rcases real.outside x nx old with hd | ⟨k,hk⟩
    · exact Finset.disjoint_left.mp (h.away _ _ _) hx (List.mem_toFinset.mpr hd)
    · exact h.off_link l b i k x hk hy

theorem remaining {has : Fin t → Bool} (ht : t ≤ 3)
    (markers : MarkerTypes (cuts O lo hi w) j has)
    (real : Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p)
    (after : AfterAt 6 z.t fr E h.selected p q spent)
    (m : ℕ) (hm : .inr m ∈ q.support) : m = 0 ∨ ∃ e ∈ h.jobs, m = e.1 := by
  rcases after.markers m hm with zero | ⟨big,old⟩
  · exact .inl zero
  rcases real.markers m old with zero | ⟨e,under,rfl,x,port⟩
  · exact .inl zero
  rcases markers e (port_mem port) under with ⟨b,i,rfl⟩ | ⟨l,b,i,rfl⟩
  · have := free_lt ht has b i
    omega
  · exact .inr ⟨_,h.job_mem (l,b,i),rfl⟩

end LargeTransversals.Upper.Cube.Replay.Data

end

end

section

noncomputable section

/-!
# Excluding a wired circuit after the top markers have been resolved

There are at most six older cables per layer. Order them by increasing
distance in generations from the current test. The directed separation
of their supports allows the recursive restoration to remove all of them.
-/

namespace LargeTransversals.Upper.Cube.Replay.Data

open SimpleGraph Finset Search Search.Splice Search.Inherit Search.Restore Search.Wiring

variable {j t : ℕ} {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {O : Order j t} {lo hi : Index j t → ℕ}
    {w : Index j t → ℕ × ℕ} {π : Wiring.Step j t} {has : Fin t → Bool}
    {r : Rank t} {fr : Frame z.t} {E : Finset V} {cap : ℕ}
    (h : Data z lo hi π r fr E cap)
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v} {spent : ℕ}

theorem exclude (ht : t ≤ 3) (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    (parents : ParentPorts (cuts O lo hi w) lo hi π)
    (markers : MarkerTypes (cuts O lo hi w) j has)
    (real : Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p)
    (after : AfterAt 6 z.t fr E h.selected p q spent)
    (surplus : (z.hi-z.lo) + loss (cuts O lo hi w) + spent + 6*j*cap + σ < z.d.length) :
    False := by
  have valid : Batch.Valid z.t h.jobs q := by
    refine ⟨after.cycle,wired.layout.distinct,after.left,after.right,
      h.remaining ht markers real after,h.apart_jobs ht,?_,?_⟩
    · intro job member
      obtain ⟨⟨l,b,i⟩,rfl⟩ := h.mem_job member
      exact h.ready ht fit wired parents real after l b i
    · have initial := real.gain
      have current := after.cost
      have older := h.bill ht
      omega
  exact Batch.exclude (Work.restore _) valid

/-- The top stage may resolve all six free ends at once or one at a time.
No ancestral job is charged to that stage. -/
theorem exclude_of_top (ht : 0 < t) (ht' : t ≤ 3) (fit : Fit z.t fr E O lo hi)
    (wired : WiredSites O lo hi z.t.p.length w r)
    (parents : ParentPorts (cuts O lo hi w) lo hi π)
    (markers : MarkerTypes (cuts O lo hi w) j has)
    (top : ∀ {u : V ⊕ ℕ} {p : (Over G).Walk u u},
      Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p →
      ∃ (v : V ⊕ ℕ) (q : (Over G).Walk v v), AfterAt 6 z.t fr E h.selected p q spent)
    (surplus : (z.hi-z.lo) + loss (cuts O lo hi w) + spent + 6*j*cap + σ < z.d.length) :
    False := by
  obtain ⟨_,_,real⟩ := h.provide ht wired
  obtain ⟨_,_,after⟩ := top real
  exact h.exclude ht' fit wired parents markers real after surplus

end LargeTransversals.Upper.Cube.Replay.Data

end

end
