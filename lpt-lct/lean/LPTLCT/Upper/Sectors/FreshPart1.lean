module

public import LPTLCT.Upper.Sectors.Joint

@[expose] public section

section

noncomputable section

/-!
# Fresh search in the separated complement

The labels and slots of the queue refer to the search direction. The
exported tables of contacts use physical positions in the opposite direction.
A single label in each group carries the private cuts required by the
stationary partition. These labels are not used in the output.
-/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
  {σ : ℕ} {t : Track G P σ}

variable (q : Joint.Data t) (front : Finset V)

def dummy := q.labels.filter fun i => ∀ j ∈ q.labels, q.group i = q.group j → i ≤ j

def kept := q.labels \ dummy q

def stop := q.stop ∪ front

def extra := ((q.allCuts ∪ front) ∩ P).image t.idx

def cfg : Config t where
  labels := q.labels
  T := q.g
  Z := t.p.length + 1
  D := q.D
  I := q.I
  ban i := if i ∈ dummy q then stop q front else ∅
  stop := stop q front
  block := q.target
  slot := Grid.refined t.p.length q.g (q.fixed ∪ extra q front)

def barriers : Count.Barriers where
  single := q.fixed
  pref := ∅
  walls := Bisect.proj t (cfg q front).ban

/-- Reverse the label and the terminal coordinates to their physical order. -/
def labels := (kept q).image (t.p.length - ·)

def group (y : ℕ) := q.group (t.p.length - y)

def target (x : ℕ) := t.p.length - q.target (t.p.length - x)

def fixed := q.fixed.image (t.p.length - ·)

def lists (n : ℕ) :=
  Bisect.receivers n q.g (q.fixed.card + q.allCuts.card + front.card)

def amount (n : ℕ) :=
  4 * lists q front n + 2 * ((Nat.log 2 n + 1) * (4*n) + n) / q.g

structure Run [Fintype V] where
  valid : q.Valid
  inhabited : q.labels.Nonempty
  sep : q.Separated front
  A : State (cfg q front)
  done : A.Done
  d : ℕ
  lower : q.g / 2 ≤ d
  dd : d < q.g
  small : (Count.boundary A d).card ≤ amount q front (Fintype.card V)

namespace Run

variable [Fintype V] {q : Joint.Data t} {front : Finset V} (r : Run q front)

/-- Ordinary on-track contacts in physical order. Contacts with an
issuing position of the same label are already in the missing starts. -/
def E : Terminal.Table :=
  ((r.A.contacts r.d).filter fun e =>
    e.1 ∈ kept q ∧ e.2 ∉ q.fixed ∧ t.p.getVert e.2 ∉ q.I e.1).image
    fun e => (t.p.length - e.1, t.p.length - e.2)

/-- Physical labels with their exterior contacts. -/
def O : Finset (ℕ × V) :=
  (kept q).biUnion fun i =>
    (Count.off r.A i r.d).image fun v => (t.p.length - i, v)

/-- Cell, recorded region, and share of the frontier in physical order. -/
def cell (y : ℕ) := r.A.cell (t.p.length - y) r.d

def area (y : ℕ) := Count.area r.A q.W (t.p.length - y)

def boundary (y : ℕ) := Count.front r.A (t.p.length - y) r.d

/-- Positions not charged individually, now in the search order. -/
def pool (W : Finset ℕ) :=
  (r.A.contacts r.d).image Prod.snd ∩ (q.fixed ∪ W.image (t.p.length - ·))

def cut (W : Finset ℕ) (y : ℕ) :=
  Count.cut r.A r.d (r.pool W) (t.p.length - y)

end Run
end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-! # The auxiliary row of each group and the two coordinate orders -/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {i j x y : ℕ} {v : V}

theorem mem_dummy : i ∈ dummy q ↔
    i ∈ q.labels ∧ ∀ j ∈ q.labels, q.group i = q.group j → i ≤ j := mem_filter

theorem dummy_sub (q : Joint.Data t) : dummy q ⊆ q.labels := filter_subset _ _

theorem exists_dummy (hi : i ∈ q.labels) : ∃ j ∈ dummy q, q.group j = q.group i := by
  let S := q.labels.filter fun j => q.group j = q.group i
  have m : i ∈ S := mem_filter.mpr ⟨hi,rfl⟩
  obtain ⟨j,hj,le⟩ := S.exists_min_image id ⟨_,m⟩
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact ⟨j,mem_dummy.mpr ⟨a,fun k hk e => le k (mem_filter.mpr ⟨hk,e.symm.trans b⟩)⟩,b⟩

theorem dummy_inj (q : Joint.Data t) : Set.InjOn q.group (dummy q : Set ℕ) := by
  intro i hi j hj e
  exact le_antisymm ((mem_dummy.mp hi).2 j (dummy_sub q hj) e)
    ((mem_dummy.mp hj).2 i (dummy_sub q hi) e.symm)

theorem dummy_card (q : Joint.Data t) : (dummy q).card = q.groups.card := by
  have same : (dummy q).image q.group = q.groups := by
    refine Finset.Subset.antisymm (image_mono _ (dummy_sub q)) ?_
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact mem_image.mpr (exists_dummy hi)
  rw [← same,card_image_of_injOn (dummy_inj q)]

theorem kept_sub (q : Joint.Data t) : kept q ⊆ q.labels := sdiff_subset

theorem kept_card (q : Joint.Data t) : (kept q).card + q.groups.card = q.labels.card := by
  rw [← dummy_card,kept,card_sdiff_add_card_eq_card (dummy_sub q)]

theorem le (valid : q.Valid) (hi : i ∈ q.labels) : i ≤ t.p.length :=
  (valid.window _ hi).1.le.trans (valid.window _ hi).2

theorem mem_labels (valid : q.Valid) :
    y ∈ labels q ↔ y ≤ t.p.length ∧ t.p.length - y ∈ kept q := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := le valid (kept_sub q hi)
    exact ⟨Nat.sub_le _ _,by rw [Nat.sub_sub_self this]; exact hi⟩
  · exact fun ⟨a,b⟩ => mem_image.mpr ⟨_,b,Nat.sub_sub_self a⟩

theorem labels_card (valid : q.Valid) : (labels q).card = (kept q).card := by
  refine card_image_of_injOn ?_
  intro i hi j hj eq
  have := le valid (kept_sub q hi)
  have := le valid (kept_sub q hj)
  change t.p.length - i = t.p.length - j at eq
  omega

theorem labels_add (valid : q.Valid) :
    (labels q).card + q.groups.card = q.labels.card := by
  rw [labels_card valid,kept_card]

theorem label_hit (valid : q.Valid) (hy : y ∈ labels q) : group q y ∈ q.groups :=
  mem_image_of_mem _ (kept_sub q ((mem_labels valid).mp hy).2)

theorem target_mono (q : Joint.Data t) : Monotone (target q) :=
  fun _ _ e => Nat.sub_le_sub_left (Grid.refined_mono _ _ _ (Nat.sub_le_sub_left e _)) _

theorem target_eq {q : Joint.Data t} (_hx : x ≤ t.p.length) (_hy : y ≤ t.p.length) :
    target q x = target q y ↔ q.target (t.p.length - x) = q.target (t.p.length - y) := by
  have lx : q.target (t.p.length-x) ≤ t.p.length :=
    (Grid.refined_le _ _ _ _).trans (Nat.sub_le _ _)
  have ly : q.target (t.p.length-y) ≤ t.p.length :=
    (Grid.refined_le _ _ _ _).trans (Nat.sub_le _ _)
  unfold target
  omega

theorem stop_eq (q : Joint.Data t) (front : Finset V) :
    stop q front ∪ q.D = q.S₁ front := by
  ext u
  simp only [stop,Joint.Data.stop,Joint.Data.S₁,Joint.Data.S₀,Joint.Data.H,mem_union]
  tauto

theorem stop_card (q : Joint.Data t) (front : Finset V) :
    (stop q front).card ≤ q.wall.card + q.fixed.card + q.allCuts.card + front.card := by
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _)) _)

theorem active (A : State (cfg q front)) : A.active = q.labels := by
  apply filter_eq_self.mpr
  intro i _
  have sub : A.coords i ⊆ Iic t.p.length := filter_subset _ _
  apply card_image_le.trans
  exact (card_le_card sub).trans (by rw [Nat.card_Iic]; exact le_rfl)

theorem ban_sub (i : ℕ) : (cfg q front).ban i ⊆ stop q front := by
  change (if i ∈ dummy q then stop q front else ∅) ⊆ stop q front
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem ban_kept (hi : i ∈ kept q) : (cfg q front).ban i = ∅ :=
  ite_eq_right (mem_sdiff.mp hi).2

theorem ban_dummy (hi : i ∈ dummy q) : (cfg q front).ban i = stop q front := ite_eq_left hi

theorem mem_extra :
    x ∈ extra q front ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ q.allCuts ∪ front :=
  Bisect.mem_proj (cut := fun _ : ℕ => q.allCuts ∪ front) (g := 0)

theorem extra_card (q : Joint.Data t) (front : Finset V) :
    (extra q front).card ≤ q.allCuts.card + front.card :=
  card_image_le.trans ((card_le_card inter_subset_left).trans (card_union_le _ _))

theorem mem_wall : x ∈ (barriers q front).walls i ↔
    x ≤ t.p.length ∧ t.p.getVert x ∈ (cfg q front).ban i := Bisect.mem_proj

theorem pin_stop (hx : x ∈ q.fixed) : t.p.getVert x ∈ stop q front :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)))

theorem extra_stop (hx : x ∈ extra q front) : t.p.getVert x ∈ stop q front := by
  rcases mem_union.mp (mem_extra.mp hx).2 with a | b
  · exact mem_union_left _ (mem_union_right _ a)
  · exact mem_union_right _ b

theorem setup (valid : q.Valid) (front : Finset V) : Setup (cfg q front) where
  inside i _ := t.span_subset (i+1) (q.last i)
  unique i hi j hj v hi' hj' := by
    obtain ⟨_,a,b⟩ := (t.mem_span_iff (valid.window i hi).2).mp hi'
    obtain ⟨_,c,d⟩ := (t.mem_span_iff (valid.window j hj).2).mp hj'
    rcases lt_trichotomy i j with lt | e | gt
    · have := valid.disjoint i hi j hj lt
      omega
    · exact e
    · have := valid.disjoint j hj i hi gt
      omega
  free i _ v hv hs :=
    ⟨Finset.disjoint_left.mp valid.miss (t.span_subset (i+1) (q.last i) hv),
      fun e => hs (ban_sub i e)⟩

end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-! # The stationary targets of the separated search -/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {i x y z : ℕ}

theorem slot_target (same : (cfg q front).slot x = (cfg q front).slot y) :
    q.target x = q.target y := by
  have f {a b : ℕ} (lt : a < b) (e : (cfg q front).slot a = (cfg q front).slot b) :
      q.target a = q.target b :=
    Grid.refined_same lt.le (Grid.refined_parts e).1
      (fun _ hc p r => Grid.refined_clear e lt p r (mem_union_left _ hc))
  rcases lt_trichotomy x y with lt | eq | gt
  · exact f lt same
  · rw [eq]
  · exact (f gt same.symm).symm

theorem slot_clear (same : (cfg q front).slot x = (cfg q front).slot y)
    (lt : x < y) (a : x ≤ z) (b : z ≤ y) : z ∉ extra q front :=
  fun h => Grid.refined_clear same lt a b (mem_union_right _ h)

theorem stop_stable (valid : q.Valid) (hx : x ≤ t.p.length) (hy : y ≤ t.p.length)
    (same : (cfg q front).slot x = (cfg q front).slot y)
    (atx : t.p.getVert x ∈ stop q front) : t.p.getVert y ∈ stop q front := by
  by_cases inH : t.p.getVert x ∈ q.H
  · have m := valid.stable hx hy (slot_target same) inH
    exact mem_union_left _ (mem_union_left _ ((mem_union.mp m).resolve_right
      (Finset.disjoint_left.mp valid.miss (t.mem y))))
  have e : t.p.getVert x ∈ q.allCuts ∪ front := by
    rcases mem_union.mp atx with a | b
    · exact mem_union_left _ ((mem_union.mp a).resolve_left (fun m => inH (mem_union_left _ m)))
    · exact mem_union_right _ b
  have eq := Grid.refined_single (mem_union_right q.fixed (mem_extra.mpr ⟨hx,e⟩)) same
  exact eq ▸ atx

theorem regular (valid : q.Valid) (hx : (cfg q front).Regular x) (hy : y ≤ t.p.length)
    (same : (cfg q front).slot x = (cfg q front).slot y) :
    (cfg q front).Regular y := by
  refine ⟨hy,fun e => hx.2.1 (stop_stable valid hy hx.1 same.symm e),?_⟩
  intro bad
  obtain ⟨i,hi,m⟩ := Config.mem_starts.mp bad
  have src := valid.window_block hi (slot_target same.symm) ((valid.at_issuer hi hy).mp m)
  exact hx.2.2 (Config.mem_starts.mpr ⟨_,hi,(valid.at_issuer hi hx.1).mpr src⟩)

theorem split_at (hx : (cfg q front).Regular x) (lt : x < z) (same : q.target x = q.target z)
    (ne : (cfg q front).slot x ≠ (cfg q front).slot z) :
    ∃ c ∈ extra q front, x < c ∧ c ≤ z := by
  by_contra! missing
  apply ne
  apply Grid.refined_same lt.le (Grid.refined_parts same).1
  intro c hc l r
  rcases mem_union.mp hc with a | a
  · exact Grid.refined_clear same lt l r a
  · rcases l.eq_or_lt with rfl | strict
    · exact hx.2.1 (extra_stop a)
    · exact (missing c a strict).not_ge r

theorem covers_extra (hd : i ∈ dummy q) :
    extra q front ⊆ (barriers q front).walls i := by
  intro c hc
  rw [mem_wall,ban_dummy hd]
  exact ⟨(mem_extra.mp hc).1,extra_stop hc⟩

theorem terrain (valid : q.Valid) (hY : q.labels.Nonempty) (front : Finset V) :
    Terrain (cfg q front) (barriers q front) q.W q.g where
  toSetup := setup valid front
  bounds _ hi := valid.window _ hi
  start_eq _ _ := rfl
  short _ _ _ _ eq := Grid.refined_width valid.pos eq
  convex := Grid.refined_convex _ _ _
  slot x y z hx hz same xy yz := by
    have e : (cfg q front).slot x = (cfg q front).slot y :=
      Grid.refined_convex _ _ _ x y z xy yz hz.1 same
    exact ⟨regular valid hx (yz.trans hz.1) e,e,slot_target e⟩
  own _ hi _ _ _ _ eq := valid.window_block hi eq
  ban _ _ _ hx := (mem_wall.mp hx).2
  stop _ _ _ hx := ban_sub _ (mem_wall.mp hx).2
  outside _ _ := notMem_empty _
  split _ _ hx _ lt same ne := by
    obtain ⟨_,hi⟩ := hY
    obtain ⟨i,hd,_⟩ := exists_dummy hi
    obtain ⟨c,hc,a,b⟩ := split_at hx lt same ne
    exact ⟨c,mem_biUnion.mpr ⟨i,dummy_sub q hd,covers_extra hd hc⟩,a,b⟩

theorem core (valid : q.Valid) (hY : q.labels.Nonempty) (front : Finset V) :
    Count.Core (cfg q front) (barriers q front) q.W q.g where
  toTerrain := terrain valid hY front
  forward _ _ := Nat.lt_succ_self _
  separation _ hi _ hj lt := valid.disjoint _ hi _ hj lt
  prefixStop i hi x a b := by
    have xi : x = i := le_antisymm (Nat.le_of_lt_succ b) a
    subst x
    exact pin_stop (valid.pin hi).1

theorem reservations (valid : q.Valid) (front : Finset V) :
    Reservations (cfg q front) (barriers q front) q.W ∅
      (cfg q front).ban (stop q front) q.fixed where
  miss := valid.miss
  old _ mem _ := mem
  obstacle _ _ _ mem _ := ban_sub _ mem
  forbidden _ _ _ mem _ := mem
  wall _ _ _ bd mem := mem_wall.mpr ⟨bd,mem⟩
  fixed_stop _ mem _ := pin_stop mem
  single _ mem _ _ _ e := Grid.refined_single mem e
  prefix_stop _ bad := False.elim (notMem_empty _ bad)
  prefix_ban _ bad := False.elim (notMem_empty _ bad)
  prefix_block _ bad := False.elim (notMem_empty _ bad)
  prefix_unique _ bad := False.elim (notMem_empty _ bad)

namespace Run
variable [Fintype V] (r : Run q front)
include r

theorem terrain : Terrain (cfg q front) (barriers q front) q.W q.g :=
  Fresh.terrain r.valid r.inhabited _

theorem core : Count.Core (cfg q front) (barriers q front) q.W q.g :=
  Fresh.core r.valid r.inhabited _

theorem reservations :
    Reservations (cfg q front) (barriers q front) q.W ∅
      (cfg q front).ban (stop q front) q.fixed :=
  Fresh.reservations r.valid _

theorem active : r.A.active = q.labels := Fresh.active r.A

end Run
end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-! # Real contact tables in the physical orientation -/

namespace LargeTransversals.Upper.Cube.Fresh.Run
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {i x y : ℕ} {v : V} (r : Run q front)

theorem mem_E :
    (y,x) ∈ r.E ↔ y ∈ labels q ∧ x ≤ t.p.length ∧ t.p.length-x ∉ q.fixed ∧
      t.p.getVert (t.p.length-x) ∉ q.I (t.p.length-y) ∧
      r.A.Contact (t.p.length-y) r.d (t.p.length-x) := by
  constructor
  · intro h
    obtain ⟨⟨i,a⟩,ha,e⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := Prod.mk.inj e
    subst y x
    obtain ⟨hc,k,f,m⟩ := mem_filter.mp ha
    have c := (State.mem_contacts.mp hc).2
    have li := Fresh.le r.valid (kept_sub q k)
    refine ⟨mem_image_of_mem _ k,Nat.sub_le _ _,?_⟩
    simp only [Nat.sub_sub_self c.1,Nat.sub_sub_self li]
    exact ⟨f,m,c⟩
  · rintro ⟨l,hx,hf,hm,h⟩
    obtain ⟨hy,k⟩ := (mem_labels r.valid).mp l
    exact mem_image.mpr ⟨(t.p.length-y,t.p.length-x),mem_filter.mpr
      ⟨State.mem_contacts.mpr ⟨by rw [r.active]; exact kept_sub q k,h⟩,k,hf,hm⟩,
      Prod.ext (Nat.sub_sub_self hy) (Nat.sub_sub_self hx)⟩

theorem mem_O :
    (y,v) ∈ r.O ↔ y ∈ labels q ∧ v ∈ Count.off r.A (t.p.length-y) r.d := by
  constructor
  · intro h
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,e⟩ := mem_image.mp hv
    obtain ⟨hy,hv⟩ := Prod.mk.inj e
    subst y v
    exact ⟨mem_image_of_mem _ hi,by rw [Nat.sub_sub_self (Fresh.le r.valid (kept_sub q hi))]; exact hu⟩
  · rintro ⟨hy,hv⟩
    obtain ⟨a,b⟩ := (mem_labels r.valid).mp hy
    exact mem_biUnion.mpr ⟨_,b,mem_image.mpr ⟨v,hv,Prod.ext (Nat.sub_sub_self a) rfl⟩⟩

theorem E_labels : Terminal.labels r.E ⊆ labels q := by
  intro i hi
  obtain ⟨⟨y,x⟩,h,rfl⟩ := mem_image.mp hi
  exact (r.mem_E.mp h).1

theorem E_hit (e : ℕ × ℕ) (he : e ∈ r.E) : group q e.1 ∈ q.groups :=
  label_hit r.valid (r.E_labels (mem_image_of_mem _ he))

theorem bound (e : ℕ × ℕ) (he : e ∈ r.E) : e.2 ≤ t.p.length :=
  (r.mem_E.mp he).2.1

theorem E_labels_card : (Terminal.labels r.E).card ≤ q.labels.card :=
  (card_le_card r.E_labels).trans (card_image_le.trans (card_le_card (kept_sub q)))

theorem E_targets :
    (Terminal.targets r.E (target q)).card ≤ Bisect.receivers t.p.length q.g q.fixed.card := by
  have sub : Terminal.targets r.E (target q) ⊆
      ((Iic t.p.length).image q.target).image (t.p.length - ·) := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (mem_image_of_mem _ (mem_Iic.mpr (Nat.sub_le _ x)))
  exact (card_le_card sub).trans (card_image_le.trans (Grid.refined_total _ _ _))

theorem O_labels : r.O.image Prod.fst ⊆ labels q := by
  intro i hi
  obtain ⟨⟨y,v⟩,h,rfl⟩ := mem_image.mp hi
  exact (r.mem_O.mp h).1

theorem O_hit (e : ℕ × V) (he : e ∈ r.O) : group q e.1 ∈ q.groups :=
  label_hit r.valid (r.O_labels (mem_image_of_mem _ he))

theorem O_points : r.O.image Prod.snd ⊆ stop q front := by
  intro v hv
  obtain ⟨⟨y,w⟩,h,rfl⟩ := mem_image.mp hv
  exact (Count.mem_off.mp (r.mem_O.mp h).2).1

theorem cell_area (y : ℕ) : r.cell y ⊆ r.area y :=
  r.core.cell_subset r.done.toRecorded _ _

theorem apart (hy : y ∈ labels q) (hx : x ∈ labels q) (ne : y ≠ x) :
    Disjoint (r.area y) (r.area x) := by
  obtain ⟨a,b⟩ := (mem_labels r.valid).mp hy
  obtain ⟨c,d⟩ := (mem_labels r.valid).mp hx
  exact r.core.separate r.done.toRecorded (kept_sub q b) (kept_sub q d) (by omega)

end LargeTransversals.Upper.Cube.Fresh.Run

end

end

section

noncomputable section

/-!
# A unique label in each surviving component

The separation input applies to paths in the complement of the first
frontier. The predecessor tree of an accepted position, and the last
step of every pending arrival, remain entirely in that complement.
-/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {A : State (cfg q front)} {i j x y z s r : ℕ}
    {u v w : V}

def Reach (q : Joint.Data t) (front : Finset V) (i : ℕ) (v : V) : Prop :=
  i ∈ q.labels ∧ ∃ a ∈ q.I i, ∃ p : G.Walk a v, Disjoint p.support.toFinset (q.S₁ front)

namespace Reach

theorem free (h : Reach q front i v) : v ∉ q.S₁ front := by
  obtain ⟨_,_,_,p,hp⟩ := h
  exact Finset.disjoint_left.mp hp (List.mem_toFinset.mpr p.end_mem_support)

theorem unique (a : Reach q front i v) (b : Reach q front j v)
    (sep : q.Separated front) : i = j := by
  obtain ⟨hi,u,hu,p,hp⟩ := a
  obtain ⟨hj,w,hw,r,hr⟩ := b
  apply sep i hi j hj u hu w hw (p.append r.reverse)
  rw [vertices_append,vertices_reverse]
  exact disjoint_union_left.mpr ⟨hp,hr⟩

theorem follow (h : Reach q front i v) (p : G.Walk v w)
    (out : Disjoint p.support.toFinset (q.S₁ front)) : Reach q front i w := by
  obtain ⟨hi,a,ha,r,hr⟩ := h
  refine ⟨hi,a,ha,r.append p,?_⟩
  rw [vertices_append]
  exact disjoint_union_left.mpr ⟨hr,out⟩

theorem step (h : Reach q front i v) (adj : G.Adj v w) (out : w ∉ q.S₁ front) :
    Reach q front i w := by
  apply h.follow (.cons adj .nil)
  apply Finset.disjoint_left.mpr
  intro u hu bad
  rcases List.mem_cons.mp (List.mem_toFinset.mp hu) with a | b
  · exact h.free (a ▸ bad)
  · exact out ((List.mem_singleton.mp b) ▸ bad)

theorem along (h : Reach q front i (t.p.getVert x)) (valid : q.Valid)
    (xy : x ≤ y) (hy : y ≤ t.p.length) (same : (cfg q front).slot x = (cfg q front).slot y) :
    Reach q front i (t.p.getVert y) := by
  have clear : t.p.getVert x ∉ stop q front := by
    have n := h.free
    rw [← stop_eq] at n
    exact fun e => n (mem_union_left _ e)
  apply h.follow (walkSlice t.p xy)
  rw [walkSlice_verts t.p xy hy,← stop_eq]
  apply Finset.disjoint_left.mpr
  intro v hv bad
  obtain ⟨z,l,r,rfl⟩ := t.mem_span.mp hv
  have eq : (cfg q front).slot x = (cfg q front).slot z :=
    Grid.refined_convex _ _ _ x z y l r hy same
  exact clear (stop_stable valid (r.trans hy) (xy.trans hy) eq.symm
    ((mem_union.mp bad).resolve_right (Finset.disjoint_left.mp valid.miss (t.mem z))))

theorem same_slot (a : Reach q front i (t.p.getVert x)) (b : Reach q front j (t.p.getVert y))
    (valid : q.Valid) (sep : q.Separated front) (hx : x ≤ t.p.length) (hy : y ≤ t.p.length)
    (same : (cfg q front).slot x = (cfg q front).slot y) : i = j := by
  rcases le_total x y with xy | yx
  · exact (a.along valid xy hy same).unique b sep
  · exact a.unique (b.along valid yx hx same.symm) sep

end Reach

theorem owned (rec : A.Recorded) (hv : v ∈ A.owned) :
    Reach q front (A.owner v) v := by
  obtain ⟨a,ha,p,hp⟩ := Bisect.path_to_record rec hv
  refine ⟨(rec.valid _ hv).1,a,ha,p,?_⟩
  rw [← stop_eq]
  apply Finset.disjoint_left.mpr
  intro w hw hit
  obtain ⟨_,ns,op,_⟩ := rec.valid _ (hp w hw).1
  exact (mem_union.mp hit).elim ns op.1

theorem reached (rec : A.Recorded) (h : A.Offer i r u v) (free : v ∉ stop q front) :
    Reach q front i v := by
  obtain ⟨own,rfl,_,adj,openV⟩ := h
  apply (owned rec own).step adj
  rw [← stop_eq]
  exact fun hit => (mem_union.mp hit).elim free openV.1

theorem owner_agree (sep : q.Separated front) (rec : A.Recorded)
    (h : A.Offer i r u v) (hv : v ∈ A.owned) : A.owner v = i :=
  (owned rec hv).unique (reached rec h (rec.valid _ hv).2.1) sep

theorem stop_contact (sep : q.Separated front) (rec : A.Recorded)
    (hc : A.Contact i r x) : t.p.getVert x ∈ stop q front := by
  obtain ⟨_,⟨_,h⟩,m⟩ := hc
  exact m.resolve_right (fun hv => hv.2 (owner_agree sep rec h hv.1))

theorem coord (rec : A.Recorded) (hx : x ∈ A.coords i) :
    Reach q front i (t.p.getVert x) := by
  obtain ⟨_,hv,_,rfl⟩ := State.mem_coords.mp hx
  exact owned rec hv

theorem coord_new (rec : A.Recorded) (p : A.Pending u v)
    (hx : x ∈ (A.extend u v).coords i) : Reach q front i (t.p.getVert x) := by
  rcases State.coords_split hx with ⟨eq,rfl⟩ | a
  · rw [eq]
    exact reached rec p.offer p.move
  · exact coord rec a

theorem range_new (valid : q.Valid) (rec : A.Recorded) (p : A.Pending u v)
    (h : Clock.InRange ((A.extend u v).tags i s) z) :
    Reach q front i (t.p.getVert z) ∧ (cfg q front).slot z = s := by
  obtain ⟨a,ha,b,hb,l,r⟩ := h
  obtain ⟨ac,as'⟩ := State.mem_tags.mp ha
  obtain ⟨bc,bs⟩ := State.mem_tags.mp hb
  have bound := (State.mem_coords.mp bc).1
  have same : (cfg q front).slot a = (cfg q front).slot z :=
    Grid.refined_convex _ _ _ a z b l r bound (as'.trans bs.symm)
  exact ⟨(coord_new rec p ac).along valid l (r.trans bound) same,same.symm.trans as'⟩

theorem canExtend (valid : q.Valid) (sep : q.Separated front) :
    CanExtend (cfg q front) := by
  intro A rec u v p i s j r ne z a b
  obtain ⟨ai,az⟩ := range_new valid rec p a
  obtain ⟨bj,bz⟩ := range_new valid rec p b
  exact ne (Prod.ext (ai.unique bj sep) (az.symm.trans bz))

theorem slot_unique (valid : q.Valid) (sep : q.Separated front) (rec : A.Recorded)
    (a : (i,s) ∈ A.slots) (b : (j,s) ∈ A.slots) : i = j := by
  obtain ⟨_,x,hx⟩ := State.mem_slots.mp a
  obtain ⟨_,y,hy⟩ := State.mem_slots.mp b
  obtain ⟨ix,xs⟩ := State.mem_tags.mp hx
  obtain ⟨jy,ys⟩ := State.mem_tags.mp hy
  exact (coord rec ix).same_slot (coord rec jy) valid sep
    (State.mem_coords.mp ix).1 (State.mem_coords.mp jy).1 (xs.trans ys.symm)

end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-! # No collision except at a stopping vertex -/

namespace LargeTransversals.Upper.Cube.Fresh.Run
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {i j x y d : ℕ} {u v : V} (r : Run q front)

theorem stop_contact (hc : r.A.Contact i d x) : t.p.getVert x ∈ stop q front :=
  Fresh.stop_contact r.sep r.done.toRecorded hc

theorem owned_reach (hv : v ∈ r.A.owned) : Reach q front (r.A.owner v) v :=
  Fresh.owned r.done.toRecorded hv

theorem cell_reach (hv : v ∈ r.A.cell i d) : Reach q front i v := by
  obtain ⟨ha,rfl,_⟩ := State.mem_cell.mp hv
  exact r.owned_reach ha

theorem stop_free (i d : ℕ) : Disjoint (r.A.cell i d) (stop q front ∪ q.D) := by
  rw [stop_eq]
  exact Finset.disjoint_left.mpr fun _ hv => (r.cell_reach hv).free

theorem unsent (hc : r.A.Contact i d x) (j a : ℕ) : t.p.getVert x ∉ r.A.cell j a :=
  fun h => Finset.disjoint_left.mp (r.stop_free _ _) h (mem_union_left _ (r.stop_contact hc))

theorem outside_zone (hc : r.A.Contact i d x) (j : ℕ) : x ∉ r.A.zone j :=
  fun h => (r.done.toRecorded.regular_zone r.terrain h).2.1 (r.stop_contact hc)

theorem E_stop (he : x ∈ Terminal.points r.E) :
    t.p.getVert (t.p.length-x) ∈ stop q front := by
  obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp he
  exact r.stop_contact (r.mem_E.mp h).2.2.2.2

theorem E_bound (he : x ∈ Terminal.points r.E) : x ≤ t.p.length := by
  obtain ⟨e,h,rfl⟩ := mem_image.mp he
  exact r.bound e h

theorem E_points : (Terminal.points r.E).card ≤ (stop q front).card := by
  refine card_le_card_of_injOn (fun x => t.p.getVert (t.p.length-x))
    (fun _ h => r.E_stop h) ?_
  intro a ha b hb eq
  have e := t.hp.getVert_injOn (Nat.sub_le _ a) (Nat.sub_le _ b) eq
  have := r.E_bound ha
  have := r.E_bound hb
  omega

theorem area_cases (h : v ∈ r.area y) :
    v ∈ t.span (t.p.length-y) (q.last (t.p.length-y)) ∨ v ∉ q.S₁ front := by
  rcases Count.mem_area.mp h with (a | ⟨x,⟨_,s,hx⟩,rfl⟩) | ⟨hv,_,_⟩
  · exact Or.inl a
  · right
    rw [← stop_eq]
    exact fun bad => (mem_union.mp bad).elim
      (r.terrain.range r.done.toRecorded hx).1.2.1
      (Finset.disjoint_left.mp r.valid.miss (t.mem x))
  · exact Or.inr (r.owned_reach hv).free

theorem free (W : Finset ℕ) (i : ℕ) :
    Disjoint (r.A.cell i r.d) (q.D ∪ Count.cut r.A r.d (r.pool W) i) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨own,e,time⟩ := State.mem_cell.mp hv
  obtain ⟨_,notStop,op,_⟩ := r.done.valid _ own
  rw [e] at op
  rcases mem_union.mp hw with h | h
  · exact op.1 h
  rcases Count.mem_cut.mp h with (((ban | miss) | ext) | rail) | next
  · exact op.2 ban
  · exact notStop (mem_inter.mp miss).2
  · exact notStop (Count.mem_off.mp ext).1
  · obtain ⟨x,hx,rfl⟩ := Count.mem_rail.mp rail
    exact r.unsent (State.mem_contacts.mp (mem_filter.mp hx).1).2 _ _ hv
  · exact Nat.not_lt_of_ge time (mem_filter.mp (mem_filter.mp next).1).2.2

/-- Every neighboring vertex outside the stops and D has either sent
by the chosen slice or is in this label's share of the frontier. -/
theorem neighbor (hi : i ∈ q.labels) (hu : u ∈ r.A.cell i r.d) (adj : G.Adj u v)
    (clear : v ∉ q.S₁ front) :
    v ∈ r.A.cell i r.d ∨ v ∈ Count.front r.A i r.d := by
  rw [← stop_eq] at clear
  have out : v ∉ stop q front := fun h => clear (mem_union_left _ h)
  have openV : (cfg q front).Open i v :=
    ⟨fun h => clear (mem_union_right _ h),fun h => out (ban_sub i h)⟩
  obtain ⟨m,e,l⟩ := State.mem_cell.mp hu
  have offer : r.A.Offer i r.d u v := ⟨m,e,l,adj,openV⟩
  obtain ⟨own,arrival⟩ := r.done.arrived (r.active.symm ▸ hi) offer r.dd out
  have eq := owner_agree r.sep r.done.toRecorded offer own
  rcases le_or_gt (r.A.send v) r.d with early | late
  · exact Or.inl (State.mem_cell.mpr ⟨own,eq,early⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨own,arrival,late⟩,eq⟩)

theorem border (W : Finset ℕ) (hi : i ∈ q.labels) (hu : u ∈ r.A.cell i r.d) (adj : G.Adj u v) :
    v ∈ r.A.cell i r.d ∪ q.D ∪ Count.cut r.A r.d (r.pool W) i ∨
      ∃ x ∈ r.pool W, r.A.Contact i r.d x ∧ t.p.getVert x = v := by
  by_cases h : v ∈ r.A.cell i r.d ∪ q.D ∪ Count.cut r.A r.d (r.pool W) i
  · exact Or.inl h
  have inside : v ∉ r.A.cell i r.d := fun a => h (mem_union_left _ (mem_union_left _ a))
  have miss : v ∉ Count.cut r.A r.d (r.pool W) i := fun a => h (mem_union_right _ a)
  have openV : (cfg q front).Open i v :=
    ⟨fun a => h (mem_union_left _ (mem_union_right _ a)),
      fun a => miss (Count.ban_subset _ _ _ _ a)⟩
  have hs : v ∈ stop q front := by
    by_contra out
    have clear : v ∉ q.S₁ front := by
      rw [← stop_eq]
      exact fun e => (mem_union.mp e).elim out openV.1
    exact miss (Count.mem_cut.mpr (Or.inr ((r.neighbor hi hu adj clear).resolve_left inside)))
  obtain ⟨m,e,l⟩ := State.mem_cell.mp hu
  have offer : r.A.Offer i r.d u v := ⟨m,e,l,adj,openV⟩
  have hp : v ∈ P := by
    by_contra no
    exact miss (Count.mem_cut.mpr (Or.inl (Or.inl (Or.inr (Count.mem_off.mpr ⟨hs,no,u,offer⟩)))))
  have cont : r.A.Contact i r.d (t.idx v) := by
    unfold State.Contact
    rw [t.getVert_idx hp]
    exact ⟨t.idx_le hp,⟨u,offer⟩,Or.inl hs⟩
  refine Or.inr ⟨t.idx v,?_,cont,t.getVert_idx hp⟩
  by_contra nh
  exact miss (Count.mem_cut.mpr (Or.inl (Or.inr (Count.mem_rail.mpr ⟨t.idx v,
    mem_filter.mpr ⟨State.mem_contacts.mpr ⟨r.active.symm ▸ hi,cont⟩,nh⟩,t.getVert_idx hp⟩))))

end LargeTransversals.Upper.Cube.Fresh.Run

end

end

section

noncomputable section

/-! # Executing the new queue and taking a common late time slice -/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {A : State (cfg q front)} {n : ℕ}

theorem slots_inj (valid : q.Valid) (sep : q.Separated front) (rec : A.Recorded) :
    Set.InjOn Prod.snd (A.slots : Set (ℕ × ℕ)) := by
  rintro ⟨i,s⟩ hi ⟨j,u⟩ hj eq
  have : s = u := eq
  subst u
  exact Prod.ext (slot_unique valid sep rec hi hj) rfl

theorem slots_bound (valid : q.Valid) (sep : q.Separated front) (rec : A.Recorded)
    (space : t.p.length ≤ n) : A.slots.card ≤ lists q front n := by
  have sub : A.slots.image Prod.snd ⊆ (Iic t.p.length).image (cfg q front).slot := by
    intro s h
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := mem_image.mp h
    obtain ⟨_,x,hx⟩ := State.mem_slots.mp hb
    exact mem_image.mpr ⟨x,mem_Iic.mpr (rec.tag_regular hx).1,(State.mem_tags.mp hx).2⟩
  rw [← card_image_of_injOn (slots_inj valid sep rec)]
  apply (card_le_card sub).trans
  apply (Grid.refined_total _ _ _).trans
  unfold lists Bisect.receivers
  have := Nat.div_le_div_right (c := q.g) space
  have := card_union_le q.fixed (extra q front)
  have := extra_card q front
  omega

theorem slice (valid : q.Valid) (sep : q.Separated front) (rec : A.Recorded)
    (space : t.p.length ≤ n) (size : A.owned.card ≤ n) :
    ∃ d, q.g / 2 ≤ d ∧ d < q.g ∧ (Count.boundary A d).card ≤ amount q front n := by
  let U := Ico (q.g / 2) q.g
  have pos := valid.pos
  have ne : U.Nonempty := ⟨q.g/2,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨d,hd,best⟩ := U.exists_min_image (fun y => (Count.boundary A y).card) ne
  let tags := fun e : ℕ × ℕ => A.tags e.1 e.2
  have bound : ∀ e ∈ A.slots, ∀ x ∈ tags e, x ≤ n :=
    fun _ _ _ hx => (rec.tag_regular hx).1.trans space
  have apart : Clock.Apart A.slots tags := by
    rintro ⟨i,s⟩ _ ⟨j,u⟩ _
    exact rec.apart i s j u
  have avg : U.card * (Count.boundary A d).card ≤ ∑ e ∈ U, (Count.boundary A e).card := by
    rw [← sum_const_nat (f := fun _ : ℕ => (Count.boundary A d).card) (fun _ _ => rfl)]
    exact sum_le_sum best
  have all := avg.trans ((Count.sum_boundary A _).trans (Nat.add_le_add
    ((Frontier.delay rec).trans (Clock.sum_depart_le bound apart A.stamp (cfg q front).T)) size))
  have span : q.g ≤ 2 * U.card := by unfold U; rw [Nat.card_Ico]; omega
  have pay : q.g * (Count.boundary A d).card ≤
      q.g * (4 * lists q front n) + 2 * ((Nat.log 2 n + 1) * (4*n) + n) := by
    apply (Nat.mul_le_mul_right _ span).trans
    rw [Nat.mul_assoc]
    refine (Nat.mul_le_mul_left 2 all).trans ?_
    change 2 * (A.slots.card * (2*q.g) + _ + n) ≤ _
    rw [show 2 * (A.slots.card * (2*q.g) + (Nat.log 2 n + 1) * (4*n) + n) =
      q.g * (4 * A.slots.card) + 2 * ((Nat.log 2 n + 1) * (4*n) + n) by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (slots_bound valid sep rec space))) _
  refine ⟨d,(mem_Ico.mp hd).1,(mem_Ico.mp hd).2,?_⟩
  unfold amount
  rw [← Nat.mul_add_div pos]
  exact (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_comm _ _).le.trans pay)

theorem run [Fintype V] (valid : q.Valid) (hY : q.labels.Nonempty)
    (sep : q.Separated front) : Nonempty (Run q front) := by
  obtain ⟨B,done⟩ := Grow.run (setup valid front) (canExtend valid sep)
  have space : t.p.length ≤ Fintype.card V :=
    (Nat.le_succ _).trans (t.card.ge.trans (card_le_univ _))
  obtain ⟨d,lo,hi,small⟩ := slice valid sep done.toRecorded space (card_le_univ _)
  exact ⟨⟨valid,hY,sep,B,done,d,lo,hi,small⟩⟩

theorem Run.slots [Fintype V] (r : Run q front) :
    r.A.slots.card ≤ lists q front (Fintype.card V) :=
  slots_bound r.valid r.sep r.done.toRecorded
    ((Nat.le_succ _).trans (t.card.ge.trans (card_le_univ _)))

end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-!
# Occupation on the coarse partition

Within a fixed group it suffices to refine each target at the cuts of
this group alone. In particular the number of occupied targets is
independent of the size of the later, simultaneous frontier.
-/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {A : State (cfg q front)} {i j a x y : ℕ}

def occupation (q : Joint.Data t) :=
  q.groups.card * Bisect.receivers t.p.length q.g q.fixed.card + 2 * q.total

def piece (q : Joint.Data t) (a : ℕ) :=
  Grid.refined t.p.length q.g (q.fixed ∪ Bisect.proj t q.cut a)

def pieces (q : Joint.Data t) :=
  q.groups.biUnion fun a => ((Iic t.p.length).image (piece q a)).image (a, ·)

theorem piece_target (same : piece q a x = piece q a y) :
    q.target x = q.target y := by
  have f {u v : ℕ} (lt : u < v) (e : piece q a u = piece q a v) :
      q.target u = q.target v :=
    Grid.refined_same lt.le (Grid.refined_parts e).1
      (fun _ hc p r => Grid.refined_clear e lt p r (mem_union_left _ hc))
  rcases lt_trichotomy x y with lt | eq | gt
  · exact f lt same
  · rw [eq]
  · exact (f gt same.symm).symm

theorem pieces_card (q : Joint.Data t) : (pieces q).card ≤ occupation q := by
  have each : ∀ a ∈ q.groups,
      (((Iic t.p.length).image (piece q a)).image (a, ·)).card ≤
        Bisect.receivers t.p.length q.g q.fixed.card + 2 * (q.cut a).card := by
    intro a _
    apply card_image_le.trans
    apply (Grid.refined_total _ _ _).trans
    have := card_union_le q.fixed (Bisect.proj t q.cut a)
    have := Bisect.proj_card t q.cut a
    unfold Bisect.receivers
    omega
  refine card_biUnion_le.trans ((sum_le_sum each).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  exact le_rfl

theorem key_le (hi : i ∈ q.labels) : q.H ∪ q.cut (q.group i) ⊆ q.S₁ front :=
  (union_subset_union (Subset.refl _) (subset_biUnion_of_mem q.cut (Joint.Data.group_mem hi))).trans
    subset_union_left

theorem one (valid : q.Valid) (rec : A.Recorded) :
    Bisect.One A.points q.group q.target (Bisect.proj t q.cut) := by
  have sub : ∀ i ∈ (cfg q front).labels,
      q.H ∪ q.cut (q.group i) ⊆ (cfg q front).stop ∪ (cfg q front).D := by
    intro i hi
    change _ ⊆ stop q front ∪ q.D
    rw [stop_eq]
    exact key_le hi
  apply valid.separate.one (Bisect.accessible_points rec sub)
  intro i a b ha hb _ eq
  obtain ⟨bd,own,_,_⟩ := State.mem_coords.mp (State.mem_points.mp ha).2
  have no := (owned rec own).free
  have ord : Monotone q.target := Grid.refined_mono _ _ _
  apply Finset.disjoint_left.mpr
  intro v hv hit
  obtain ⟨z,l,r,rfl⟩ := t.mem_span.mp hv
  have same : q.target z = q.target a := le_antisymm
    ((ord r).trans_eq eq.symm) (ord l)
  exact no (mem_union_left _ (mem_union_left _ (valid.stable (r.trans hb) bd same hit)))

theorem piece_unique (valid : q.Valid) (rec : A.Recorded)
    (hx : (i,x) ∈ A.points) (hy : (j,y) ∈ A.points)
    (same : q.group i = q.group j)
    (e : piece q (q.group i) x = piece q (q.group j) y) : i = j := by
  have f {i j x y : ℕ} (hx : (i,x) ∈ A.points) (hy : (j,y) ∈ A.points)
      (same : q.group i = q.group j) (lt : x < y)
      (e : piece q (q.group i) x = piece q (q.group j) y) : i = j := by
    rw [← same] at e
    apply one valid rec _ _ _ _ hx hy same lt.le (piece_target e)
    apply Finset.disjoint_left.mpr
    intro c hc hit
    exact Grid.refined_clear e lt (mem_Icc.mp hc).1 (mem_Icc.mp hc).2
      (mem_union_right _ hit)
  rcases lt_trichotomy x y with lt | eq | gt
  · exact f hx hy same lt e
  · exact State.points_unique hx (eq.symm ▸ hy)
  · exact (f hy hx same.symm gt e.symm).symm

theorem occupied_bound (valid : q.Valid) (rec : A.Recorded) :
    A.occupied.card ≤ occupation q := by
  have pick : ∀ p ∈ A.occupied, ∃ x, (p.1,x) ∈ A.points ∧ q.target x = p.2 := by
    rintro ⟨i,b⟩ hp
    obtain ⟨hi,mem⟩ := State.mem_occupied.mp hp
    obtain ⟨x,hx,rfl⟩ := State.mem_occ.mp mem
    exact ⟨x,State.mem_points.mpr ⟨hi,hx⟩,rfl⟩
  choose! X hX using pick
  apply le_trans _ (pieces_card q)
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (q.group p.1,piece q (q.group p.1) (X p)))
  · intro p hp
    obtain ⟨hi,hx⟩ := State.mem_points.mp (hX p hp).1
    exact mem_biUnion.mpr ⟨_,Joint.Data.group_mem hi,mem_image_of_mem _
      (mem_image_of_mem _ (mem_Iic.mpr (State.mem_coords.mp hx).1))⟩
  · intro p hp r hr eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have same := piece_unique valid rec (hX p hp).1 (hX r hr).1 a b
    rw [← a] at b
    exact Prod.ext same ((hX p hp).2.symm.trans ((piece_target b).trans (hX r hr).2))

theorem occupied_slots (A : State (cfg q front)) :
    A.occupied.card ≤ A.slots.card := by
  have pick : ∀ p ∈ A.occupied, ∃ x, x ∈ A.coords p.1 ∧ q.target x = p.2 := by
    rintro ⟨i,b⟩ hp
    exact State.mem_occ.mp (State.mem_occupied.mp hp).2
  choose! X hX using pick
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1,(cfg q front).slot (X p)))
  · rintro ⟨i,b⟩ hp
    exact State.mem_slots.mpr ⟨(State.mem_occupied.mp hp).1,_,
      State.mem_tags.mpr ⟨(hX _ hp).1,rfl⟩⟩
  · intro p hp r hr eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext a ((hX p hp).2.symm.trans ((slot_target b).trans (hX r hr).2))

namespace Run
variable [Fintype V] (r : Run q front)

theorem occupied : r.A.occupied.card ≤ occupation q :=
  occupied_bound r.valid r.done.toRecorded

theorem occ_sum : ∑ i ∈ q.labels, (r.A.occ i).card ≤ occupation q :=
  (Count.sum_occupied r.A).le.trans r.occupied

end Run
end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-! # The charge for retaining the entire history of a selected label -/

namespace LargeTransversals.Upper.Cube.Fresh
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {Y : Finset ℕ} {y Z w : ℕ}

theorem reverse_inj (valid : q.Valid) (sub : Y ⊆ labels q) :
    Set.InjOn (t.p.length - ·) (Y : Set ℕ) := by
  intro a ha b hb e
  have la := ((mem_labels valid).mp (sub ha)).1
  have lb := ((mem_labels valid).mp (sub hb)).1
  change t.p.length - a = t.p.length - b at e
  omega

theorem reversed_sub (valid : q.Valid) (sub : Y ⊆ labels q) :
    Y.image (t.p.length - ·) ⊆ kept q := by
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact ((mem_labels valid).mp (sub hy)).2

namespace Run
variable [Fintype V] (r : Run q front)

theorem blocks (hy : y ∈ labels q) (width : q.last (t.p.length-y) - (t.p.length-y) ≤ w)
    (cap : (r.A.occ (t.p.length-y)).card ≤ Z) :
    (Reserve.blocks t q.g (r.area y)).card ≤ Z + 1 + (2*(w/q.g)+3) := by
  let i := t.p.length-y
  let f := Grid.basic t.p.length q.g
  have hi := kept_sub q ((mem_labels r.valid).mp hy).2
  have pick : ∀ b ∈ r.A.occ i, ∃ x ∈ r.A.coords i, q.target x = b :=
    fun _ hb => State.mem_occ.mp hb
  choose! X hX using pick
  have sub : Reserve.blocks t q.g (r.area y) ⊆
      (r.A.occ i).image (f ∘ X) ∪ (Icc i (q.last i)).image f := by
    intro b hb
    obtain ⟨x,hx,hv,rfl⟩ := Reserve.mem_blocks.mp hb
    rcases (Count.point_area (r.core.bounds _ hi).2 hx).mp hv with h | ⟨s,h⟩
    · exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr h))
    · have occ := r.terrain.occupied_of_range r.done.toRecorded h
      exact mem_union_left _ (mem_image.mpr ⟨_,occ,(Grid.refined_parts (hX _ occ).2).1⟩)
  apply (card_le_card sub).trans
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (cap.trans (Nat.le_succ _)))
    ((Grid.basic_interval _ _ _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right width)) _)))

theorem occupancy (sub : Y ⊆ labels q) :
    ∑ y ∈ Y, (r.A.occ (t.p.length-y)).card ≤ r.A.occupied.card := by
  rw [← Count.sum_occupied]
  have small : Y.image (t.p.length - ·) ⊆ (cfg q front).labels :=
    (reversed_sub r.valid sub).trans (kept_sub q)
  have h := sum_le_sum_of_subset (f := fun i => (r.A.occ i).card) small
  rw [sum_image (reverse_inj r.valid sub)] at h
  exact h

theorem area_sum (sub : Y ⊆ labels q) :
    ∑ y ∈ Y, (r.area y).card ≤ Fintype.card V := by
  have dis : (Y : Set ℕ).PairwiseDisjoint r.area :=
    fun _ hi _ hj ne => r.apart (sub hi) (sub hj) ne
  rw [← card_biUnion dis]
  exact card_le_univ _

theorem boundary_sum (sub : Y ⊆ labels q) :
    ∑ y ∈ Y, (r.boundary y).card ≤ amount q front (Fintype.card V) := by
  have small : Y.image (t.p.length - ·) ⊆ r.A.active := by
    rw [r.active]
    exact (reversed_sub r.valid sub).trans (kept_sub q)
  have h := sum_le_sum_of_subset (f := fun i => (Count.front r.A i r.d).card) small
  rw [sum_image (reverse_inj r.valid sub)] at h
  exact h.trans ((Count.front_sum_le _ _).trans r.small)

include r in
theorem missing_sum (sub : Y ⊆ labels q) :
    ∑ y ∈ Y, (q.I (t.p.length-y) ∩ stop q front).card ≤ (stop q front).card := by
  let miss := fun y => q.I (t.p.length-y) ∩ stop q front
  have dis : (Y : Set ℕ).PairwiseDisjoint miss := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have first := kept_sub q ((mem_labels r.valid).mp (sub ha)).2
    have second := kept_sub q ((mem_labels r.valid).mp (sub hb)).2
    exact ne (reverse_inj r.valid sub ha hb
      (r.terrain.unique _ first _ second v (mem_inter.mp hv).1 (mem_inter.mp hw).1))
  change ∑ y ∈ Y, (miss y).card ≤ _
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

end Run
end LargeTransversals.Upper.Cube.Fresh

end

end

section

noncomputable section

/-!
# Charging private deletions and selecting the common terminal pool

A stopped contact in the issuing window is already a missing start.
Every other unpaid contact contributes its actual label and endpoint.
After the projection to physical coordinates these are exactly the
two incidence tables passed to terminal selection.
-/

namespace LargeTransversals.Upper.Cube.Fresh.Run
open Finset SimpleGraph Search Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t}
    {front : Finset V} {i x y : ℕ} {v : V} (r : Run q front)

theorem cut_cover (W : Finset ℕ) (hy : y ∈ labels q) :
    r.cut W y ⊆
      ((q.I (t.p.length-y) ∩ stop q front) ∪
        (r.O.filter fun e => e.1 = y).image Prod.snd ∪
        ((Terminal.missed r.E W).filter fun e => e.1 = y).image
          (fun e => t.p.getVert (t.p.length-e.2))) ∪
        r.boundary y := by
  intro v hv
  rcases Count.mem_cut.mp hv with (((ban | miss) | ext) | rail) | next
  · rw [ban_kept ((mem_labels r.valid).mp hy).2] at ban
    exact False.elim (notMem_empty v ban)
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ miss))
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(y,v),mem_filter.mpr ⟨r.mem_O.mpr ⟨hy,ext⟩,rfl⟩,rfl⟩)))
  · obtain ⟨x,hx,rfl⟩ := Count.mem_rail.mp rail
    obtain ⟨ct,unpaid⟩ := mem_filter.mp hx
    have hc := (State.mem_contacts.mp ct).2
    apply mem_union_left
    by_cases own : t.p.getVert x ∈ q.I (t.p.length-y)
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨own,r.stop_contact hc⟩))
    have outside : x ∉ q.fixed ∪ W.image (t.p.length - ·) :=
      fun h => unpaid (mem_inter.mpr ⟨mem_image_of_mem Prod.snd ct,h⟩)
    have tx := Nat.sub_sub_self hc.1
    have first : (y,t.p.length-x) ∈ r.E := by
      rw [r.mem_E,tx]
      exact ⟨hy,Nat.sub_le _ _,fun h => outside (mem_union_left _ h),own,hc⟩
    have no : t.p.length-x ∉ W :=
      fun h => outside (mem_union_right _ (mem_image.mpr ⟨_,h,tx⟩))
    exact mem_union_right _ (mem_image.mpr ⟨(y,t.p.length-x),mem_filter.mpr
      ⟨mem_filter.mpr ⟨first,no⟩,rfl⟩,congrArg t.p.getVert tx⟩)
  · exact mem_union_right _ next

theorem cut_bound (W : Finset ℕ) (hy : y ∈ labels q) :
    (r.cut W y).card ≤ (q.I (t.p.length-y) ∩ stop q front).card +
      (r.O.filter fun e => e.1 = y).card +
      ((Terminal.missed r.E W).filter fun e => e.1 = y).card +
      (r.boundary y).card := by
  refine (card_le_card (r.cut_cover W hy)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)) _))
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem total_cut (W Y : Finset ℕ) (sub : Y ⊆ labels q) :
    ∑ y ∈ Y, (r.cut W y).card ≤ (stop q front).card +
      (r.O.filter fun e => e.1 ∈ Y).card +
      ((Terminal.missed r.E W).filter fun e => e.1 ∈ Y).card +
      amount q front (Fintype.card V) := by
  refine (sum_le_sum (fun y hy => r.cut_bound W (sub hy))).trans ?_
  simp only [sum_add_distrib]
  rw [sum_card_fiberwise_eq_card_filter r.O Y Prod.fst,
    sum_card_fiberwise_eq_card_filter (Terminal.missed r.E W) Y Prod.fst]
  exact Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add_right (r.missing_sum sub) _) _) (r.boundary_sum sub)

theorem pool_contact (W : Finset ℕ) : r.pool W ⊆ (r.A.contacts r.d).image Prod.snd :=
  inter_subset_left

theorem pool_stop {W : Finset ℕ} (hx : x ∈ r.pool W) : t.p.getVert x ∈ stop q front := by
  obtain ⟨⟨i,z⟩,hd,rfl⟩ := mem_image.mp (r.pool_contact W hx)
  exact r.stop_contact (State.mem_contacts.mp hd).2

theorem pool_bound {W : Finset ℕ} (hx : x ∈ r.pool W) : x ≤ t.p.length := by
  obtain ⟨⟨i,z⟩,hd,rfl⟩ := mem_image.mp (r.pool_contact W hx)
  exact (State.mem_contacts.mp hd).2.1

theorem pool_outside {W : Finset ℕ} (hx : x ∈ r.pool W) (i : ℕ) :
    t.p.getVert x ∉ r.A.cell i r.d :=
  fun h => Finset.disjoint_left.mp (r.stop_free _ _) h (mem_union_left _ (r.pool_stop hx))

theorem pool_chosen {W : Finset ℕ} (sparse : Terminal.Keeps r.E (target q) W)
    (hx : x ∈ r.pool W) (miss : x ∉ q.fixed) : t.p.length-x ∈ W := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ((mem_union.mp (mem_inter.mp hx).2).resolve_left miss)
  rw [Nat.sub_sub_self (r.E_bound (sparse.1 hz))]
  exact hz

theorem pool_sparse {W : Finset ℕ} (sparse : Terminal.Keeps r.E (target q) W)
    (X : Finset ℕ) (sub : X ⊆ r.pool W) :
    X.card ≤ q.fixed.card + (X.image q.target).card := by
  have count : X.card ≤ (X \ q.fixed).card + q.fixed.card := card_le_card_sdiff_add_card
  rw [Nat.add_comm]
  apply count.trans
  apply Nat.add_le_add_right
  apply card_le_card_of_injOn q.target
  · exact fun _ h => mem_image_of_mem _ (mem_sdiff.mp h).1
  · intro x hx y hy eq
    obtain ⟨l,a⟩ := mem_sdiff.mp hx
    obtain ⟨m,b⟩ := mem_sdiff.mp hy
    have fx := r.pool_chosen sparse (sub l) a
    have fy := r.pool_chosen sparse (sub m) b
    have xt := Nat.sub_sub_self (r.pool_bound (sub l))
    have yt := Nat.sub_sub_self (r.pool_bound (sub m))
    have same : target q (t.p.length-x) = target q (t.p.length-y) := by
      unfold target
      rw [xt,yt,eq]
    have e := sparse.2 fx fy same
    exact xt.symm.trans ((congrArg (t.p.length - ·) e).trans yt)

end LargeTransversals.Upper.Cube.Fresh.Run

end

end
