module

public import LPTLCT.Upper.Physical.Project
public import LPTLCT.Upper.Physical.SparseCuts
public import LPTLCT.Upper.Physical.Rays

@[expose] public section

section

/-!
# Attaching a simultaneous choice of at most three gates per group

A group service supplies paths from the selected leaves only. Thus an
unselected leaf of the same group is never used as a route between two
chosen gates. The group bodies are disjoint, allowing their linkages to
be pooled inside the protected graph.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {p : Network.Plan} {U Y : Finset V}

namespace Network.Package

variable {i : Fin m} {eligible : Finset (Fin b)} {S₀ : Finset V}
    (pack : Package A i eligible S₀ p) {B : Finset (Fin b)}

/-- Restrict one service to the indicated terminal vertices. -/
private theorem service_on (hB : B ∈ pack.groups)
    (small : (pack.groupLeaves B ∩ Y).card ≤ 3) :
    Within G (pack.groupLeaves B ∩ Y) ((R.row i).A ∩ pack.body B)
      (pack.body B ∪ (pack.groupLeaves B ∩ Y)) (pack.groupLeaves B ∩ Y).card := by
  let J := B.filter (fun j => A.terminal i j ∈ Y)
  have names : J.image (A.terminal i) = pack.groupLeaves B ∩ Y := by
    ext v
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      obtain ⟨hb, hy⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨mem_image.mpr ⟨j, hb, rfl⟩, hy⟩
    · intro h
      obtain ⟨inB, hy⟩ := mem_inter.mp h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp inB
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hy⟩, rfl⟩
  have count : J.card = (pack.groupLeaves B ∩ Y).card :=
    (card_image_of_injective _ (A.terminal_inj i)).symm.trans (congrArg Finset.card names)
  have w := (pack.serves _ hB).three J (filter_subset _ _) (count.le.trans small)
  change Within G (J.image (A.terminal i)) _ (pack.body B ∪ J.image (A.terminal i)) J.card at w
  rwa [names, count] at w

/-- All terminal vertices are outside the bodies, including their own. -/
private theorem leaves_clear : Disjoint pack.leaves pack.core := by
  have pool : pack.leaves ⊆ R.pool := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact A.terminal_pool i j
  exact (R.external i).mono pool (pack.core_sub.trans sdiff_subset)

private theorem supports_disjoint (Y : Finset V) :
    (pack.groups : Set (Finset (Fin b))).PairwiseDisjoint
      (fun B => pack.body B ∪ (pack.groupLeaves B ∩ Y)) := by
  intro B hB B' hB' ne
  have l := (pack.groupLeaves_sub hB : pack.groupLeaves B ⊆ pack.leaves)
  have r := (pack.groupLeaves_sub hB' : pack.groupLeaves B' ⊆ pack.leaves)
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pack.disjoint hB hB' ne, ?_⟩,
    disjoint_union_right.mpr ⟨?_, ?_⟩⟩
  · exact pack.leaves_clear.symm.mono (pack.body_sub hB) (inter_subset_left.trans r)
  · exact pack.leaves_clear.mono (inter_subset_left.trans l) (pack.body_sub hB')
  · exact disjoint_left.mpr fun _ hy hy' =>
      ne (pack.group_unique hB hB' (mem_inter.mp hy).1 (mem_inter.mp hy').1)

private theorem count_on {ι : Type*} [Fintype ι] (f : ι → V)
    (sub : univ.image f ⊆ U)
    (cap : ∀ y ∈ U, (univ.filter fun t => f t ∈ pack.grp y).card ≤ 3)
    (hB : B ∈ pack.groups) :
    (pack.groupLeaves B ∩ univ.image f).card ≤ 3 := by
  by_cases h : (pack.groupLeaves B ∩ univ.image f).Nonempty
  · obtain ⟨y, hy⟩ := h
    obtain ⟨hb, hY⟩ := mem_inter.mp hy
    have bound := cap y (sub hY)
    rw [pack.grp_eq hB hb] at bound
    refine le_trans (card_le_card ?_) (card_image_le (f := f) |>.trans bound)
    intro v hv
    obtain ⟨hvB, hvY⟩ := mem_inter.mp hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hvY
    exact mem_image.mpr ⟨k, mem_filter.mpr ⟨hk,hvB⟩, rfl⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

end Network.Package

namespace Donor

variable (d : Donor C) (pack : Network.Package A d.i d.candidate d.S₀ p)

private theorem pack_within (sub : U ⊆ pack.leaves)
    (inU : Y ⊆ U)
    (small : ∀ B ∈ pack.groups, (pack.groupLeaves B ∩ Y).card ≤ 3) :
    Network.Within G Y d.ear.I (pack.core ∪ U) Y.card := by
  refine Network.Within.combine pack.groups (fun B => pack.groupLeaves B ∩ Y)
    (fun B => (R.row d.i).A ∩ pack.body B)
    (fun B => pack.body B ∪ (pack.groupLeaves B ∩ Y)) ?_ ?_ ?_
    (pack.supports_disjoint Y) (fun B hB => pack.service_on hB (small B hB))
  · apply Subset.antisymm
    · exact biUnion_subset.mpr fun _ _ => inter_subset_right
    · intro v hv
      obtain ⟨B,hB,hvB⟩ := pack.group_of_leaf (sub (inU hv))
      exact mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨hvB,hv⟩⟩
  · intro B hB
    rw [inter_comm]
    exact d.body_marks pack hB
  · exact fun _ hB => union_subset_union (pack.body_sub hB) (inter_subset_right.trans inU)

/-- Simultaneous attachments for every choice of distinct designated gates,
with at most three from any terminal group. -/
theorem packAttached (sub : U ⊆ pack.leaves) (h : ℕ) :
    Attached d.ear (d.packZ pack U) U pack.grp h := by
  intro gate inj picked cap
  let f := fun t : Fin h × Fin 3 => gate t.1 t.2
  have inU : univ.image f ⊆ U := image_subset_iff.mpr fun t _ => picked t.1 t.2
  have links := d.pack_within pack sub inU (fun _ hB => pack.count_on f inU cap hB)
  obtain ⟨back, apart, inside⟩ := Network.Within.indexed f inj links
  have clear : Disjoint U d.H := d.W_off.mono_left (sub.trans (d.leaves_sub pack))
  have meets : (pack.core ∪ U) ∩ d.H ⊆ d.ear.I := by
    intro v hv
    obtain ⟨hvu, hH⟩ := mem_inter.mp hv
    have core := (mem_union.mp hvu).resolve_right (fun hit => disjoint_left.mp clear hit hH)
    exact d.core_meets pack (mem_inter.mpr ⟨core,hH⟩)
  refine ⟨{
    back := fun j a => back (j,a)
    apart := apart
    inside := fun j a => (inside (j,a)).trans (union_subset_union subset_union_right Subset.rfl)
    off := ?_
    touch := ?_
  }⟩
  · intro j a
    exact disjoint_left.mpr fun v hv hD => disjoint_left.mp d.ear.clear
      (meets (mem_inter.mpr ⟨inside (j,a) hv,mem_union_left _ hD⟩)) hD
  · exact fun j a => (inter_subset_inter (inside (j,a)) subset_union_right).trans meets

end Donor
end LargeTransversals.Upper.Physical

end

section

noncomputable section

/-! # The temporary networks and their connection invariant -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V Y : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The fixed private parts at the bottom scale. Each label has an
interior segment Q and a larger segment D ending before its leaf. -/
structure Frame (G : SimpleGraph V) (Y : Type*) where
  region : Finset V
  active : Finset Y
  line : Y → Finset V
  Q : Y → Finset V
  D : Y → Finset V
  privateLines : Pairwise fun i j => Disjoint (line i) (line j)
  live : ∀ i ∈ active, (Q i).Nonempty
  short : ∀ i ∈ active, Q i ⊆ D i
  inside : ∀ i ∈ active, D i ⊆ region
  localPart : ∀ i ∈ active, D i ⊆ line i
  connected : ∀ i ∈ active, ConnectedOn G (D i)

namespace Frame

variable (a : Frame G Y)

/-- From x one can reach a remaining point in each target segment.
Intact full segments D are then reachable by their own connectedness. -/
def Reaches (U Z : Finset V) (x : V) (T : Finset Y) : Prop :=
  ∀ y ∈ T, ∃ q ∈ a.Q y, Joins G (U \ Z) x q

/-- At most two failures leave a common component meeting every Q,
provided at least one line escaped. For a singleton struck by a failure,
the first surviving ray will be used directly instead. -/
def Robust (U : Finset V) (T : Finset Y) : Prop :=
  ∀ Z : Finset V, Z.card ≤ 2 → (∃ i ∈ T, Disjoint (a.line i) Z) →
    ∃ x, x ∈ U \ Z ∧ a.Reaches U Z x T

variable {a} {U W Z : Finset V} {x y : V} {T : Finset Y}

lemma Reaches.mono (h : a.Reaches U Z x T) (sub : U ⊆ W) : a.Reaches W Z x T := by
  intro i hi
  obtain ⟨p,hp,c⟩ := h i hi
  exact ⟨p,hp,c.mono (diff_mono sub)⟩

lemma Reaches.shift (h : a.Reaches U Z x T) (link : Joins G (U \ Z) y x) :
    a.Reaches U Z y T := by
  intro i hi
  obtain ⟨p,hp,c⟩ := h i hi
  exact ⟨p,hp,link.trans c⟩

lemma Robust.rebase (h : a.Robust U T)
    (cover : ∀ i ∈ T, a.D i ⊆ U) (active : T ⊆ a.active)
    (small : Z.card ≤ 2) {i : Y} (hi : i ∈ T) (unhit : Disjoint (a.line i) Z)
    (hy : y ∈ a.D i) : a.Reaches U Z y T := by
  obtain ⟨x,_,reach⟩ := h Z small ⟨i,hi,unhit⟩
  obtain ⟨p,hp,link⟩ := reach _ hi
  have safe : Disjoint (a.D i) Z := Disjoint.mono_left (a.localPart i (active hi)) unhit
  have path := Joins.via (a.connected _ (active hi)) hy
    (a.short i (active hi) hp) (cover _ hi) safe
  exact reach.shift (path.trans link.symm)

lemma robust_single (a : Frame G Y) (i : Y) (hi : i ∈ a.active) :
    a.Robust (a.D i) {i} := by
  intro Z _ h
  obtain ⟨j,hj,unhit⟩ := h
  obtain rfl := mem_singleton.mp hj
  obtain ⟨x,hx⟩ := a.live _ hi
  have dx := a.short _ hi hx
  have safe := mem_sdiff.mpr ⟨dx,Finset.disjoint_left.mp unhit (a.localPart _ hi dx)⟩
  refine ⟨x,safe,?_⟩
  intro k hk
  obtain rfl := mem_singleton.mp hk
  exact ⟨x,hx,.refl safe⟩

end Frame

variable [Fintype V] [Fintype Y] [DecidableEq Y]
  {a : Frame G Y} {F : Set (Finset V)} {X : Finset V} {g cap : ℕ}

/-- One group in a layer. Its support is allowed to meet other temporary
supports. Only labels have to be disjoint at this stage. -/
structure Node (a : Frame G Y) (F : Set (Finset V)) (X : Finset V) (g cap : ℕ) where
  labels : Finset Y
  body : Finset V
  size : labels.card = g
  active : labels ⊆ a.active
  inside : body ⊆ a.region
  cover : ∀ i ∈ labels, a.D i ⊆ body
  robust : a.Robust body labels
  bill : mass F X a.line body ≤ cap

structure Layer (a : Frame G Y) (F : Set (Finset V)) (X : Finset V) (g cap : ℕ) where
  count : ℕ
  node : Fin count → Node a F X g cap
  disjoint : Pairwise fun i j => Disjoint (node i).labels (node j).labels

namespace Layer

variable (L : Layer a F X g cap)

abbrev Idx := Fin L.count
abbrev labels (i : L.Idx) := (L.node i).labels
abbrev body (i : L.Idx) := (L.node i).body
def collect (S : Finset L.Idx) : Finset Y := S.biUnion L.labels

lemma collect_card (S : Finset L.Idx) : (L.collect S).card = S.card*g := by
  rw [collect,card_biUnion (fun _ _ _ _ h => L.disjoint h)]
  calc
    _ = ∑ _i ∈ S, g := sum_congr rfl (fun i _ => (L.node i).size)
    _ = _ := by simp

lemma collect_sub (S : Finset L.Idx) : L.collect S ⊆ a.active := by
  intro y hy
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
  exact (L.node i).active h

lemma total : L.count * g ≤ a.active.card := by
  have := card_le_card (L.collect_sub univ)
  rwa [L.collect_card,card_fin] at this

lemma separate {S T : Finset L.Idx} (dis : Disjoint S T) :
    Disjoint (L.collect S) (L.collect T) := by
  apply Finset.disjoint_left.mpr
  intro y hy hz
  obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
  obtain ⟨j,hj,yj⟩ := mem_biUnion.mp hz
  have ne : i ≠ j := by rintro rfl; exact Finset.disjoint_left.mp dis hi hj
  exact Finset.disjoint_left.mp (L.disjoint ne) yi yj

lemma exists_intact {S : Finset L.Idx} {Z : Finset V} (small : Z.card < S.card * g) :
    ∃ i ∈ S, ∃ y ∈ L.labels i, Disjoint (a.line y) Z := by
  obtain ⟨y,hy,free⟩ := intact_label a.privateLines
    (show Z.card < (L.collect S).card by rwa [L.collect_card])
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
  exact ⟨i,hi,y,h,free⟩

end Layer

/-- Data at scale r. The larger portions are recorded even though only
the ones actually used by a chosen family of passages will be charged. -/
structure Wave (L : Layer a F X g cap) (w : V → ℕ) (r : ℕ) where
  rays : Y → Finset (Finset V)
  margin : Y → Finset V
  form : Cluster.Rays L.labels a.line rays w g r
  widen : ∀ i, ∀ y ∈ L.labels i, ∀ H ∈ rays y,
    a.D y ⊆ margin y ∧ margin y ⊆ a.line y ∧ margin y ⊆ a.region ∧
    ConnectedOn G (margin y) ∧ h F X (margin y) ≤ 2*r
  trace : ∀ i, ∀ y ∈ L.labels i, ∀ H ∈ rays y,
    H ⊆ a.region ∧ ConnectedOn G H ∧ H.card ≤ 2*r ∧
    ¬Disjoint H (margin y) ∧ (g = 1 → ¬Disjoint H (a.Q y))

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # The row and the surviving family during a single selection -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T u : ℕ}
    {R : Search.Field G F D m s L} {P : LineFamily R b T} {i : Fin m} {S : Finset V}

/-- The cost restriction includes all original terminals, whether eligible
or not. The sources already lie on the issuing interval in avoid. -/
def account (P : LineFamily R b T) (i : Fin m) (S : Finset V) : Finset V :=
  avoid (R.row i) ∪ (P.terminals i ∪ S)

abbrev line (P : LineFamily R b T) (i : Fin m) (j : Fin b) := (P.path i j).verts

/-- The hypothesis needed after checking the cheap singleton rule. -/
structure Bed (P : LineFamily R b T) (i : Fin m) (S : Finset V) (u : ℕ) where
  available : Finset (Fin b)
  clear : ∀ j ∈ available, Disjoint (line P i j) S
  scale : 1 ≤ u
  expensive : ∀ j ∈ available, 4*u < h F (account P i S) (line P i j)

namespace Bed

variable (B : Bed P i S u)

def cut (j : Fin b) (hj : j ∈ B.available) : RaySlice (P.path i j) F (account P i S) u :=
  Classical.choice (RaySlice.exists_of_expensive B.scale (B.expensive j hj))

def inner (j : Fin b) := if hj : j ∈ B.available then (B.cut j hj).Q else ∅
def portion (j : Fin b) := if hj : j ∈ B.available then (B.cut j hj).D else ∅

lemma cut_subset {j : Fin b} (hj : j ∈ B.available) {r : ℕ}
    (d : RaySlice (P.path i j) F (account P i S) r) :
    d.D ⊆ ((R.row i).C \ (R.row i).A) \ S :=
  fun _ h => mem_sdiff.mpr ⟨P.D_inside i j d h,
    Finset.disjoint_left.mp (B.clear _ hj) (d.D_subset h)⟩

def frame : Frame G (Fin b) where
  region := ((R.row i).C \ (R.row i).A) \ S
  active := B.available
  line := line P i
  Q := B.inner
  D := B.portion
  privateLines := (P.lines i).disjoint
  live := by
    intro j hj
    rw [inner,dite_eq_left hj]
    exact (B.cut j hj).Q_nonempty
  short := by
    intro j hj
    rw [inner,portion,dite_eq_left hj,dite_eq_left hj]
    exact (B.cut j hj).Q_subset_D
  inside := by
    intro j hj
    rw [portion,dite_eq_left hj]
    exact B.cut_subset hj _
  localPart := by
    intro j hj
    rw [portion,dite_eq_left hj]
    exact (B.cut j hj).D_subset
  connected := by
    intro j hj
    rw [portion,dite_eq_left hj]
    exact (B.cut j hj).D_connected

lemma inner_eq (j : Fin b) (hj : j ∈ B.available) :
    B.frame.Q j = (B.cut j hj).Q := dite_eq_left hj

lemma portion_eq (j : Fin b) (hj : j ∈ B.available) :
    B.frame.D j = (B.cut j hj).D := dite_eq_left hj

lemma initial_budget (j : Fin b) (hj : j ∈ B.frame.active) :
    mass F (account P i S) B.frame.line (B.frame.D j) ≤ 3*u := by
  apply (mass_line B.frame.privateLines _ _ (B.frame.localPart _ hj)).trans
  rw [B.portion_eq j hj]
  have := (B.cut j hj).D_cost
  have := B.scale
  omega

def singleton {cap : ℕ} (hi : 3*u ≤ cap) (j : B.frame.active) :
    Node B.frame F (account P i S) 1 cap where
  labels := {j.val}
  body := B.frame.D j.val
  size := card_singleton _
  active := singleton_subset_iff.mpr j.property
  inside := B.frame.inside _ j.property
  cover := by
    intro y hy
    rw [mem_singleton.mp hy]
  robust := B.frame.robust_single _ j.property
  bill := (B.initial_budget _ j.property).trans hi

lemma initial {cap : ℕ} (hi : 3*u ≤ cap) :
    ∃ N : Layer B.frame F (account P i S) 1 cap, N.count = B.available.card := by
  let e := (Finset.equivFinOfCardEq (s:=B.frame.active) rfl).symm
  refine ⟨⟨B.frame.active.card,fun z => B.singleton hi (e z),?_⟩,rfl⟩
  intro i j diff
  apply Finset.disjoint_left.mpr
  intro y h k
  have eq : (e i).val = (e j).val := (mem_singleton.mp h).symm.trans (mem_singleton.mp k)
  exact diff (e.injective (Subtype.ext eq))

end Bed

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # One selected group before the final repetition -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

/-- The new group of leaves is charged with previous networks excluded.
Only disjointness with previous permanent networks is required. -/
structure Pick (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ Prev : Finset V) (a : Plan) where
  labels : Finset (Fin b)
  body : Finset V
  sub : labels ⊆ eligible
  small : labels.card ≤ a.limit
  free : ∀ y ∈ labels, Disjoint (line P i y) Prev
  inside : body ⊆ (R.row i).C \ (S₀ ∪ Prev)
  starts : body ∩ (R.row i).A ⊆ eligible.image (fun j => (P.path i j).x)
  service : Service (P.lines i) labels body
  bill : mass F (account P i S₀ ∪ Prev) (line P i) body ≤ 4*a.M*labels.card

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Exact allowances for all levels of the construction -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

namespace Plan

variable (a : Plan)

def width (j : ℕ) := a.d^j
def radius (j : ℕ) := a.u * a.width j
def rate (j : ℕ) := a.u * a.step^(j+1)
def budget (j : ℕ) := a.width j * a.rate j
def batch (j : ℕ) := 2*a.d*a.L^2*a.width j
def Plenty (eligible j count : ℕ) := eligible ≤ 2*64^j*(count*a.width j)

@[simp] lemma width_zero : a.width 0 = 1 := pow_zero _
@[simp] lemma width_last : a.width a.J = a.limit := rfl
lemma width_next (j : ℕ) : a.width (j+1) = a.d * a.width j := pow_succ' _ _
lemma budget_next (j : ℕ) : a.budget (j+1) = a.d * a.budget j * (8*(3*a.L^10+1)) := by
  unfold budget rate
  rw [width_next,pow_succ a.step (j+1)]
  unfold step
  ring

lemma factor : 8 ≤ a.step := by unfold step; omega
lemma radius_budget (j : ℕ) : a.radius j ≤ a.budget j := by
  have aux : 1 ≤ a.step^(j+1) := Nat.one_le_pow _ _ (by have := a.factor; omega)
  rw [radius,budget,rate,Nat.mul_comm a.u (a.width j)]
  apply Nat.mul_le_mul_left
  simpa using Nat.mul_le_mul_left a.u aux

lemma growth {e j t t' : ℕ} (before : a.Plenty e j t) (many : t ≤ 64*(t'*a.d)) :
    a.Plenty e (j+1) t' := by
  refine before.trans ?_
  rw [a.width_next,pow_succ]
  exact (Nat.mul_le_mul_left (2*64^j) (Nat.mul_le_mul_right _ many)).trans
    (by apply le_of_eq; ring)

namespace Fits
variable {a} {n b e W T available j count weight : ℕ} (fit : a.Fits n b e W T)
include fit

lemma u_pos : 1 ≤ a.u := (Nat.one_le_pow _ _ (by have := fit.log; omega)).trans fit.scale

lemma d_big : 3 ≤ a.d := by
  have one := Nat.le_self_pow (by decide : 32 ≠ 0) a.L
  exact le_trans (by have := fit.log; omega) (one.trans fit.packet)

lemma eligible_pos : 0 < e := by
  have := fit.want
  have m := fit.cheap
  have pos : 0 < 8*a.K*a.M := by
    have : 0 < a.M := by omega
    positivity
  exact pos.trans_le fit.enough

lemma width_pos (j : ℕ) : 1 ≤ a.width j := Nat.one_le_pow _ _ (by have := fit.d_big; omega)

lemma width_limit (hj : j ≤ a.J) : a.width j ≤ a.limit :=
  Nat.pow_le_pow_right (by have := fit.d_big; omega) hj

lemma sizes (j : ℕ) : a.width j = 1 ∨ a.L^32 ≤ a.width j := by
  cases j with
  | zero => exact .inl a.width_zero
  | succ i => exact .inr (fit.packet.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

lemma width_large (hj : 0 < j) : 3 ≤ a.width j :=
  fit.d_big.trans (Nat.le_self_pow hj.ne' _)

lemma radius_pos (j : ℕ) : 1 ≤ a.radius j := Nat.mul_pos fit.u_pos (fit.width_pos j)

lemma radius_large (j : ℕ) : a.L^32 ≤ a.radius j := by
  exact fit.scale.trans (by simpa [radius] using Nat.mul_le_mul_left a.u (fit.width_pos j))

lemma rate_ok (hj : j ≤ a.J) : a.rate j ≤ a.M := by
  apply le_trans _ fit.temporary
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by have := a.factor; omega) (Nat.succ_le_succ hj))

lemma cheap_ok (j : ℕ) : 4*a.radius j+1 ≤ a.M*a.width j := by
  have h := Nat.mul_le_mul_right (a.width j) fit.cheap
  have h' := fit.width_pos j
  unfold radius
  linarith only [h,h']

lemma batch_large (j : ℕ) : a.L^32*a.width j ≤ a.batch j := by
  have one : 1 ≤ a.L^2 := Nat.one_le_pow _ _ (by have := fit.log; omega)
  apply Nat.mul_le_mul_right
  exact fit.packet.trans ((show a.d ≤ 2*a.d by omega).trans
    (by simpa using Nat.mul_le_mul_left (2*a.d) one))

lemma cloud_big {m : ℕ} (h : a.batch j ≤ a.width j*a.L^2*m) : 2*a.d ≤ m := by
  have pos : 0 < a.width j*a.L^2 := Nat.mul_pos (fit.width_pos j)
    (by have := fit.log; positivity)
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ h) pos
  unfold batch
  exact le_of_eq (by ring)

lemma occurrence_bound (hj : j ≤ a.J) (upper : count*a.width j ≤ b) :
    count*a.width j*a.radius j ≤ 2^a.L := by
  apply le_trans _ fit.occurrences
  rw [radius,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ upper) (fit.width_limit hj)

lemma weight_bound (hj : j ≤ a.J) (h : a.Plenty e j count) (le : weight ≤ W) :
    100*a.batch j*weight ≤ count*a.width j*(a.radius j)^2 := by
  have factor : 64^j ≤ 64^a.J := Nat.pow_le_pow_right (by decide) hj
  have atLeast : 1 ≤ 2*64^j := by have : 1 ≤ 64^j := Nat.one_le_pow _ _ (by decide); omega
  have bound : 400*64^j*a.d*a.L^2*weight ≤ e*a.u^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ factor))) le).trans fit.weightBound
  have big := bound.trans (Nat.mul_le_mul_right (a.u^2) h)
  apply Nat.le_of_mul_le_mul_left _ atLeast
  calc
    _ = (400*64^j*a.d*a.L^2*weight)*a.width j := by unfold batch; ring
    _ ≤ (2*64^j*(count*a.width j)*a.u^2)*a.width j := Nat.mul_le_mul_right _ big
    _ ≤ (2*64^j*(count*a.width j)*a.u^2)*(a.width j)^2 := Nat.mul_le_mul_left _
      (Nat.le_self_pow (by decide) _)
    _ = _ := by unfold radius; ring

end Fits
end Plan

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Single-line services and the terminal-free part of a line -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T u g cap : ℕ}
    {R : Search.Field G F D m s L} (P : LineFamily R b T) (i : Fin m)

/-- The full line, omitting only the terminal itself. -/
def stem (j : Fin b) := (line P i j).erase (P.terminal i j)

lemma stem_sub (j : Fin b) : stem P i j ⊆ line P i j := erase_subset _ _

lemma head_ne (j : Fin b) : (P.path i j).x ≠ P.terminal i j := by
  intro eq
  have hx : (P.path i j).x ∈ (R.row i).J :=
    (R.row i).inside (mem_inter.mp (P.path i j).hx).1
  exact P.terminal_not_start i j (eq ▸ hx)

lemma head_stem (j : Fin b) : (P.path i j).x ∈ stem P i j :=
  mem_erase.mpr ⟨head_ne P i j,(P.path i j).x_mem⟩

lemma stem_conn (j : Fin b) : ConnectedOn G (stem P i j) :=
  erase_terminal_connected _ (head_ne P i j)

lemma stem_inside (j : Fin b) : stem P i j ⊆ (R.row i).C := by
  intro v hv
  obtain ⟨away,on⟩ := mem_erase.mp hv
  exact (mem_union.mp (P.via i j on)).resolve_right (fun e => away (mem_singleton.mp e))

lemma stem_anchor {j : Fin b} {v : V} (hv : v ∈ stem P i j)
    (start : v ∈ (R.row i).A) : v = (P.path i j).x :=
  (P.path i j).left _ start (Link.mem_verts.mp (stem_sub P i j hv))

lemma stem_mass (X : Finset V) (j : Fin b) :
    mass F X (line P i) (stem P i j) ≤ h F X (line P i j) + 1 :=
  (mass_line (show Pairwise fun x y => Disjoint (line P i x) (line P i y) from
    (P.lines i).disjoint) _ _ (stem_sub P i j)).trans
      (Nat.add_le_add_right (h_mono _ _ (stem_sub P i j)) _)

lemma direct_service (j : Fin b) : Service (P.lines i) {j} (stem P i j) := by
  refine ⟨singleton_nonempty _,stem_conn P i j,?_,.inl ⟨card_singleton _,?_⟩,?_⟩
  · intro k hk
    obtain rfl := mem_singleton.mp hk
    exact Finset.not_disjoint_iff.mpr ⟨_,(P.path i k).x_mem,head_stem P i k⟩
  · intro k hk
    obtain rfl := mem_singleton.mp hk
    exact Subset.rfl
  · intro X sub _
    apply within_of_deletions
    intro Z small
    obtain ⟨k,hk,clear⟩ := intact_label
      (show Pairwise fun x y => Disjoint (line P i x) (line P i y) from
        (P.lines i).disjoint) small
    have eq : k = j := mem_singleton.mp (sub hk)
    subst j
    refine ⟨P.terminal i k,mem_image_of_mem _ hk,(P.path i k).x,
      mem_inter.mpr ⟨(P.path i k).hx,head_stem P i k⟩,?_⟩
    refine Joins.via (walk_connectedOn (P.path i k).p) (P.path i k).y_mem (P.path i k).x_mem
      ?_ clear
    intro v hv
    by_cases e : v = P.terminal i k
    · exact mem_union_right _ (mem_image.mpr ⟨k,hk,e.symm⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨e,hv⟩)

lemma account_assoc (S₀ Prev : Finset V) :
    account P i (S₀ ∪ Prev) = account P i S₀ ∪ Prev := by
  simp only [account,union_assoc]

variable {P i} {a : Plan} {eligible : Finset (Fin b)} {S₀ Prev : Finset V}

theorem direct_pick (j : Fin b) (hj : j ∈ eligible)
    (free : Disjoint (line P i j) (S₀ ∪ Prev)) (limit : 1 ≤ a.limit)
    (cheap : h F (account P i (S₀ ∪ Prev)) (line P i j) + 1 ≤ a.M) :
    Nonempty (Pick P i eligible S₀ Prev a) := by
  refine ⟨⟨{j},stem P i j,singleton_subset_iff.mpr hj,by simpa using limit,
    ?_,?_,?_,direct_service P i j,?_⟩⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact Disjoint.mono_right subset_union_right free
  · intro v hv
    exact mem_sdiff.mpr ⟨stem_inside P i j hv,Finset.disjoint_left.mp free (stem_sub P i j hv)⟩
  · intro v hv
    obtain ⟨inStem,entry⟩ := mem_inter.mp hv
    exact mem_image.mpr ⟨j,hj,(stem_anchor P i inStem entry).symm⟩
  · rw [← account_assoc,card_singleton,mul_one]
    exact (stem_mass P i _ j).trans (cheap.trans (by omega))

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # The surviving component of one completed group -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X : Finset V} {g cap : ℕ} {a : Frame G Y}

/-- Discard components of the temporary support that are unnecessary for
the connection property. Every D segment is in the retained component. -/
lemma Node.root (N : Node a F X g cap) (live : 1 ≤ g)
    {U : Finset V} (sub : N.body ⊆ U) :
    ∃ x, ∀ j ∈ N.labels, a.D j ⊆ part G U x := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < N.labels.card by rw [N.size]; exact live)
  obtain ⟨x,hx⟩ := a.live j (N.active hj)
  have reach := N.robust.rebase N.cover N.active (Z:=∅) (by simp) hj
    (by simp) (a.short _ (N.active hj) hx)
  refine ⟨x,?_⟩
  intro k hk v hv
  obtain ⟨q,hq,r⟩ := reach k hk
  have phase : Joins G U x q := r.mono (sdiff_subset.trans sub)
  have path := Joins.of_conn (a.connected k (N.active hk))
    (a.short _ (N.active hk) hq) hv
  exact mem_part.mpr (phase.trans (path.mono ((N.cover _ hk).trans sub)))

namespace Bed

variable {m s L b T u : ℕ} {R : Search.Field G F D m s L} {P : LineFamily R b T}
    {i : Fin m} {S : Finset V} (B : Bed P i S u)
    (N : Node B.frame F (account P i S) g cap)
    {anchors : Finset (Fin b)} {U : Finset V} {x : V}

lemma to_stem (j : Fin b) (hj : j ∈ B.available) : B.frame.D j ⊆ stem P i j := by
  rw [B.portion_eq j hj]
  exact (B.cut j hj).D_erase

/-- An unhit anchor supplies an exit for every bottom Q, including
segments on lines damaged by the deletion. -/
lemma escape (inside : anchors ⊆ N.labels) (count : anchors.card = 3)
    (old : N.body ⊆ U) (full : ∀ k ∈ anchors, stem P i k ⊆ U)
    (cover : ∀ k ∈ N.labels, B.frame.D k ⊆ part G U x)
    (j : Fin b) (hj : j ∈ N.labels) (Z : Finset V) (small : Z.card ≤ 2) :
    ∃ q ∈ B.frame.Q j, ∃ v ∈ (R.row i).A ∩ part G U x,
      Joins G (part G U x \ Z) q v := by
  obtain ⟨k,hk,free⟩ := intact_label B.frame.privateLines
    (show Z.card < anchors.card by omega)
  have live := N.active (inside hk)
  obtain ⟨p,hp⟩ := B.frame.live k live
  have base := B.frame.short _ live hp
  obtain ⟨q,hq,r⟩ := N.robust.rebase N.cover N.active small (inside hk) free base j hj
  have good : Disjoint (stem P i k) Z :=
    Disjoint.mono_left (stem_sub P i k) free
  have way := Joins.via (stem_conn P i k) (B.to_stem k live base) (head_stem P i k)
    (full k hk) good
  have join := (r.symm.mono (diff_mono old)).trans way
  have localJoin := join.restrict_after (cover _ hj (B.frame.short _ (N.active hj) hq))
  exact ⟨q,hq,(P.path i k).x,mem_inter.mpr ⟨(P.path i k).hx,(mem_sdiff.mp localJoin.right).1⟩,
    localJoin⟩

/-- The two linkage assertions for a group with three whole lines. -/
lemma service (inside : anchors ⊆ N.labels) (count : anchors.card = 3)
    (old : N.body ⊆ U) (full : ∀ k ∈ anchors, stem P i k ⊆ U)
    (cover : ∀ k ∈ N.labels, B.frame.D k ⊆ part G U x) :
    Service (P.lines i) N.labels (part G U x) := by
  have escape := B.escape N inside count old full cover
  have live : N.labels.Nonempty :=
    (card_pos.mp (show 0 < anchors.card by omega)).mono inside
  refine ⟨live,part_connected _ _ _,?_,Or.inr ?_,?_⟩
  · intro j hj
    obtain ⟨q,hq⟩ := B.frame.live j (N.active hj)
    have atD := B.frame.short _ (N.active hj) hq
    exact Finset.not_disjoint_iff.mpr
      ⟨q,B.frame.localPart _ (N.active hj) atD,cover _ hj atD⟩
  · intro j hj
    let a := B.cut j (N.active hj)
    have pos : u ≤ (P.path i j).p.length := a.scale
    have first := a.pos
    refine ⟨a.start,(P.path i j).p.length-u,a.start_pos,a.start_le,
      Nat.sub_lt (first.trans_le pos) first,?_,?_⟩
    · have eq := B.portion_eq j (N.active hj)
      have incl := cover j hj
      rw [eq] at incl
      exact incl
    · apply within_of_deletions
      intro Z size
      obtain ⟨q,hq,v,hv,link⟩ := escape j hj Z (by omega)
      rw [B.inner_eq j (N.active hj)] at hq
      exact ⟨q,hq,v,hv,link⟩
  · intro A sub few
    let leaves := A.image (P.terminal i)
    apply within_of_deletions
    intro Z size
    obtain ⟨j,hj,free⟩ := intact_label B.frame.privateLines size
    have used := sub hj
    have live := N.active used
    obtain ⟨q,hq,v,hv,link⟩ := escape _ used Z (by omega)
    have first : P.terminal i j ∈ leaves := mem_image_of_mem _ hj
    have on : insert (P.terminal i j) (B.frame.D j) ⊆ part G U x ∪ leaves :=
      insert_subset (mem_union_right _ first) ((cover _ used).trans subset_union_left)
    have away : Disjoint (insert (P.terminal i j) (B.frame.D j)) Z :=
      Disjoint.mono_left (insert_subset (P.path i j).y_mem (B.frame.localPart _ live)) free
    have conn : ConnectedOn G (insert (P.terminal i j) (B.frame.D j)) := by
      rw [B.portion_eq _ live]
      exact (B.cut _ live).terminal_connected
    have route := Joins.via conn (mem_insert_self _ _)
      (mem_insert_of_mem (B.frame.short _ live hq)) on away
    exact ⟨_,first,v,hv,route.trans (link.mono (diff_mono subset_union_left))⟩

end Bed

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # A single finite family of occurrences for one packet of old groups -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {Y V : Type*} [DecidableEq V] [Fintype V] [Fintype Y]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {a : Frame G Y}
    {g cap r B : ℕ} {w : V → ℕ} {L : Layer a F X g cap} {W : Wave L w r}
    {P : Finset L.Idx}

structure Bridge (W : Wave L w r) (P : Finset L.Idx) (B : ℕ) where
  refs : Finset L.Idx
  three : refs.card = 3
  sub : refs ⊆ P
  sites : Finset (Cluster.Occurrence L.Idx Y V)
  bound : sites.card ≤ 3*P.card*B
  valid : ∀ e ∈ sites, e.2.1 ∈ L.labels e.1 ∧ e.2.2 ∈ W.rays e.2.1
  cuts : ∀ i ∈ refs, ∀ j ∈ P, i ≠ j →
    ∀ Z : Finset V, Z.card ≤ 2 → ∀ q : L.Idx → Prop, q i → ¬ q j →
      ∃ e ∈ sites, ∃ f ∈ sites, q e.1 ∧ ¬ q f.1 ∧ ¬ Disjoint e.2.2 f.2.2 ∧
        Cluster.Safe a.line g i j Z e ∧ Cluster.Safe a.line g i j Z f

namespace Bridge

variable (c : Bridge W P B)

def attached (_c : Bridge W P B) (e : Cluster.Occurrence L.Idx Y V) : Finset V :=
  L.body e.1 ∪ W.margin e.2.1 ∪ e.2.2

def body : Finset V := P.biUnion L.body ∪ c.sites.biUnion c.attached

lemma child {i : L.Idx} (hi : i ∈ P) : L.body i ⊆ c.body :=
  fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨i,hi,h⟩)

lemma all {e : Cluster.Occurrence L.Idx Y V} (he : e ∈ c.sites) : c.attached e ⊆ c.body :=
  fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨e,he,h⟩)

lemma older {e : Cluster.Occurrence L.Idx Y V} (he : e ∈ c.sites) :
    L.body e.1 ⊆ c.body :=
  fun _ h => c.all he (mem_union_left _ (mem_union_left _ h))

lemma wider {e : Cluster.Occurrence L.Idx Y V} (he : e ∈ c.sites) :
    W.margin e.2.1 ⊆ c.body :=
  fun _ h => c.all he (mem_union_left _ (mem_union_right _ h))

lemma ray {e : Cluster.Occurrence L.Idx Y V} (he : e ∈ c.sites) :
    e.2.2 ⊆ c.body :=
  fun _ h => c.all he (mem_union_right _ h)

end Bridge

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Choosing the three reference groups and bounding the support of a packet -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {Y V : Type*} [DecidableEq V] [Fintype V] [Fintype Y]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {a : Frame G Y}
    {g cap r B : ℕ} {w : V → ℕ} {L : Layer a F X g cap} {W : Wave L w r}
    {P : Finset L.Idx}

namespace Bridge

theorem make (W : Wave L w r) {P C : Finset L.Idx} (three : 3 ≤ P.card)
    (inside : P ⊆ C)
    (conn : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Cluster.Links L.labels a.line W.rays g C B i j) :
    Nonempty (Bridge W P B) := by
  obtain ⟨refs,_,sub,num⟩ := exists_subsuperset_card_eq
    (empty_subset P) (show (∅ : Finset L.Idx).card ≤ 3 by simp) three
  let pairs := refs ×ˢ P
  have take (t : L.Idx × L.Idx) :
      ∃ S : Finset (Cluster.Occurrence L.Idx Y V), S.card ≤ B ∧
        (∀ e ∈ S, Cluster.Valid L.labels W.rays C e) ∧
        (t ∈ pairs → t.1 ≠ t.2 →
          ∀ Z : Finset V, Z.card ≤ 2 → ∀ q : L.Idx → Prop, q t.1 → ¬q t.2 →
            ∃ e ∈ S, ∃ f ∈ S, q e.1 ∧ ¬q f.1 ∧ ¬Disjoint e.2.2 f.2.2 ∧
              Cluster.Safe a.line g t.1 t.2 Z e ∧ Cluster.Safe a.line g t.1 t.2 Z f) := by
    by_cases use : t ∈ pairs ∧ t.1 ≠ t.2
    · obtain ⟨left,right⟩ := mem_product.mp use.1
      obtain ⟨S,size,valid,pass⟩ := conn t.1 (inside (sub left)) t.2 (inside right) use.2
      exact ⟨S,size,valid,fun _ _ => pass⟩
    · exact ⟨∅,by simp,by simp,fun e ne => False.elim (use ⟨e,ne⟩)⟩
  choose support size valid links using take
  let U := pairs.biUnion support
  have count : U.card ≤ 3*P.card*B := by
    have := card_biUnion_le_card_mul pairs support B (fun t _ => size t)
    rwa [show pairs.card = 3*P.card by rw [show pairs = refs ×ˢ P from rfl,card_product,num]] at this
  refine ⟨⟨refs,num,sub,U,count,?_,?_⟩⟩
  · intro e he
    obtain ⟨t,_,h⟩ := mem_biUnion.mp he
    exact (valid _ _ h).2
  · intro i hi j hj neq Z small q yes no
    have pair : (i,j) ∈ pairs := mem_product.mpr ⟨hi,hj⟩
    obtain ⟨e,he,f,hf,good⟩ := links (i,j) pair neq Z small q yes no
    exact ⟨e,mem_biUnion.mpr ⟨_,pair,he⟩,f,mem_biUnion.mpr ⟨_,pair,hf⟩,good⟩

variable (c : Bridge W P B)

lemma inside : c.body ⊆ a.region := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,_,hb⟩ := mem_biUnion.mp h
    exact (L.node i).inside hb
  obtain ⟨e,he,mem⟩ := mem_biUnion.mp h
  obtain ⟨label,ray⟩ := c.valid e he
  obtain ⟨_,_,inside,_,_⟩ := W.widen _ _ label _ ray
  rcases mem_union.mp mem with old | new
  · exact (mem_union.mp old).elim (fun h => (L.node e.1).inside h) (fun h => inside h)
  · exact (W.trace _ _ label _ ray).1 new

variable [DecidableEq Y]

lemma cover : ∀ i ∈ L.collect P, a.D i ⊆ c.body := by
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact ((L.node j).cover i h).trans (c.child hj)

lemma site_bill (rpos : 1 ≤ r) (large : r ≤ cap)
    (e : Cluster.Occurrence L.Idx Y V) (he : e ∈ c.sites) :
    mass F X a.line (c.attached e) ≤ 8*cap := by
  obtain ⟨label,ray⟩ := c.valid e he
  obtain ⟨_,paid,_,_,cheap⟩ := W.widen _ _ label _ ray
  obtain ⟨_,_,short,_,_⟩ := W.trace _ _ label _ ray
  have one := mass_line a.privateLines F X paid
  have two := mass_card a.privateLines F X e.2.2
  have old : mass F X a.line (L.body e.1) ≤ cap := (L.node e.1).bill
  unfold attached
  exact (mass_union _ _ _ _ _).trans
    ((Nat.add_le_add_right (mass_union _ _ _ _ _) _).trans (by omega))

lemma bill (rpos : 1 ≤ r) (large : r ≤ cap) :
    mass F X a.line c.body ≤ P.card*cap*(8*(3*B+1)) := by
  have one : mass F X a.line (P.biUnion L.body) ≤ P.card*(8*cap) :=
    mass_many (fun i _ => (L.node i).bill.trans (by omega))
  have two : mass F X a.line (c.sites.biUnion c.attached) ≤ 3*P.card*B*(8*cap) :=
    (mass_many (c.site_bill rpos large)).trans (Nat.mul_le_mul_right _ c.bound)
  unfold body
  exact (mass_union _ _ _ _ _).trans ((Nat.add_le_add one two).trans (by apply le_of_eq; ring))

end Bridge

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-!
# Transferring the connection invariant to a packet of groups

A surviving reference line determines a common starting vertex. The cut
of groups reached from this vertex cannot be crossed by a safe passage.
In a singleton group at the receiving end, even a struck line works: its
surviving ray already visits the required bottom segment.
-/

namespace LargeTransversals.Upper.Physical.Network.Bridge

open SimpleGraph Finset

variable {Y V : Type*} [DecidableEq V] [Fintype V] [Fintype Y]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {a : Frame G Y}
    {g cap r B : ℕ} {w : V → ℕ} {L : Layer a F X g cap} {W : Wave L w r}
    {P : Finset L.Idx} (c : Bridge W P B)
    {Z : Finset V} {x p : V} {e : Cluster.Occurrence L.Idx Y V}

private theorem one_label {i : L.Idx} {y z : Y} (single : g = 1)
    (hy : y ∈ L.labels i) (hz : z ∈ L.labels i) : y = z :=
  card_le_one.mp ((L.node i).size.trans single).le y hy z hz

/-- Go from the reached part of a group onto an intact ray, using its
own intact line between the bottom segment and the start of that ray. -/
private theorem depart (he : e ∈ c.sites)
    (reach : a.Reaches c.body Z x (L.labels e.1))
    (intact : Disjoint (a.line e.2.1) Z) (safe : Disjoint e.2.2 Z)
    (hp : p ∈ e.2.2) : Joins G (c.body \ Z) x p := by
  obtain ⟨label, ray⟩ := c.valid e he
  obtain ⟨sub, own, _, connected, _⟩ := W.widen _ _ label _ ray
  obtain ⟨_, conn, _, meets, _⟩ := W.trace _ _ label _ ray
  obtain ⟨q, hq, stem⟩ := reach _ label
  obtain ⟨v, hv, vm⟩ := not_disjoint_iff.mp meets
  have qm := sub (a.short _ ((L.node _).active label) hq)
  have along := Joins.via connected qm vm (c.wider he) (Disjoint.mono_left own intact)
  exact (stem.trans along).trans (Joins.via conn hv hp (c.ray he) safe)

/-- In a larger group an unhit line leads back into the earlier robust
component. At size one only the contact with Q is required. -/
private theorem arrive (hg : 1 ≤ g) (small : Z.card ≤ 2) (he : e ∈ c.sites)
    (stem : Joins G (c.body \ Z) x p) (hp : p ∈ e.2.2)
    (safe : Disjoint e.2.2 Z) (intact : 1 < g → Disjoint (a.line e.2.1) Z) :
    a.Reaches c.body Z x (L.labels e.1) := by
  obtain ⟨label, ray⟩ := c.valid e he
  obtain ⟨_, conn, _, meets, bottom⟩ := W.trace _ _ label _ ray
  rcases hg.eq_or_lt with single | big
  · obtain ⟨q, hq, hQ⟩ := not_disjoint_iff.mp (bottom single.symm)
    intro y hy
    rw [one_label single.symm hy label]
    exact ⟨q, hQ, stem.trans (Joins.via conn hp hq (c.ray he) safe)⟩
  · have free := intact big
    obtain ⟨sub, own, _, connected, _⟩ := W.widen _ _ label _ ray
    obtain ⟨v, hv, vm⟩ := not_disjoint_iff.mp meets
    obtain ⟨q, hq⟩ := a.live _ ((L.node _).active label)
    have dq := a.short _ ((L.node _).active label) hq
    have along := Joins.via connected vm (sub dq) (c.wider he) (Disjoint.mono_left own free)
    have way := (stem.trans (Joins.via conn hp hv (c.ray he) safe)).trans along
    have old := (L.node e.1).robust.rebase (L.node _).cover (L.node _).active
      small label free dq
    exact (old.mono (c.older he)).shift way

private theorem cross {i j : L.Idx} (hg : 1 ≤ g)
    (small : Z.card ≤ 2) (hi : i ∈ c.refs) (hj : j ∈ P)
    {u : Y} (hu : u ∈ L.labels i) (free : Disjoint (a.line u) Z)
    (initial : a.Reaches c.body Z x (L.labels i)) :
    a.Reaches c.body Z x (L.labels j) := by
  let reached := fun k => a.Reaches c.body Z x (L.labels k)
  by_contra no
  have ne : i ≠ j := fun eq => no (eq ▸ initial)
  obtain ⟨e, he, f, hf, yes, notYet, meet, se, sf⟩ :=
    c.cuts i hi j hj ne Z small reached initial no
  obtain ⟨v, ve, vf⟩ := not_disjoint_iff.mp meet
  have intact : Disjoint (a.line e.2.1) Z := by
    rcases hg.eq_or_lt with single | big
    · by_cases eq : e.1 = i
      · have y : e.2.1 ∈ L.labels i := eq ▸ (c.valid e he).1
        rw [one_label single.symm y hu]
        exact free
      · exact se.2 (Or.inr ⟨eq, fun same => no (same ▸ yes)⟩)
    · exact se.2 (Or.inl big)
  have path := c.depart he yes intact se.1 ve
  exact notYet (c.arrive hg small hf path vf sf.1 (fun big => sf.2 (Or.inl big)))

variable [DecidableEq Y]

/-- A packet supplied with the selected occurrences satisfies the same
connection invariant as its individual children. -/
theorem robust (hg : 1 ≤ g) : a.Robust c.body (L.collect P) := by
  intro Z small _
  have enough : Z.card < c.refs.card * g := by rw [c.three]; omega
  obtain ⟨i, hi, y, hy, free⟩ := L.exists_intact enough
  obtain ⟨x, hx, reach⟩ := (L.node i).robust Z small ⟨y, hy, free⟩
  have sub := c.child (c.sub hi)
  refine ⟨x, diff_mono sub hx, ?_⟩
  intro v hv
  obtain ⟨j, hj, vj⟩ := mem_biUnion.mp hv
  exact c.cross hg small hi hj hy free (reach.mono sub) v vj

end LargeTransversals.Upper.Physical.Network.Bridge

end

end

section

noncomputable section

/-! # Combining each full packet into one new group -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    {G : SimpleGraph V} {F : Set (Finset V)} {a : Frame G Y} {X : Finset V}
    {p : Plan} {n b e weight t j : ℕ} {w : V → ℕ}

abbrev Stage (a : Frame G Y) (F : Set (Finset V)) (X : Finset V) (p : Plan) (j : ℕ) :=
  Layer a F X (p.width j) (p.budget j)

namespace Bridge

def next (fit : p.Fits n b e weight t) {L : Stage a F X p j}
    {W : Wave L w (p.radius j)} {P : Finset L.Idx}
    (c : Bridge W P (p.L^10)) (size : P.card = p.d) :
    Node a F X (p.width (j+1)) (p.budget (j+1)) where
  labels := L.collect P
  body := c.body
  size := by rw [L.collect_card,size,p.width_next]
  active := L.collect_sub _
  inside := c.inside
  cover := c.cover
  robust := c.robust (fit.width_pos j)
  bill := by
    rw [p.budget_next,← size]
    exact c.bill (fit.radius_pos j) (p.radius_budget j)

end Bridge

/-- A family of clusters is used only through its size and robust cut
guarantees. Each new group gets its own finite choice of bridges. -/
lemma promote (fit : p.Fits n b e weight t)
    (L : Stage a F X p j) (W : Wave L w (p.radius j))
    (P : Finset (Finset L.Idx)) (sep : (P : Set (Finset L.Idx)).PairwiseDisjoint id)
    (many : Fintype.card L.Idx ≤ 32 * ∑ C ∈ P, C.card)
    (supply : ∀ C ∈ P, p.batch j ≤ p.width j*p.L^2*C.card ∧
        ∀ i ∈ C, ∀ k ∈ C, i ≠ k →
          Cluster.Links L.labels a.line W.rays (p.width j) C (p.L^10) i k) :
    ∃ L' : Stage a F X p (j+1), L.count ≤ 64*(L'.count*p.d) := by
  obtain ⟨R,apart,remain,form⟩ := packets P p.d (by have := fit.d_big; omega) sep many
    (fun C h => fit.cloud_big (supply C h).1)
  have get (Y : R) : Nonempty (Bridge W Y.val (p.L^10)) := by
    obtain ⟨card,C,hC,sub⟩ := form Y.val Y.property
    exact Bridge.make W (fit.d_big.trans_eq card.symm) sub (supply C hC).2
  let next (Y : R) := (Classical.choice (get Y)).next fit (form _ Y.property).1
  let enum := (Finset.equivFinOfCardEq (s:=R) rfl).symm
  refine ⟨⟨R.card,fun i => next (enum i),?_⟩,?_⟩
  · intro i k ne
    exact L.separate (apart (enum i).property (enum k).property
      (fun eq => ne (enum.injective (Subtype.ext eq))))
  · rw [Fintype.card_fin] at remain
    exact remain

end LargeTransversals.Upper.Physical.Network

end

end
