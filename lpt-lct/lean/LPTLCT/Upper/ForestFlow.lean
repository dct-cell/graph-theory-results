module

public import LPTLCT.Upper.Prices
public import LPTLCT.Upper.TreeCuts
public import LPTLCT.Upper.Rail.Detours
public import LPTLCT.Upper.Marks

@[expose] public section

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-!
# Long prefixes and central portions

For a family of expensive links we keep one central connected set and one
reserved prefix at each index. Only the interior of the prefix is reserved.
A bundle consists of fresh connected sets with three compatible prefixes each.
-/

omit [DecidableEq V] in
theorem pick {S : Finset V} (large : m ≤ S.card) :
    ∃ j : Fin m → V, Function.Injective j ∧ ∀ i, j i ∈ S := by
  let e := S.equivFin.symm
  exact ⟨fun i => (e (Fin.castLE large i)).val, fun _ _ h =>
      Fin.ext (congrArg (fun z : Fin S.card => z.val) (e.injective (Subtype.ext h))),fun _ => (e _).property⟩

theorem choose_links {A B : Finset V} (L : Linkage G A B k)
    (R : Link G A B → Prop) [DecidablePred R]
    (size : m ≤ (univ.filter (fun i => R (L.link i))).card) :
    ∃ M : Linkage G A B m, ∀ i, R (M.link i) := by
  obtain ⟨j,inj,in_set⟩ := pick size
  exact ⟨⟨fun i => L.link (j i),fun _ _ ne => L.disjoint (inj.ne ne)⟩,
    fun i => (mem_filter.mp (in_set i)).2⟩

structure Piece (G : SimpleGraph V) (D P : Finset V) (p : ℕ) where
  mid : Finset V
  stem : Link G D mid
  len : stem.p.length = p
  conn : ConnectedOn G mid
  outside : Disjoint mid D
  avoids : Disjoint (stem.verts ∪ mid) P

namespace Piece

variable (b : Piece G D P p)

def body : Finset V := b.stem.verts ∪ b.mid
def reserve : Finset V := (b.stem.verts.erase b.stem.y).erase b.stem.x

theorem stem_sub : b.stem.verts ⊆ b.body := subset_union_left
theorem mid_sub : b.mid ⊆ b.body := subset_union_right
theorem reserve_sub : b.reserve ⊆ b.body :=
  (erase_subset _ _).trans ((erase_subset _ _).trans b.stem_sub)

theorem reserve_size : b.reserve.card ≤ p := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [card_erase_of_mem b.stem.y_mem,b.stem.card_verts,b.len]
  omega

theorem reserve_disjoint : Disjoint b.reserve b.mid := by
  apply Finset.disjoint_left.mpr
  intro v hv hm
  have h := mem_erase.mp (mem_erase.mp hv).2
  exact h.1 (b.stem.right _ hm (Link.mem_verts.mp h.2))

theorem reserve_off : Disjoint b.reserve D := by
  apply Finset.disjoint_left.mpr
  intro v hv hd
  obtain ⟨n,h⟩ := mem_erase.mp hv
  exact n (b.stem.left _ hd (Link.mem_verts.mp (mem_erase.mp h).2))

theorem stem_cover : b.stem.verts ⊆ insert b.stem.x (insert b.stem.y b.reserve) := by
  intro v hv
  by_cases h : v = b.stem.x
  · exact mem_insert.mpr (.inl h)
  by_cases g : v = b.stem.y
  · exact mem_insert_of_mem (mem_insert.mpr (.inl g))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h,mem_erase.mpr ⟨g,hv⟩⟩))

/-- Reinterpret a stem as a link to a connected piece that contains its
last vertex and avoids both the base and its reserved interior. -/
def toSet {C : Finset V} (h : b.stem.y ∈ C) (off : Disjoint C D)
    (clear : Disjoint C b.reserve) : Link G D C where
  x := b.stem.x
  y := b.stem.y
  p := b.stem.p
  hx := b.stem.hx
  hy := h
  isPath := b.stem.isPath
  left := b.stem.left
  right := by
    intro v hv hs
    rcases mem_insert.mp (b.stem_cover (Link.mem_verts.mpr hs)) with eq | hm
    · exact (Finset.disjoint_left.mp off hv (eq.symm ▸ b.stem.hx)).elim
    rcases mem_insert.mp hm with eq | hm
    · exact eq
    · exact (Finset.disjoint_left.mp clear hv hm).elim

end Piece

structure Fan (G : SimpleGraph V) (D P : Finset V) (p : ℕ) where
  row : Fin p → Piece G D P p
  apart : Pairwise fun i j => Disjoint (row i).body (row j).body

namespace Fan

variable (s : Fan G D P p)

def entry (i) := (s.row i).stem.y

def points := univ.image s.entry

def wall := univ.biUnion fun i => (s.row i).reserve

def region [Fintype V] := (D ∪ P ∪ s.wall)ᶜ

theorem entry_mem (i) : s.entry i ∈ (s.row i).mid := (s.row i).stem.hy

theorem entry_inj : Function.Injective s.entry := by
  intro i j eq
  by_contra ne
  exact Finset.disjoint_left.mp (s.apart ne) ((s.row i).mid_sub (s.entry_mem i))
    ((s.row j).mid_sub (eq.symm ▸ s.entry_mem j))

theorem start_inj : Function.Injective fun i => (s.row i).stem.x := by
  intro i j eq
  by_contra ne
  have e : (s.row i).stem.x = (s.row j).stem.x := eq
  exact Finset.disjoint_left.mp (s.apart ne) ((s.row i).stem_sub (s.row i).stem.x_mem)
    ((s.row j).stem_sub (e.symm ▸ (s.row j).stem.x_mem))

theorem reserved {i v} (hv : v ∈ (s.row i).reserve) : v ∈ s.wall :=
  mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

theorem reserve_unique {i j v} (hi : v ∈ (s.row i).reserve)
    (hj : v ∈ (s.row j).reserve) : i = j := by
  by_contra ne
  exact Finset.disjoint_left.mp (s.apart ne) ((s.row i).reserve_sub hi)
    ((s.row j).reserve_sub hj)

theorem wall_size : s.wall.card ≤ p*p := by
  simpa only [wall,card_univ,Fintype.card_fin] using
    card_biUnion_le_card_mul univ (fun i => (s.row i).reserve) p
      (fun i _ => (s.row i).reserve_size)

theorem wall_off : Disjoint s.wall D := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (s.row i).reserve_off hi h

theorem wall_avoids : Disjoint s.wall P := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (s.row i).avoids ((s.row i).reserve_sub hi) h

theorem mid_apart {i j} (ne : i ≠ j) : Disjoint (s.row i).mid (s.row j).mid :=
  (s.apart ne).mono (s.row i).mid_sub (s.row j).mid_sub

theorem mid_away (i) : Disjoint (s.row i).mid s.wall := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  by_cases ne : i = j
  · subst j
    exact Finset.disjoint_left.mp (s.row i).reserve_disjoint hj hv
  · exact Finset.disjoint_left.mp (s.apart ne) ((s.row i).mid_sub hv) ((s.row j).reserve_sub hj)

theorem mid_sub [Fintype V] (i) : (s.row i).mid ⊆ s.region :=
  fun _ hv => mem_compl.mpr (Finset.disjoint_left.mp
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(s.row i).outside,
      (s.row i).avoids.mono_left (s.row i).mid_sub⟩,s.mid_away i⟩) hv)

theorem points_sub [Fintype V] : s.points ⊆ s.region := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact s.mid_sub i (s.entry_mem i)

end Fan

/-- A forbidden configuration consists of t disjoint connected sets,
each with three disjoint compatible long attachments from the base. -/
structure Bundle (s : Fan G D P p) (t : ℕ) where
  core : Fin t → Finset V
  conn : ∀ i, ConnectedOn G (core i)
  outside : ∀ i, Disjoint (core i) D
  avoids : ∀ i, Disjoint (core i) P
  apart : Pairwise fun i j => Disjoint (core i) (core j)
  leaf : Fin t → Fin 3 → Fin p
  inj : Function.Injective fun a : Fin t × Fin 3 => leaf a.1 a.2
  hit : ∀ i b, s.entry (leaf i b) ∈ core i
  good : ∀ i b j, Disjoint (s.row (leaf i b)).reserve (core j)

/-- Cost and interval information carried by the central portions. -/
structure Heavy [Fintype V] (s : Fan G D P p) (F : Set (Finset V))
    {L : Linkage G D P (2*p)} (W : Prices L) : Prop where
  cost : ∀ i, 256*p ≤ h F ∅ (s.row i).mid
  band : ∀ i, ∀ v ∈ (s.row i).mid, p ≤ W.lo v ∧ W.hi v + p ≤ W.value

end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-! # Cutting a high-cost link and retaining the price bands at both ends -/

variable {x y z : V} {F : Set (Finset V)}
variable {L : Linkage G D P k} (W : Prices L)

private theorem position {q : G.Walk x y}
    (chain : q.support.IsChain (fun u v => W.hi u = W.lo v)) :
    W.lo x + q.length ≤ W.lo y ∧ W.hi x + q.length ≤ W.hi y ∧
    ∀ v ∈ q.support, W.lo x ≤ W.lo v ∧ W.hi v ≤ W.hi y := by
  induction q with
  | nil => simp
  | @cons u v w a q ih =>
    rw [Walk.support_cons, ← q.cons_tail_support,List.isChain_cons_cons,
      q.cons_tail_support] at chain
    obtain ⟨low,high,inside⟩ := ih chain.2
    have eq := chain.1
    have h₁ := W.lo_lt_hi u
    have h₂ := W.lo_lt_hi v
    rw [Walk.length_cons]
    refine ⟨by omega,by omega,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hv
    · exact ⟨le_rfl,by omega⟩
    · obtain ⟨l,h⟩ := inside t hv
      exact ⟨by omega,h⟩

private theorem chains {q : G.Walk x y} {r : G.Walk y z}
    (chain : (q.append r).support.IsChain (fun u v => W.hi u = W.lo v)) :
    q.support.IsChain (fun u v => W.hi u = W.lo v) ∧
      r.support.IsChain (fun u v => W.hi u = W.lo v) := by
  constructor
  · rw [Walk.support_append] at chain
    exact chain.left_of_append
  · rw [Walk.support_append_eq_support_dropLast_append] at chain
    exact chain.right_of_append

variable [Fintype V]

/-- The two cuts are made at edge distance p from the respective ends.
The end vertex of the reserved stem is retained by the middle. -/
theorem cut_link (l : Link G D P)
    (chain : l.p.support.IsChain (fun u v => W.hi u = W.lo v))
    (finish : W.hi l.y = W.value)
    (hp : 1 ≤ p) (high : 512*p < h F ∅ l.verts) :
    ∃ b : Piece G D P p, b.body ⊆ l.verts ∧ 256*p ≤ h F ∅ b.mid ∧
      ∀ v ∈ b.mid, p ≤ W.lo v ∧ W.hi v + p ≤ W.value := by
  have lim := high.trans_le (h_le_card F ∅ l.verts)
  rw [l.card_verts] at lim
  let a := l.p.take p
  let rem := l.p.drop p
  let m := rem.length - p
  let b := rem.take m
  let c := rem.drop m
  have la : a.length = p := by
    rw [Walk.take_length]
    exact min_eq_left (by omega)
  have lc : c.length = p := by
    change (rem.drop (rem.length-p)).length = p
    rw [Walk.drop_length]
    have lr : rem.length = l.p.length-p := l.p.drop_length _
    omega
  have pa : a.IsPath := l.isPath.take _
  have pc : c.IsPath := (l.isPath.drop _).drop _
  have eq : l.p = a.append (b.append c) := by
    change l.p = a.append ((rem.take m).append (rem.drop m))
    rw [Walk.append_take_drop_eq]
    exact (l.p.append_take_drop_eq p).symm
  have parts : l.verts = a.support.toFinset ∪ (b.support.toFinset ∪ c.support.toFinset) := by
    exact (congrArg (fun q => q.support.toFinset) eq).trans (by rw [vertices_append,vertices_append])
  rw [eq] at chain
  obtain ⟨ha,tail⟩ := chains W chain
  obtain ⟨hb,hc⟩ := chains W tail
  have low := (position W ha).1
  have top := (position W hc).2.1
  have band : ∀ v ∈ b.support.toFinset, p ≤ W.lo v ∧ W.hi v + p ≤ W.value := by
    intro v hv
    obtain ⟨lv,uv⟩ := (position W hb).2.2 v (List.mem_toFinset.mp hv)
    omega
  have away : Disjoint b.support.toFinset D := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    have := (band v hv).1
    rw [W.source v hd] at this
    omega
  have bmid : 256*p ≤ h F ∅ b.support.toFinset := by
    have small₁ := (h_le_card F ∅ _).trans_eq (path_card pa)
    have small₂ := (h_le_card F ∅ _).trans_eq (path_card pc)
    rw [parts] at high
    have h₁ := h_union_le F ∅ a.support.toFinset (b.support.toFinset ∪ c.support.toFinset)
    have h₂ := h_union_le F ∅ b.support.toFinset c.support.toFinset
    omega
  have sub : a.support.toFinset ∪ b.support.toFinset ⊆ l.verts := by
    rw [parts]
    exact union_subset_union (Subset.refl _) subset_union_left
  have avoids : Disjoint (a.support.toFinset ∪ b.support.toFinset) P := by
    apply Finset.disjoint_left.mpr
    intro v hv hy
    have ge := W.sink v hy
    rcases mem_union.mp hv with hv | hv
    · have up := ((position W ha).2.2 v (List.mem_toFinset.mp hv)).2
      have start := (band _ (List.mem_toFinset.mpr b.start_mem_support)).2
      omega
    · have up := (band v hv).2
      omega
  have simple : (a.append (b.append c)).IsPath := eq ▸ l.isPath
  let j : Link G D b.support.toFinset := {
    x := l.x, y := l.p.getVert p, hx := l.hx,
    hy := List.mem_toFinset.mpr b.start_mem_support, p := a, isPath := pa
    left := fun v hd hv => l.left v hd (Link.mem_verts.mp
      (sub (mem_union_left _ (List.mem_toFinset.mpr hv))))
    right := fun _ hm hv => join_unique simple hv
      ((Walk.mem_support_append_iff b c).mpr (.inl (List.mem_toFinset.mp hm))) }
  exact ⟨⟨_,j,la,walk_connectedOn b,away,avoids⟩,sub,bmid,band⟩

/-- If fewer than half the paths are cheap, reserve the central portions
of p expensive paths. -/
theorem expensive_or_cheap (F : Set (Finset V)) {M : Linkage G D P (2*p)}
    (price : Prices M) (hp : 1 ≤ p) (large : 512*p ≤ f) :
    (∃ H : Linkage G D P p, ∀ i, h F ∅ (H.link i).verts ≤ f) ∨
      ∃ s : Fan G D P p, Heavy s F price := by
  classical
  let cheap (l : Link G D P) := h F ∅ l.verts ≤ f
  by_cases enough : p ≤ (univ.filter fun i => cheap (M.link i)).card
  · exact Or.inl (choose_links M cheap enough)
  right
  have many : p ≤ (univ.filter fun i => ¬cheap (M.link i)).card := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i => cheap (M.link i))
    rw [card_univ,Fintype.card_fin] at h
    omega
  obtain ⟨r,inj,live⟩ := pick many
  have high (i) : 512*p < h F ∅ (M.link (r i)).verts :=
    large.trans_lt (lt_of_not_ge (mem_filter.mp (live i)).2)
  choose row sub cost band using fun i =>
    cut_link price _ (price.tight (r i)) (price.finish (r i)) hp (high i)
  exact ⟨⟨row,fun i j h => (M.disjoint (inj.ne h)).mono (sub i) (sub j)⟩,cost,band⟩

end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-!
# Selecting separated expensive portions

We work with supports in the original graph and use a maximal disjoint
subfamily of the occupied components. At most two entries belong to any
one of these components.
-/

variable [Fintype V] {x y : V} {S C Y : Finset V}

open scoped Classical in
private noncomputable def block (G : SimpleGraph V) (Y : Finset V) (x : V) :=
  univ.filter fun z => ∃ p : G.Walk x z, Disjoint p.support.toFinset Y

private theorem block_mem : y ∈ block G Y x ↔
    ∃ p : G.Walk x y, Disjoint p.support.toFinset Y := by
  classical
  simp [block]

private theorem block_disjoint (G : SimpleGraph V) (Y : Finset V) (x : V) :
    Disjoint (block G Y x) Y := by
  apply Finset.disjoint_left.mpr
  intro z hz
  obtain ⟨p,hp⟩ := block_mem.mp hz
  exact Finset.disjoint_left.mp hp (List.mem_toFinset.mpr p.end_mem_support)

private theorem block_connected (G : SimpleGraph V) (Y : Finset V) (x : V) :
    ConnectedOn G (block G Y x) := by
  apply ConnectedOn.of_root x
  intro z hz
  obtain ⟨p,hp⟩ := block_mem.mp hz
  refine ⟨p,fun v hv => block_mem.mpr ?_⟩
  have h := List.mem_toFinset.mp hv
  exact ⟨p.takeUntil v h,hp.mono_left (fun _ ht =>
    List.mem_toFinset.mpr (p.support_takeUntil_subset_support h (List.mem_toFinset.mp ht)))⟩

private theorem block_self (G : SimpleGraph V) {x : V} (h : x ∉ Y) :
    x ∈ block G Y x :=
  block_mem.mpr ⟨.nil, by simpa using h⟩

private theorem block_contains (h : ConnectedOn G C) (d : Disjoint C Y)
    (touch : ¬Disjoint (block G Y x) C) : C ⊆ block G Y x := by
  obtain ⟨v,hv,vc⟩ := not_disjoint_iff.mp touch
  obtain ⟨p,hp⟩ := block_mem.mp hv
  intro z hz
  obtain ⟨q,hq⟩ := h v vc z hz
  exact block_mem.mpr ⟨p.append q,by
    rw [vertices_append]
    exact disjoint_union_left.mpr ⟨hp,d.mono_left hq⟩⟩

private theorem block_closed (h : x ∈ block G Y y) {z : V} (a : G.Adj x z)
    (hz : z ∉ Y) : z ∈ block G Y y := by
  obtain ⟨p,hp⟩ := block_mem.mp h
  refine block_mem.mpr ⟨p.append (.cons a .nil),?_⟩
  have hx := Finset.disjoint_left.mp hp (List.mem_toFinset.mpr p.end_mem_support)
  rw [vertices_append]
  exact disjoint_union_left.mpr ⟨hp,by simp [hx,hz]⟩

namespace Fan

variable (s : Fan G D P p)

/-- The possible exits from every surviving component. -/
def barrier (S : Finset V) := D ∪ P ∪ s.wall ∪ S

theorem complement (S : Finset V) : (s.barrier S)ᶜ = s.region \ S := by
  ext
  simp [barrier,region,and_assoc]

end Fan

/-- One index per surviving component. -/
structure Zones (s : Fan G D P p) (t : ℕ) where
  cut : Finset V
  small : cut.card ≤ 36*t
  rows : Finset (Fin p)
  count : p ≤ 2*rows.card + 36*t
  zone : Fin p → Finset V
  inner : ∀ i ∈ rows, (s.row i).mid ⊆ zone i
  conn : ∀ i, ConnectedOn G (zone i)
  off : ∀ i, Disjoint (zone i) (s.barrier cut)
  closed : ∀ i, ∀ x ∈ zone i, ∀ y, G.Adj x y → y ∉ s.barrier cut → y ∈ zone i
  apart : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → Disjoint (zone i) (zone j)

namespace Fan

variable (s : Fan G D P p)

omit [Fintype V] in
private theorem live_count (S : Finset V) :
    p ≤ (univ.filter (fun i => Disjoint (s.row i).mid S)).card + S.card := by
  let dead := univ.filter (fun i => ¬ Disjoint (s.row i).mid S)
  have dead_size : dead.card ≤ S.card := by
    have dis : (dead : Set (Fin p)).PairwiseDisjoint (fun i => (s.row i).mid ∩ S) :=
      fun _ _ _ _ ne => Disjoint.mono inter_subset_left inter_subset_left (s.mid_apart ne)
    have upper : (dead.biUnion fun i => (s.row i).mid ∩ S).card ≤ S.card :=
      card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    rw [card_biUnion dis] at upper
    have lower (i) (hi : i ∈ dead) : 1 ≤ ((s.row i).mid ∩ S).card := by
      obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
      exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩
    simpa using (sum_le_sum lower).trans upper
  have eq := card_filter_add_card_filter_not (s := univ) (fun i => Disjoint (s.row i).mid S)
  rw [card_univ,Fintype.card_fin] at eq
  exact le_trans eq.symm.le (Nat.add_le_add_left dead_size _)

theorem select_zones (S : Finset V) (small : S.card ≤ 36*t)
    (sparse : ∀ C : Finset V, C ⊆ s.region \ S → ConnectedOn G C →
      (C ∩ s.points).card < 3) : Nonempty (Zones s t) := by
  classical
  let live := univ.filter (fun i => Disjoint (s.row i).mid S)
  let Z := fun i => block G (s.barrier S) (s.entry i)
  have off (i) : Disjoint (Z i) (s.barrier S) := block_disjoint _ _ _
  have conn (i) : ConnectedOn G (Z i) := block_connected _ _ _
  have inner (i) (hi : i ∈ live) : (s.row i).mid ⊆ Z i := by
    have d : Disjoint (s.row i).mid (s.barrier S) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hv
      have ht : v ∈ s.region \ S :=
        mem_sdiff.mpr ⟨s.mid_sub i hv,Finset.disjoint_left.mp (mem_filter.mp hi).2 hv⟩
      rwa [← s.complement,mem_compl] at ht
    exact block_contains (s.row i).conn d (not_disjoint_iff.mpr
      ⟨_,block_self _ (Finset.disjoint_left.mp d (s.entry_mem i)),s.entry_mem i⟩)
  let pool := live.powerset.filter fun r : Finset (Fin p) => (↑r : Set (Fin p)).PairwiseDisjoint Z
  have live_pool : pool.Nonempty := ⟨∅,by simp [pool]⟩
  obtain ⟨r,hr,best⟩ := exists_max_image pool card live_pool
  obtain ⟨hr',dis⟩ := mem_filter.mp hr
  have sub : r ⊆ live := mem_powerset.mp hr'
  have touch (i) (hi : i ∈ live) : ∃ j ∈ r, ¬Disjoint (Z j) (Z i) := by
    by_contra! no
    have out : i ∉ r := by
      intro hir
      have h := inner i hi (s.entry_mem i)
      exact Finset.disjoint_left.mp (no i hir) h h
    have bigger : insert i r ∈ pool := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩
      intro a ha b hb ne
      have ma : a = i ∨ a ∈ r := mem_insert.mp ha
      have mb : b = i ∨ b ∈ r := mem_insert.mp hb
      rcases ma with eq | aa
      · subst a
        exact (no b (mb.resolve_left ne.symm)).symm
      rcases mb with eq | bb
      · subst b
        exact no a aa
      · exact dis aa bb ne
    have := best _ bigger
    rw [card_insert_of_notMem out] at this
    omega
  have covered : live.image s.entry ⊆ r.biUnion fun i => Z i ∩ s.points := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,touching⟩ := touch i hi
    have incl : Z i ⊆ Z j := block_contains (conn i) (off i) touching
    exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨incl (inner i hi (s.entry_mem i)),
      mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩
  have count : live.card ≤ r.card * 2 := by
    have b := card_le_card covered
    rw [card_image_of_injective _ s.entry_inj] at b
    refine b.trans (card_biUnion_le_card_mul _ _ _ ?_)
    intro i _
    apply Nat.le_of_lt_succ
    apply sparse _ _ (conn i)
    rw [← s.complement]
    exact fun _ h => mem_compl.mpr (Finset.disjoint_left.mp (off i) h)
  have lower : p ≤ live.card + S.card := s.live_count S
  exact ⟨⟨S,small,r,by omega,Z,fun i hi => inner i (sub hi),conn,off,
    fun _ _ hx _ a hy => block_closed hx a hy,
    fun _ hi _ hj ne => dis hi hj ne⟩⟩

theorem bundle_or_zones (t : ℕ) : Nonempty (Bundle s t) ∨ Nonempty (Zones s t) := by
  rcases forest_alternative G s.region s.points s.points_sub t with
    ⟨C,spec,apart⟩ | ⟨S,_,small,sparse⟩
  · left
    choose v vinj term using fun i => pick (spec i).2.2
    choose leaf _ eq using fun i a => mem_image.mp (mem_inter.mp (term i a)).2
    have hit (i a) : s.entry (leaf i a) ∈ C i := (eq i a).symm ▸ (mem_inter.mp (term i a)).1
    have off (i) : Disjoint (C i) (D ∪ P ∪ s.wall) :=
      Finset.disjoint_left.mpr (fun _ hv => mem_compl.mp ((spec i).1 hv))
    refine ⟨⟨C,fun i => (spec i).2.1,fun i => (off i).mono_right
      (subset_union_left.trans subset_union_left),fun i => (off i).mono_right
      (subset_union_right.trans subset_union_left),apart,leaf,?_,hit,?_⟩⟩
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      change leaf i a = leaf j b at h
      have ij : i = j := by
        by_contra ne
        exact Finset.disjoint_left.mp (apart ne) (hit i a) (h.symm ▸ hit j b)
      subst j
      have ab : a = b := vinj i (by rw [← eq i a,← eq i b,h])
      rw [ab]
    · exact fun _ _ j => (off j).symm.mono_left
        (fun _ h => mem_union_right _ (s.reserved h))
  · exact Or.inr (s.select_zones S small sparse)

end Fan
end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-! # Charging the exits of each separated component -/

variable {x y : V} {A B C Y : Finset V}

/-- A path from a component to its boundary stays in that component
up to its very last edge. -/
private theorem through_zone (apart : Disjoint C Y)
    (closed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ Y → y ∈ C)
    {q : G.Walk x y} (path : q.IsPath) (first : x ∈ C) (last : y ∈ Y)
    (end_only : ∀ z ∈ Y, z ∈ q.support → z = y) :
    (∀ z ∈ q.support, z ≠ y → z ∈ C) ∧ ∃ z ∈ C, G.Adj z y := by
  induction q with
  | nil => exact (Finset.disjoint_left.mp apart first last).elim
  | @cons u v w a q ih =>
    by_cases eq : v = w
    · subst w
      cases Walk.isPath_iff_nil.mp path.of_cons
      refine ⟨?_,u,first,a⟩
      intro z hz ne
      rcases List.mem_cons.mp hz with rfl | hz
      · exact first
      · exact (ne (by simpa using hz)).elim
    have hv : v ∈ C := closed u first v a fun hy =>
      eq (end_only v hy (List.mem_cons_of_mem _ q.start_mem_support))
    obtain ⟨interior,edge⟩ := ih path.of_cons hv last
      (fun z hz h => end_only z hz (List.mem_cons_of_mem _ h))
    refine ⟨?_,edge⟩
    intro z hz ne
    rcases List.mem_cons.mp hz with rfl | h
    · exact first
    · exact interior _ h ne

private theorem end_count (M : Linkage G A B m) (T : Finset V) :
    ((univ.image fun i => (M.link i).y) ∩ T).card ≤
      (univ.filter fun i => (M.link i).y ∈ T).card := by
  let e (i) := (M.link i).y
  suffices h : (univ.image e) ∩ T ⊆
      (univ.filter fun i => (M.link i).y ∈ T).image e from
    (card_le_card h).trans card_image_le
  intro z hz
  obtain ⟨h,ht⟩ := mem_inter.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

variable [Fintype V] {s : Fan G D P p} {F : Set (Finset V)}
  {L : Linkage G D P (2*p)} {W : Prices L}

namespace Zones

variable (z : Zones s t)

open scoped Classical in
/-- Neighbors of a component on the reserved interiors. -/
noncomputable def neighbors (i : Fin p) : Finset V :=
  s.wall.filter fun v => ∃ w ∈ z.zone i, G.Adj w v

omit [Fintype V] in
theorem neighbor_iff {i v} :
    v ∈ z.neighbors i ↔ v ∈ s.wall ∧ ∃ w ∈ z.zone i, G.Adj w v := by
  classical
  exact mem_filter

omit [Fintype V] in
theorem inside {i} (hi : i ∈ z.rows)
    (l : Link G (s.row i).mid (s.barrier z.cut)) :
    (∀ v ∈ l.verts, v ≠ l.y → v ∈ z.zone i) ∧ ∃ w ∈ z.zone i, G.Adj w l.y := by
  obtain ⟨sub,edge⟩ := through_zone (z.off i) (z.closed i) l.isPath
    (z.inner i hi l.hx) l.hy l.right
  exact ⟨fun v hv => sub v (Link.mem_verts.mp hv),edge⟩

omit [Fintype V] in
private theorem many_ends {i} (hi : i ∈ z.rows)
    (small : z.cut.card ≤ p) (few : (z.neighbors i).card < 100*p)
    (M : Linkage G (s.row i).mid (s.barrier z.cut) (256*p)) :
    (64*p ≤ (univ.filter fun j => (M.link j).y ∈ D).card) ∨
    (64*p ≤ (univ.filter fun j => (M.link j).y ∈ P).card) := by
  let E := univ.image fun j => (M.link j).y
  have size : E.card = 256*p := by
    rw [card_image_of_injective _ M.y_injective,card_univ,Fintype.card_fin]
  have sub : E ⊆ (E ∩ D) ∪ (E ∩ P) ∪ z.neighbors i ∪ z.cut := by
    intro v hv
    obtain ⟨j,_,eq⟩ := mem_image.mp hv
    subst v
    have hy := (M.link j).hy
    simp only [Fan.barrier,mem_union] at hy
    simp only [mem_union,mem_inter,hv,true_and]
    rcases hy with ((h | h) | h) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (z.neighbor_iff.mpr ⟨h,(z.inside hi (M.link j)).2⟩))
    · exact .inr h
  have a := card_le_card sub
  have b := card_union_le ((E ∩ D) ∪ (E ∩ P) ∪ z.neighbors i) z.cut
  have c := card_union_le ((E ∩ D) ∪ (E ∩ P)) (z.neighbors i)
  have d := card_union_le (E ∩ D) (E ∩ P)
  have l := end_count M D
  have r := end_count M P
  unfold E at *
  omega

private theorem crossing_volume (heavy : Heavy s F W) {i} (hi : i ∈ z.rows)
    (M : Linkage G (s.row i).mid (s.barrier z.cut) (64*p))
    (all : (∀ j, (M.link j).y ∈ D) ∨ (∀ j, (M.link j).y ∈ P)) :
    (64*p - 2*p)*p ≤ (z.zone i).card + 64*p := by
  have inside := fun j => (z.inside hi (M.link j)).1
  have span : p ≤ W.value := by
    have := (heavy.band i _ (s.entry_mem i)).2
    omega
  rcases all with all | all
  · have h := W.crossings_region (a := 0) (b := p) M (fun j => Or.inr
      ⟨(W.source _ (all j)).le,((heavy.band i _ (M.link j).hx).1).trans
        (W.lo_lt_hi _).le⟩) inside
    simpa only [Nat.sub_zero] using h
  · have first (j) : W.lo (M.link j).x ≤ W.value-p := by
      have := (heavy.band i _ (M.link j).hx).2
      have := W.lo_lt_hi (M.link j).x
      omega
    have h := W.crossings_region (a := W.value-p) (b := W.value) M
      (fun j => Or.inl ⟨first j,W.sink _ (all j)⟩) inside
    rwa [Nat.sub_sub_self span] at h

private theorem large_zone (heavy : Heavy s F W) (int : Intersecting F)
    (conn : ∀ A ∈ F, ConnectedOn G A) (fp : P ∈ F)
    (hp : 2 ≤ p) (small : z.cut.card ≤ p) {i} (hi : i ∈ z.rows)
    (few : (z.neighbors i).card < 100*p) : 16*p^2 ≤ (z.zone i).card := by
  have sub : P ⊆ s.barrier z.cut :=
    subset_union_right.trans (subset_union_left.trans subset_union_left)
  have right := h_mono F ∅ sub
  rw [int.h_eq fp] at right
  obtain ⟨M⟩ := int.links conn (heavy.cost i)
    (((heavy.cost i).trans (h_le_τ _ _ _)).trans right)
  have h : (64*p-2*p)*p ≤ (z.zone i).card + 64*p := by
    rcases z.many_ends hi small few M with h | h
    · obtain ⟨N,all⟩ := choose_links M (fun l => l.y ∈ D) h
      exact z.crossing_volume heavy hi N (Or.inl all)
    · obtain ⟨N,all⟩ := choose_links M (fun l => l.y ∈ P) h
      exact z.crossing_volume heavy hi N (Or.inr all)
  rw [show 64*p-2*p = 62*p by omega] at h
  nlinarith only [h,Nat.mul_le_mul_right p hp,Nat.zero_le p]

/-- Unless the price bands alone force cubic volume, at least a quarter
of the original number of indices have many distinct exits on the wall. -/
theorem many_neighbors (heavy : Heavy s F W) (int : Intersecting F)
    (conn : ∀ A ∈ F, ConnectedOn G A) (fp : P ∈ F)
    (ht : 1 ≤ t) (narrow : 1000*t ≤ p) (volume : Fintype.card V < p^3) :
    p ≤ 4 * (z.rows.filter (fun i => 100*p ≤ (z.neighbors i).card)).card := by
  by_contra! no
  let poor := z.rows.filter (fun i => ¬100*p ≤ (z.neighbors i).card)
  have number : p ≤ poor.card * 16 := by
    have eq := card_filter_add_card_filter_not (s := z.rows)
      (fun i => 100*p ≤ (z.neighbors i).card)
    have := z.count
    unfold poor
    omega
  have sub : poor ⊆ z.rows := filter_subset _ _
  have dis : (↑poor : Set _).PairwiseDisjoint z.zone :=
    fun _ ha _ hb ne => z.apart _ (sub ha) _ (sub hb) ne
  have sum := card_le_univ (poor.biUnion z.zone)
  rw [card_biUnion dis] at sum
  have lb (i) (hi : i ∈ poor) : 16*p^2 ≤ (z.zone i).card :=
    z.large_zone heavy int conn fp (by omega) (z.small.trans (by omega))
      (sub hi) (lt_of_not_ge (mem_filter.mp hi).2)
  have bound := (sum_le_sum lb).trans sum
  rw [sum_const,smul_eq_mul,← Nat.mul_assoc] at bound
  have cubic := (Nat.mul_le_mul_right (p^2) number).trans bound
  rw [← pow_succ'] at cubic
  exact volume.not_ge cubic

end Zones
end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-! # Turning many contacts with the reserved wall into disjoint bundles -/

variable {s : Fan G D P p} {F : Set (Finset V)}
  {L : Linkage G D P (2*p)} {W : Prices L}

namespace Zones

variable (z : Zones s t)

theorem wall_disjoint (i) : Disjoint (z.zone i) s.wall :=
  (z.off i).mono_right (subset_union_right.trans subset_union_left)

private theorem build (hub : Fin t → V) (leaf : Fin t → Fin 3 → Fin p)
    (hub_inj : Function.Injective hub)
    (leaf_inj : Function.Injective (fun a : Fin t × Fin 3 => leaf a.1 a.2))
    (belongs : ∀ i a, leaf i a ∈ z.rows)
    (edge : ∀ i a, hub i ∈ z.neighbors (leaf i a))
    (clear : ∀ i a j, hub j ∉ (s.row (leaf i a)).reserve) : Nonempty (Bundle s t) := by
  let C (i) := insert (hub i) (univ.biUnion fun a => z.zone (leaf i a))
  have mem (i v) : v ∈ C i ↔ v = hub i ∨ ∃ a, v ∈ z.zone (leaf i a) := by
    simp [C]
  have hub_wall (i) : hub i ∈ s.wall := (z.neighbor_iff.mp (edge i 0)).1
  have contains (i a) : z.zone (leaf i a) ⊆ C i :=
    fun _ hv => (mem i _).mpr (.inr ⟨a,hv⟩)
  have off (i) : Disjoint (C i) (D ∪ P) := by
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases (mem i v).mp hv with rfl | ⟨a,h⟩
    · exact Finset.disjoint_left.mp (disjoint_union_right.mpr
        ⟨s.wall_off,s.wall_avoids⟩) (hub_wall i)
    · exact Finset.disjoint_left.mp ((z.off _).mono_right
        (subset_union_left.trans subset_union_left)) h
  refine ⟨⟨C,?_,fun i => (off i).mono_right subset_union_left,
    fun i => (off i).mono_right subset_union_right,?_,leaf,leaf_inj,?_,?_⟩⟩
  · intro i
    apply ConnectedOn.of_root (hub i)
    intro v hv
    rcases (mem i v).mp hv with rfl | ⟨a,ha⟩
    · exact ⟨.nil,by simpa using hv⟩
    · obtain ⟨_,u,hu,adj⟩ := z.neighbor_iff.mp (edge i a)
      obtain ⟨q,hq⟩ := z.conn (leaf i a) _ hu _ ha
      refine ⟨.cons adj.symm q,?_⟩
      rw [Walk.support_cons,List.toFinset_cons]
      exact insert_subset (mem_insert_self _ _) (hq.trans (contains i a))
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases (mem i v).mp hv with eq | ⟨a,ha⟩ <;> rcases (mem j v).mp hw with eq' | ⟨b,hb⟩
    · exact ne (hub_inj (eq.symm.trans eq'))
    · exact Finset.disjoint_left.mp (z.wall_disjoint _) hb (eq.symm ▸ hub_wall i)
    · exact Finset.disjoint_left.mp (z.wall_disjoint _) ha (eq'.symm ▸ hub_wall j)
    · have neq : leaf i a ≠ leaf j b := fun h =>
        ne (congrArg Prod.fst (leaf_inj (show (fun z : Fin t × Fin 3 => leaf z.1 z.2) (i,a) =
          (fun z : Fin t × Fin 3 => leaf z.1 z.2) (j,b) from h)))
      exact Finset.disjoint_left.mp (z.apart _ (belongs i a) _ (belongs j b) neq) ha hb
  · exact fun i a => contains i a (z.inner _ (belongs i a) (s.entry_mem _))
  · intro i a j
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases (mem j v).mp hw with eq | ⟨b,hb⟩
    · exact clear i a j (eq ▸ hv)
    · exact Finset.disjoint_left.mp (z.wall_disjoint _) hb (s.reserved hv)

variable [Fintype V]

include z in
theorem bundle (heavy : Heavy s F W) (int : Intersecting F)
    (conn : ∀ A ∈ F, ConnectedOn G A) (fp : P ∈ F)
    (ht : 1 ≤ t) (narrow : 1000*t ≤ p) (volume : Fintype.card V < p^3) :
    Nonempty (Bundle s t) := by
  let U (i) := (s.row i).reserve
  let rich := z.rows.filter (fun i => 100*p ≤ (z.neighbors i).card)
  have many : p ≤ 4*rich.card := z.many_neighbors heavy int conn fp ht narrow volume
  have dis : Pairwise fun i j => Disjoint (U i) (U j) :=
    fun i j ne => (s.apart ne).mono (s.row i).reserve_sub (s.row j).reserve_sub
  obtain ⟨hub,leaf,hi,li,good,edge,clear⟩ := three_stars ht narrow rich many U dis
    (fun i => (s.row i).reserve_size) z.neighbors (fun _ _ _ hv => (z.neighbor_iff.mp hv).1)
    (fun _ h => (mem_filter.mp h).2)
  exact z.build hub leaf hi li (fun i a => (mem_filter.mp (good i a)).1) edge clear

end Zones

/-- Both outcomes of the forest dichotomy force triples with long
attachments. The second outcome uses price clipping and the star packing. -/
theorem Heavy.bundle [Fintype V] (heavy : Heavy s F W) (int : Intersecting F)
    (conn : ∀ A ∈ F, ConnectedOn G A) (fp : P ∈ F)
    (ht : 1 ≤ t) (narrow : 1000*t ≤ p) (volume : Fintype.card V < p^3) :
    Nonempty (Bundle s t) := by
  rcases s.bundle_or_zones t with yes | yes
  · exact yes
  obtain ⟨z⟩ := yes
  exact z.bundle heavy int conn fp ht narrow volume

end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

namespace ForestFlow

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {D P X : Finset V}
  {p t r f k m : ℕ}

/-! # Three compatible stems at each detour on an opened cycle -/

namespace Bundle

variable {s : Fan G D P p} (B : Bundle s t) {x y : V}

def outer (i : Fin t) : Finset V :=
  B.core i ∪ univ.biUnion (fun a => (s.row (B.leaf i a)).reserve)

theorem off (i) : Disjoint (B.outer i) D := by
  refine disjoint_union_left.mpr ⟨B.outside i,?_⟩
  exact s.wall_off.mono_left (biUnion_subset.mpr (fun _ _ _ hv => s.reserved hv))

theorem clear (i) : Disjoint (B.outer i) P := by
  refine disjoint_union_left.mpr ⟨B.avoids i,?_⟩
  exact s.wall_avoids.mono_left (biUnion_subset.mpr (fun _ _ _ hv => s.reserved hv))

theorem outer_apart {i j} (ne : i ≠ j) : Disjoint (B.outer i) (B.outer j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
  · exact Finset.disjoint_left.mp (B.apart ne) hv hw
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hw
    exact Finset.disjoint_left.mp (B.good j a i) ha hv
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (B.good i a j) ha hw
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hw
    have eq : (i,a) = (j,b) := B.inj (s.reserve_unique ha hb)
    exact ne (congrArg Prod.fst eq)

/-- The same stem, viewed as a link to the new detour. -/
def leg (i : Fin t) (a : Fin 3) : Link G D (B.core i) :=
  (s.row (B.leaf i a)).toSet (B.hit i a) (B.outside i) (B.good i a i).symm

theorem leg_disjoint {i} {a b} (ne : a ≠ b) :
    Disjoint (B.leg i a).verts (B.leg i b).verts := by
  have leaf_ne : B.leaf i a ≠ B.leaf i b := by
    intro eq
    have h : (i,a) = (i,b) := B.inj eq
    exact ne (congrArg Prod.snd h)
  exact (s.apart leaf_ne).mono (s.row _).stem_sub (s.row _).stem_sub

theorem leg_sub (i a) : (B.leg i a).verts ⊆ insert (B.leg i a).x (B.outer i) := by
  apply (s.row (B.leaf i a)).stem_cover.trans
  refine insert_subset_insert _ (insert_subset (mem_union_left _ (B.hit i a)) ?_)
  exact fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,hv⟩)

theorem link_detour (i a b) (ne : a ≠ b) :
    ∃ Q : G.Walk (B.leg i a).x (B.leg i b).x, Q.IsPath ∧ p ≤ Q.length ∧
      Q.support.toFinset ⊆ insert (B.leg i a).x (insert (B.leg i b).x (B.outer i)) := by
  obtain ⟨q,hq,sub⟩ := (B.conn i).path (B.leg i a).hy (B.leg i b).hy
  refine ⟨(B.leg i a).across (B.leg i b) q,Link.across_path (B.leg_disjoint ne) hq sub,?_,?_⟩
  · rw [Link.length_across]
    have h : (B.leg i a).p.length = p := (s.row (B.leaf i a)).len
    omega
  · rw [Link.vertices_across]
    refine union_subset (union_subset ?_ ?_) ?_
    · exact (B.leg_sub i a).trans (insert_subset_insert _ (subset_insert _ _))
    · exact sub.trans (subset_union_left.trans
        ((subset_insert _ _).trans (subset_insert _ _)))
    · exact (B.leg_sub i b).trans (subset_insert _ _)

/-- All detours of one bundle, with only the original circle left unprotected. -/
def detours (I : G.Walk x y) (he : I.support.toFinset = D) :
    Rail.Detours I (Fin t) 3 p where
  contact i a := (B.leg i a).x
  inj := fun _ _ e => B.inj (s.start_inj e)
  onPath i a := List.mem_toFinset.mp (he.symm ▸ (B.leg i a).hx)
  outer := B.outer
  off i := he.symm ▸ B.off i
  apart _ _ ne := B.outer_apart ne
  route := B.link_detour

theorem allowed_clear (I : G.Walk x y) (he : I.support.toFinset = D) (miss : Disjoint D P) :
    Disjoint (B.detours I he).allowed P := by
  refine disjoint_union_left.mpr ⟨he.symm ▸ miss,?_⟩
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact Finset.disjoint_left.mp (B.clear i) hi hv'

include B in
/-- A bundle on a cycle forces another cycle with the same two adjacent
base vertices. Only the connecting paths need be disjoint; the two cycles
may share any number of additional vertices. -/
theorem long_cycle [Fintype V] {ε c : ℝ} (rail : Rail.Three ε c)
    (d : G.Walk x x) (hd : d.IsCycle) (he : d.support.toFinset = D) (miss : Disjoint D P)
    (big : ∀ l : ℕ, c * (p : ℝ) * t ≤ (t : ℝ) ^ ε * l → 2 ≤ l) :
    ∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ Disjoint P q.support.toFinset ∧
      2 ≤ (D ∩ q.support.toFinset).card ∧
      c * (p : ℝ) * t ≤ (t : ℝ) ^ ε * (q.length - 1 : ℕ) := by
  have base := (cycle_open hd).trans he
  obtain ⟨r,simple,allowed,size⟩ :=
    rail hd.isPath_tail (show Fintype.card (Fin t) ≤ t by simp) (B.detours d.tail base)
  rw [Fintype.card_fin] at size
  have edge := d.adj_snd hd.not_nil
  have hr := big r.length size
  let q := r.append edge.toWalk
  have cyc : q.IsCycle := by
    apply close_cycle simple edge.isPath_toWalk (.inl hr)
    intro z _ hz
    have hz' : z = x ∨ z = d.snd := by simpa using hz
    exact hz'.symm
  have ds : d.snd ∈ D := base ▸ List.mem_toFinset.mpr d.tail.start_mem_support
  have dx : x ∈ D := he ▸ List.mem_toFinset.mpr d.start_mem_support
  have sub : edge.toWalk.support.toFinset ⊆ D := by
    simpa using (show ({x,d.snd} : Finset V) ⊆ D from
      insert_subset dx (singleton_subset_iff.mpr ds))
  refine ⟨d.snd,q,cyc,?_,?_,?_⟩
  · have dr := (B.allowed_clear d.tail base miss).mono_left allowed
    rw [show q.support.toFinset = _ from vertices_append r edge.toWalk]
    exact (disjoint_union_left.mpr ⟨dr,miss.mono_left sub⟩).symm
  · have both : ({x,d.snd} : Finset V) ⊆ D ∩ q.support.toFinset := by
      rw [show q.support.toFinset = _ from vertices_append r edge.toWalk]
      have a : x ∈ r.support.toFinset := List.mem_toFinset.mpr r.end_mem_support
      have b : d.snd ∈ r.support.toFinset := List.mem_toFinset.mpr r.start_mem_support
      exact insert_subset (mem_inter.mpr ⟨dx,mem_union_left _ a⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨ds,mem_union_left _ b⟩))
    exact (card_pair edge.ne).symm.trans_le (card_le_card both)
  · simpa [q] using size

end Bundle
end ForestFlow
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph Pairs

/-!
# Disjoint connections of small transversal cost

The initial system has twice the target size p. If at least p connections
are expensive we protect their first p edges. A forest packing, or its
separator together with price clipping, produces t detours on the base
cycle. Three attachments per detour suffice.
-/

/-- Numerical hypotheses for the disjoint-link lemma. The size variable n
counts vertices and ℓ bounds member orders up to one. -/
structure FlowFits (k n ℓ σ r p f t : ℕ) (ε c : ℝ) : Prop where
  positive : 1 ≤ t
  narrow : 1000*t ≤ p
  supply : 2*p ≤ (r+1)/2
  budget : 512*p ≤ f
  volume : n < p^3
  marks : k ≤ 6000*r
  small : 10^9*n < k^3
  long : ∀ l : ℕ, c * (p : ℝ) * t ≤ (t : ℝ)^ε * l →
    2 ≤ l ∧ 8*σ ≤ l ∧ 4*ℓ < k*l

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {r p f t ℓ σ : ℕ} {ε c : ℝ}

/-- There are p disjoint cheap links from a marked cycle to a missed family member. -/
theorem low_cost_links (rail : Rail.Three ε c) (int : Intersecting F)
    (minX : Minimum 1 (τ F) F X) (deficit : ∀ A ∈ F, Deficit G A σ)
    (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (fit : FlowFits (τ F) (Fintype.card V) ℓ σ r p f t ε c)
    (x : V) (d : G.Walk x x) (hd : d.IsCycle) (marked : Marked G d.support.toFinset X r)
    (P : Finset V) (fp : P ∈ F) (miss : Disjoint d.support.toFinset P) :
    ∃ L : Linkage G d.support.toFinset P p, ∀ i, h F ∅ (L.link i).verts ≤ f := by
  have conn : ∀ A ∈ F, ConnectedOn G A := fun _ h => (deficit _ h).connectedOn
  obtain ⟨M⟩ := marked.member_links int conn minX fp
  obtain ⟨L,⟨W⟩⟩ := priced_linkage (M.marked.weaken fit.supply).linkage
  have pos : 1 ≤ p := le_trans (le_trans fit.positive (by omega : t ≤ 1000*t)) fit.narrow
  rcases ForestFlow.expensive_or_cheap F W pos fit.budget with cheap | ⟨s,heavy⟩
  · exact cheap
  obtain ⟨B⟩ := heavy.bundle int conn fp fit.positive fit.narrow fit.volume
  obtain ⟨v,q,cyc,clear,common,bound⟩ := B.long_cycle rail d hd rfl miss
    (fun l hl => (fit.long l hl).1)
  obtain ⟨_,large,improve⟩ := fit.long (q.length-1) bound
  have old := TwoOn.of_cycle hd
  have cap := old.marked_extension fp miss.symm marked int minX deficit size fit.marks fit.small
    cyc clear common (large.trans (Nat.sub_le _ _))
  exact (improve.not_ge ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans cap)).elim

/-- The specialization for an intersecting family of longest paths or
cycles, using the ambient order as length bound. -/
theorem low_cost_links_exact (rail : Rail.Three ε c) (int : Intersecting F)
    (minX : Minimum 1 (τ F) F X) (deficit : ∀ A ∈ F, Deficit G A 0)
    (fit : FlowFits (τ F) (Fintype.card V) (Fintype.card V) 0 r p f t ε c)
    (x : V) (d : G.Walk x x) (hd : d.IsCycle) (marked : Marked G d.support.toFinset X r)
    (P : Finset V) (fp : P ∈ F) (miss : Disjoint d.support.toFinset P) :
    ∃ L : Linkage G d.support.toFinset P p, ∀ i, h F ∅ (L.link i).verts ≤ f :=
  low_cost_links rail int minX deficit
    (fun A _ => (card_le_univ A).trans (Nat.le_succ _)) fit x d hd marked P fp miss

end LargeTransversals.Upper

end
