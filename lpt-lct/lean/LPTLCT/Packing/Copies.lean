module

public import LPTLCT.Packing.Cover
public import LPTLCT.Lower.Parameters

@[expose] public section

section

/-!
# A connected example with a prescribed packing number

Take disjoint copies of the same graph. At a vertex of a common minimum
transversal in each copy, add an edge to a new center. All remaining
vertices are leaves at this center.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph
variable {V : Type} {p t : ℕ}

abbrev Space (V : Type) (p t : ℕ) := (Fin p × V) ⊕ Option (Fin t)

def put (t : ℕ) (i : Fin p) : V ↪ Space V p t where
  toFun x := Sum.inl (i,x)
  inj' := by intro x y e; simpa using e

def center : Space V p t := Sum.inr none

def rel (G : SimpleGraph V) (z : V) : Space V p t → Space V p t → Prop
  | .inl (i,x), .inl (j,y) => i = j ∧ G.Adj x y
  | .inl (_,x), .inr none => x = z
  | .inr none, .inl (_,x) => x = z
  | .inr (.some _), .inr none => True
  | .inr none, .inr (.some _) => True
  | _, _ => False

def graph (G : SimpleGraph V) (z : V) (p t : ℕ) : SimpleGraph (Space V p t) where
  Adj := rel G z
  symm := by
    constructor
    rintro (⟨i,x⟩|_|x) (⟨j,y⟩|_|y) <;> simp [rel]
    exact fun e h => ⟨e.symm,h.symm⟩
  loopless := by
    constructor
    rintro (⟨i,x⟩|_|x) <;> simp [rel]

def block [Fintype V] (t : ℕ) (i : Fin p) : Finset (Space V p t) := univ.map (put t i)

def copies (F : Set (Finset V)) (p t : ℕ) : Set (Finset (Space V p t)) :=
  {B | ∃ i : Fin p, ∃ A ∈ F, A.map (put t i) = B}

abbrev both [DecidableEq V] (G : SimpleGraph V) := LongPaths G ∪ LongCycles G

@[simp] theorem put_apply (i : Fin p) (x : V) :
    put t i x = (Sum.inl (i,x) : Space V p t) := rfl

@[simp] theorem inside {G : SimpleGraph V} {z x y : V} {i : Fin p} :
    (graph G z p t).Adj (put t i x) (put t i y) ↔ G.Adj x y :=
  ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

def into (G : SimpleGraph V) (z : V) (t : ℕ) (i : Fin p) : G ↪g graph G z p t where
  toFun := put t i
  inj' := (put t i).injective
  map_rel_iff' := inside

@[simp] theorem mem_block [Fintype V] {u : Space V p t} {i : Fin p} :
    u ∈ block t i ↔ ∃ x : V, put t i x = u := by
  rw [block,mem_map]
  simp only [mem_univ,true_and]

end LargeTransversals.Upper.Packing.Star

end

section

/-! # Reading paths and cycles between one block and the base graph -/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {p t : ℕ} {G : SimpleGraph V}
    {z : V} {i : Fin p}

private theorem map_support (u : List V) :
    u.toFinset.map (put t i) = (u.map (put t i)).toFinset := by
  ext
  simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]

theorem lift_cycle {Q : Route V} (h : Route.Cycle G Q) (z : V) (t : ℕ) (i : Fin p) :
    ∃ R, Route.Cycle (graph G z p t) R ∧ Q.verts.map (put t i) = R.verts := by
  obtain ⟨x,w,hw,rfl⟩ := h
  let f := into G z t i
  refine ⟨_,⟨_,w.map f.toHom,hw.map f.injective,rfl⟩,?_⟩
  simp only [Route.read, Walk.support_map]
  exact map_support _

theorem lift_path {Q : Route V} (h : Route.Path G Q) (z : V) (t : ℕ) (i : Fin p) :
    ∃ R, Route.Path (graph G z p t) R ∧ Q.verts.map (put t i) = R.verts := by
  obtain ⟨x,y,w,hw,rfl⟩ := h
  let f := into G z t i
  refine ⟨_,⟨_,_,w.map f.toHom,hw.map f.injective,rfl⟩,?_⟩
  simp only [Route.read, Walk.support_map]
  exact map_support _

/-- Mapping the walk from the range back into the base and then through
the block embedding retains every vertex, in its original order. -/
private theorem pull_support {x y : Space V p t} (w : (graph G z p t).Walk x y)
    (sub : ∀ v ∈ w.support, v ∈ Set.range (into G z t i)) :
    let f := into G z t i
    let r := w.induce (Set.range f) sub
    (r.map f.isoInduceRange.symm.toHom).support.toFinset.map (put t i) = w.support.toFinset := by
  intro f r
  have inv : put t i ∘ f.isoInduceRange.symm.toHom = Subtype.val := by
    funext u
    exact congrArg Subtype.val (f.isoInduceRange.apply_symm_apply u)
  rw [map_support, Walk.support_map, List.map_map, inv]
  have e := congrArg Walk.support (Walk.map_induce w sub)
  rw [Walk.support_map] at e
  exact congrArg List.toFinset e

variable [Fintype V]

theorem pull_cycle {Q : Route (Space V p t)} (h : Route.Cycle (graph G z p t) Q)
    (sub : Q.verts ⊆ block t i) :
    ∃ R, Route.Cycle G R ∧ R.verts.map (put t i) = Q.verts := by
  obtain ⟨x,w,hw,rfl⟩ := h
  let f := into G z t i
  have hsub : ∀ v ∈ w.support, v ∈ Set.range f :=
    fun _ hv => mem_block.mp (sub (List.mem_toFinset.mpr hv))
  let r := w.induce (Set.range f) hsub
  have simple : r.IsCycle := Walk.IsCycle.of_map
    (f := (SimpleGraph.Embedding.induce (Set.range f)).toHom)
    (by rw [show r = w.induce (Set.range f) hsub from rfl, Walk.map_induce]; exact hw)
  exact ⟨_,⟨_,r.map f.isoInduceRange.symm.toHom,
    simple.map f.isoInduceRange.symm.injective,rfl⟩,pull_support w hsub⟩

theorem pull_path {Q : Route (Space V p t)} (h : Route.Path (graph G z p t) Q)
    (sub : Q.verts ⊆ block t i) :
    ∃ R, Route.Path G R ∧ R.verts.map (put t i) = Q.verts := by
  obtain ⟨x,y,w,hw,rfl⟩ := h
  let f := into G z t i
  have hsub : ∀ v ∈ w.support, v ∈ Set.range f :=
    fun _ hv => mem_block.mp (sub (List.mem_toFinset.mpr hv))
  let r := w.induce (Set.range f) hsub
  have simple : r.IsPath := Walk.IsPath.of_map
    (f := (SimpleGraph.Embedding.induce (Set.range f)).toHom)
    (by rw [show r = w.induce (Set.range f) hsub from rfl, Walk.map_induce]; exact hw)
  exact ⟨_,⟨_,_,r.map f.isoInduceRange.symm.toHom,
    simple.map f.isoInduceRange.symm.injective,rfl⟩,pull_support w hsub⟩

end LargeTransversals.Upper.Packing.Star

end

section

/-!
# The shape of the star of copies

Every copy meets the other side of its separation only at its root.
The internal two-connectivity certificate is obtained by pulling any
deletion back into the original graph.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} {p t : ℕ} {G : SimpleGraph V}

/-- Each copy can be reached through its root. The assertion includes the
case of no copies and the case with no pendant vertices. -/
theorem connected (c : G.Connected) (z : V) (p t : ℕ) : (graph G z p t).Connected := by
  refine (graph G z p t).connected_iff_exists_forall_reachable.mpr ⟨center,?_⟩
  rintro (⟨i,x⟩ | _ | a)
  · have e : (graph G z p t).Adj center (put t i z) := rfl
    exact e.reachable.trans ((c.preconnected z x).map (into G z t i).toHom)
  · exact .rfl
  · exact Adj.reachable (show (graph G z p t).Adj center (.inr (.some a)) from trivial)

/-- Give the new center the opposite color from the old roots, and all
pendant vertices the color of a root. -/
theorem bipartite (b : G.IsBipartite) (z : V) (p t : ℕ) : (graph G z p t).IsBipartite := by
  obtain ⟨f⟩ := b
  let c : Fin 2 := if f z = 0 then 1 else 0
  have diff : f z ≠ c := by
    unfold c
    split <;> simp_all
  let color : Space V p t → Fin 2
    | .inl (_,x) => f x
    | .inr none => c
    | .inr (.some _) => f z
  refine ⟨color,?_⟩
  rintro (⟨i,x⟩ | _ | a) (⟨j,y⟩ | _ | b) h <;>
    simp only [graph,rel] at h
  · exact f.valid h.2
  · subst x
    exact diff
  · subst y
    exact diff.symm
  · exact diff.symm
  · exact diff

variable [DecidableEq V] [Fintype V]

theorem split (G : SimpleGraph V) (z : V) (t : ℕ) (i : Fin p) :
    Split (graph G z p t) (block t i) (insert (put t i z) (block t i)ᶜ) := by
  have side {u v : Space V p t} (e : (graph G z p t).Adj u v)
      (hu : u ∉ insert (put t i z) (block t i)ᶜ) : u ∈ block t i ∧ v ∈ block t i := by
    have h : u ∈ block t i := by
      by_contra no
      exact hu (mem_insert_of_mem (mem_compl.mpr no))
    refine ⟨h,?_⟩
    obtain ⟨x,rfl⟩ := mem_block.mp h
    rcases v with ⟨j,y⟩ | _ | a
    · have eq : i = j := e.1
      subst j
      exact mem_block.mpr ⟨y,rfl⟩
    · have eq : x = z := e
      subst x
      exact (hu (mem_insert_self _ _)).elim
    · contradiction
  constructor
  · intro x
    by_cases hx : x ∈ block t i
    · exact Or.inl hx
    exact Or.inr (mem_insert_of_mem (mem_compl.mpr hx))
  · apply card_le_one_iff.mpr
    intro x y hx hy
    have root {v} (hv : v ∈ block t i ∩ insert (put t i z) (block t i)ᶜ) :
        v = put t i z := by
      obtain ⟨inB,h⟩ := mem_inter.mp hv
      exact (mem_insert.mp h).resolve_right (fun out => mem_compl.mp out inB)
    exact (root hx).trans (root hy).symm
  · intro x y e
    by_cases hx : x ∈ insert (put t i z) (block t i)ᶜ
    · by_cases hy : y ∈ insert (put t i z) (block t i)ᶜ
      · exact Or.inr ⟨hx,hy⟩
      exact Or.inl (side e.symm hy).symm
    exact Or.inl (side e hx)

theorem twoOn (h : TwoConnected G) (z : V) (t : ℕ) (i : Fin p) :
    TwoOn (graph G z p t) (block t i) := by
  have base : TwoOn G univ := twoOn_univ_iff.mpr h
  refine ⟨by rw [block,card_map]; exact base.1,?_⟩
  intro S small
  let cut := univ.filter (fun v : V => put t i v ∈ S)
  have count : cut.card ≤ S.card :=
    card_le_card_of_injOn (put t i) (fun _ hv => (mem_filter.mp hv).2) (put t i).injective.injOn
  intro x hx y hy
  obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
  obtain ⟨my,ny⟩ := mem_sdiff.mp hy
  obtain ⟨u,rfl⟩ := mem_block.mp mx
  obtain ⟨v,rfl⟩ := mem_block.mp my
  obtain ⟨q,hq⟩ := base.2 cut (count.trans_lt small) u
    (mem_sdiff.mpr ⟨mem_univ _,fun a => nx (mem_filter.mp a).2⟩) v
    (mem_sdiff.mpr ⟨mem_univ _,fun a => ny (mem_filter.mp a).2⟩)
  refine ⟨q.map (into G z t i).toHom,?_⟩
  intro w hw
  have hw' : w ∈ (q.map (into G z t i).toHom).support := List.mem_toFinset.mp hw
  rw [Walk.support_map,List.mem_map] at hw'
  obtain ⟨a,ha,rfl⟩ := hw'
  exact mem_sdiff.mpr ⟨mem_block.mpr ⟨a,rfl⟩,fun bad =>
    (mem_sdiff.mp (hq (List.mem_toFinset.mpr ha))).2 (mem_filter.mpr ⟨mem_univ _,bad⟩)⟩

end LargeTransversals.Upper.Packing.Star

end

section

/-!
# Paths and cycles in a star of copies

An edge not incident with the center lies in one copy. A path of length
at least three has two disjoint edges, at least one of this form.
A cycle stays in one copy because deleting the attachment vertex leaves
the rest of the cycle connected.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {p t : ℕ} {G : SimpleGraph V}
    {z : V} {A : Finset (Space V p t)} {i : Fin p} {x y : Space V p t}

omit [DecidableEq V] in
private theorem internal (edge : (graph G z p t).Adj x y)
    (hx : x ≠ center) (hy : y ≠ center) :
    ∃ i : Fin p, x ∈ block t i ∧ y ∈ block t i := by
  rcases x with ⟨j,u⟩ | _ | a <;> rcases y with ⟨l,v⟩ | _ | b <;>
    simp [graph,rel,center] at hx hy edge
  exact ⟨j,mem_block.mpr ⟨u,rfl⟩,mem_block.mpr ⟨v,by rw [edge.1]; rfl⟩⟩

private theorem shared (edge : (graph G z p t).Adj x y)
    (hx : x ∈ A) (hy : y ∈ A) (nx : x ≠ center) (ny : y ≠ center) :
    ∃ i : Fin p, 2 ≤ (A ∩ block t i).card := by
  obtain ⟨j,ax,ay⟩ := internal edge nx ny
  exact ⟨j,one_lt_card.mpr ⟨x,mem_inter.mpr ⟨hx,ax⟩,y,mem_inter.mpr ⟨hy,ay⟩,edge.ne⟩⟩

theorem path_large (w : (graph G z p t).Walk x y)
    (hw : w.IsPath) (len : 3 ≤ w.length) :
    ∃ i : Fin p, 2 ≤ (w.support.toFinset ∩ block t i).card := by
  have mem (n : ℕ) := List.mem_toFinset.mpr (w.getVert_mem_support n)
  by_cases h : ∀ n ≤ 1, w.getVert n ≠ center
  · exact shared (w.adj_getVert_succ (i:=0) (by omega)) (mem 0) (mem 1) (h 0 (by decide)) (h 1 le_rfl)
  push Not at h
  obtain ⟨n,hn,hit⟩ := h
  have clear (a : ℕ) (ha : 2 ≤ a) (upper : a ≤ w.length) : w.getVert a ≠ center := by
    intro eq
    have := hw.getVert_injOn upper (by omega : n ≤ w.length) (eq.trans hit.symm)
    omega
  exact shared (w.adj_getVert_succ (i:=2) len) (mem 2) (mem 3)
    (clear 2 le_rfl (by omega)) (clear 3 (by decide) len)

omit [DecidableEq V] in
private theorem stays (edge : (graph G z p t).Adj x y)
    (xin : x ∈ block t i) (away : x ≠ put t i z) : y ∈ block t i := by
  obtain ⟨u,rfl⟩ := mem_block.mp xin
  rcases y with ⟨j,v⟩ | _ | b <;> simp [graph,rel] at edge
  · exact mem_block.mpr ⟨v,by rw [edge.1]; rfl⟩
  exact (away (congrArg (put t i) edge)).elim

private theorem block_of_two (h : TwoOn (graph G z p t) A)
    (large : 2 ≤ (A ∩ block t i).card) : A ⊆ block t i := by
  let cut := put t i z
  obtain ⟨u,hu,away⟩ := exists_mem_notMem_of_card_lt_card
    (show ({cut} : Finset (Space V p t)).card < (A ∩ block t i).card by
      rw [card_singleton]; exact large)
  intro v hv
  by_cases hit : v = cut
  · exact mem_block.mpr ⟨z,hit.symm⟩
  obtain ⟨q,hq⟩ := h.2 {cut} (by simp) u (mem_sdiff.mpr ⟨(mem_inter.mp hu).1,away⟩)
    v (mem_sdiff.mpr ⟨hv,by simpa only [mem_singleton] using hit⟩)
  have all := walk_propagate q (P := fun w => w ∈ block t i ∧ w ∉ ({cut} : Finset _))
    (fun _ _ e hw out => ⟨stays e hw.1 (fun eq => hw.2 (mem_singleton.mpr eq)),out⟩)
    (subset_sdiff.mp hq).2 ⟨(mem_inter.mp hu).2,away⟩
  exact all.1

theorem contained (w : (graph G z p t).Walk x x) (hw : w.IsCycle) :
    ∃ i : Fin p, w.support.toFinset ⊆ block t i := by
  have h := TwoOn.of_cycle hw
  let c : Space V p t := center
  have two : 1 < (w.support.toFinset \ {c}).card := by
    have bound := card_sdiff_add_card w.support.toFinset {c}
    have lower := card_le_card (subset_union_left (s₁ := w.support.toFinset) (s₂ := {c}))
    rw [card_singleton] at bound
    have := h.1
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
  obtain ⟨q,hq⟩ := h.2 {c} (by simp) u hu v hv
  have hs : q.snd ∈ w.support.toFinset \ {c} :=
    hq (List.mem_toFinset.mpr (q.getVert_mem_support 1))
  obtain ⟨j,hj⟩ := shared (q.adj_snd (Walk.not_nil_of_ne ne))
    (mem_sdiff.mp hu).1 (mem_sdiff.mp hs).1
    (fun eq => (mem_sdiff.mp hu).2 (mem_singleton.mpr eq))
    (fun eq => (mem_sdiff.mp hs).2 (mem_singleton.mpr eq))
  exact ⟨j,block_of_two h hj⟩

end LargeTransversals.Upper.Packing.Star

end

section

/-!
# Packing and hitting on pairwise disjoint copies

A packing selects at most one member per copy of an intersecting family.
A hitting set pays the full transversal number on each copy. The center
and any leaves are irrelevant to both counts.
-/

namespace LargeTransversals.Upper.Packing.Star

open Finset SimpleGraph

variable {V : Type} {p t : ℕ} {F : Set (Finset V)}

private theorem image_separated {i j : Fin p} (ne : i ≠ j) (A B : Finset V) :
    Disjoint (A.map (put t i)) (B.map (put t j)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨x,_,rfl⟩ := mem_map.mp hv
  obtain ⟨y,_,e⟩ := mem_map.mp hv'
  exact ne (congrArg Prod.fst (Sum.inl.inj e)).symm

variable [Fintype V]

theorem copies_number (inter : Intersecting F) (ne : F.Nonempty) (p t : ℕ) :
    number (copies F p t) = p := by
  classical
  apply le_antisymm
  · obtain ⟨P,pack,card⟩ := attained (copies F p t)
    choose ix base entry placed using fun A : ↥P => pack.mem A A.property
    have inj : Function.Injective ix := by
      intro A B eq
      apply Subtype.ext
      by_contra diff
      obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (inter _ (entry A) _ (entry B))
      have xa : put t (ix A) x ∈ A.val := (placed A) ▸ mem_map_of_mem _ hx
      have xb : put t (ix B) x ∈ B.val := (placed B) ▸ mem_map_of_mem _ hx'
      exact Finset.disjoint_left.mp (pack.sep _ A.property _ B.property diff) xa (eq.symm ▸ xb)
    have q := Fintype.card_le_of_injective ix inj
    rwa [Fintype.card_coe,Fintype.card_fin,card] at q
  · obtain ⟨A,hA⟩ := ne
    let copy := fun i : Fin p => A.map (put t i)
    have inj : Function.Injective copy := by
      intro i j eq
      by_contra diff
      obtain ⟨x,hx⟩ := inter.nonempty hA
      have here : put t i x ∈ copy i := mem_map_of_mem _ hx
      have there : put t i x ∈ copy j := eq ▸ here
      exact Finset.disjoint_left.mp (image_separated diff A A) here there
    have good : Pack (copies F p t) (univ.image copy) := by
      constructor
      · intro Q hQ
        obtain ⟨i,_,rfl⟩ := mem_image.mp hQ
        exact ⟨i,A,hA,rfl⟩
      · intro Q hQ R hR diff
        obtain ⟨i,_,rfl⟩ := mem_image.mp hQ
        obtain ⟨j,_,rfl⟩ := mem_image.mp hR
        exact image_separated (fun e => diff (congrArg copy e)) A A
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using good.le

variable [DecidableEq V]

omit [Fintype V] in
private theorem count_copies (f : Fin p → Finset V) :
    (univ.biUnion fun i : Fin p => (f i).map (put t i)).card = ∑ i, (f i).card := by
  rw [card_biUnion (fun i _ j _ ne => image_separated ne _ _)]
  simp only [card_map]

def coverSet (S : Finset V) (p t : ℕ) : Finset (Space V p t) :=
  univ.biUnion fun i : Fin p => S.map (put t i)

omit [Fintype V] in
@[simp] theorem put_mem_coverSet {x : V} {S : Finset V} {i : Fin p} :
    put t i x ∈ coverSet S p t ↔ x ∈ S := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,eq⟩ := mem_map.mp hj
    have e : y = x := congrArg Prod.snd (Sum.inl.inj eq)
    exact e ▸ hy
  · intro hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map_of_mem _ hx⟩

omit [Fintype V] in
@[simp] theorem card_coverSet (S : Finset V) (p t : ℕ) :
    (coverSet S p t).card = p * S.card := by
  rw [coverSet,count_copies (fun _ : Fin p => S)]
  simp

theorem copies_minimum {S : Finset V} {k : ℕ} (h : Pairs.Minimum 1 k F S) (p t : ℕ) :
    Pairs.Minimum 1 (p*k) (copies F p t) (coverSet S p t) := by
  refine ⟨hits_iff.mpr ?_,by rw [card_coverSet,h.2.1],?_⟩
  · rintro _ ⟨i,A,ha,rfl⟩
    obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp (hits_iff.mp h.1 A ha)
    exact not_disjoint_iff.mpr ⟨put t i x,mem_map_of_mem _ hx,put_mem_coverSet.mpr hs⟩
  · intro T hit
    let f := fun i : Fin p => univ.filter fun x : V => put t i x ∈ T
    have local_hit (i : Fin p) : Pairs.Hits 1 F (f i) := by
      apply hits_iff.mpr
      intro A ha
      obtain ⟨v,hv,vt⟩ := not_disjoint_iff.mp
        (hits_iff.mp hit _ ⟨i,A,ha,rfl⟩)
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact not_disjoint_iff.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,vt⟩⟩
    have sub : (univ.biUnion fun i : Fin p => (f i).map (put t i)) ⊆ T := by
      intro v hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hx).2
    calc
      _ = ∑ _i : Fin p, k := by simp
      _ ≤ ∑ i : Fin p, (f i).card := sum_le_sum fun i _ => h.2.2 _ (local_hit i)
      _ = _ := (count_copies (t := t) f).symm
      _ ≤ _ := card_le_card sub

end LargeTransversals.Upper.Packing.Star

end

section

/-!
# Extremal cycles in copies attached to a center

The center and the pendant vertices do not occur on cycles. Projecting
a cycle into its unique block preserves its order. Conversely, every
cycle of the base graph is available with the same order in every block.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {p t : ℕ} {G : SimpleGraph V} {z : V}

/-- Every cycle comes from a cycle of equal order in a single copy. -/
private theorem project {Q : Route (Space V p t)} (cy : Route.Cycle (graph G z p t) Q) :
    ∃ (i : Fin p) (R : Route V), Route.Cycle G R ∧
      R.verts.map (put t i) = Q.verts ∧ R.order = Q.order := by
  have whereQ : ∃ i : Fin p, Q.verts ⊆ block t i := by
    obtain ⟨_,w,hw,rfl⟩ := cy
    exact contained w hw
  obtain ⟨i,sub⟩ := whereQ
  obtain ⟨R,hR,eq⟩ := pull_cycle cy sub
  exact ⟨i,R,hR,eq,by rw [Route.order,Route.order,← eq,card_map]⟩

/-- For any number of blocks, including zero, the longest cycles are
precisely the copies of the longest cycles of the base graph. -/
theorem cycles (G : SimpleGraph V) (z : V) (p t : ℕ) :
    LongCycles (graph G z p t) = copies (LongCycles G) p t := by
  ext A
  constructor
  · rintro ⟨Q,⟨cy,best⟩,rfl⟩
    obtain ⟨i,R,hR,eq,same⟩ := project cy
    refine ⟨i,R.verts,⟨R,⟨hR,?_⟩,rfl⟩,eq⟩
    intro U hU
    obtain ⟨T,hT,up⟩ := lift_cycle hU z t i
    have order : U.order = T.order := by rw [Route.order,Route.order,← up,card_map]
    exact order.trans_le ((best T hT).trans_eq same.symm)
  rintro ⟨i,_,⟨R,⟨cy,best⟩,rfl⟩,rfl⟩
  obtain ⟨Q,hQ,eq⟩ := lift_cycle cy z t i
  refine ⟨Q,⟨hQ,?_⟩,eq⟩
  intro T hT
  obtain ⟨_,U,hU,_,order⟩ := project hT
  have same : R.order = Q.order := by rw [Route.order,Route.order,← eq,card_map]
  exact order.symm.trans_le ((best U hU).trans_eq same)

/-- As soon as there is a block, the construction preserves the girth. -/
theorem girth (hp : 0 < p) (h : (LongCycles G).Nonempty) (z : V) (t : ℕ) :
    (graph G z p t).girth = G.girth := by
  obtain ⟨_,Q,⟨cy,_⟩,_⟩ := h
  have cyclic : ¬ G.IsAcyclic := by
    obtain ⟨_,w,hw,_⟩ := cy
    exact fun ac => ac w hw
  obtain ⟨_,w,hw,short⟩ := exists_girth_eq_length.mpr cyclic
  obtain ⟨R,⟨_,u,hu,rfl⟩,eq⟩ :=
    lift_cycle (Q := Route.read w) ⟨_,w,hw,rfl⟩ z t (⟨0,hp⟩ : Fin p)
  have same : w.length = u.length := by
    rw [← cycle_read_order hw,← cycle_read_order hu,Route.order,Route.order,← eq,card_map]
  have existsCycle : ¬ (graph G z p t).IsAcyclic := fun ac => ac u hu
  refine le_antisymm (hu.girth_le_length.trans_eq (short.trans same).symm) ?_
  obtain ⟨_,q,hq,small⟩ := exists_girth_eq_length.mpr existsCycle
  obtain ⟨_,_,⟨_,v,hv,rfl⟩,_,order⟩ :=
    project (G := G) (z := z) (p := p) (t := t) (Q := Route.read q) ⟨_,q,hq,rfl⟩
  rw [cycle_read_order hv,cycle_read_order hq] at order
  exact hv.girth_le_length.trans_eq (order.trans small.symm)

end LargeTransversals.Upper.Packing.Star

end
