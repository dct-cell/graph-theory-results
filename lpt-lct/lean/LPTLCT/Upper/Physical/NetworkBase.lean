module

public import LPTLCT.Upper.Physical.Lines

@[expose] public section

section

noncomputable section

/-!
# Section 10. The finite specification of the relay construction

All inequalities are integer inequalities. The logarithmic parameter
in this lemma can be chosen to bound the sizes of all sample spaces.
M is the budget per label before paying for the three lines at the end.
-/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset

structure Plan where
  L : ℕ
  u : ℕ
  d : ℕ
  J : ℕ
  K : ℕ
  M : ℕ

namespace Plan

variable (a : Plan)

/-- Label count in a group at the last level. -/
def limit : ℕ := a.d ^ a.J

/-- Loss factor in the support budget at a level. -/
def step : ℕ := 8*(3*a.L^10 + 1)

structure Fits (a : Plan) (n b eligible weight length : ℕ) : Prop where
  log : 256 ≤ a.L
  scale : a.L^32 ≤ a.u
  packet : a.L^32 ≤ a.d
  want : 1 ≤ a.K
  volume : (n+1)^2 ≤ 2^a.L
  occurrences : b*a.u*a.limit ≤ 2^a.L
  weightBound : 400*64^a.J*a.d*a.L^2*weight ≤ eligible*a.u^2
  temporary : a.u*a.step^(a.J+1) ≤ a.M
  cheap : 4*a.u + 1 ≤ a.M
  whole : length+1 ≤ a.M*a.limit
  enough : 8*a.K*a.M ≤ eligible

end Plan

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A E : Finset V} {b : ℕ}

/-- The linkage uses only vertices in the named support, without changing
the ambient graph. -/
def Within (G : SimpleGraph V) (X Y U : Finset V) (k : ℕ) : Prop :=
  ∃ L : Linkage G X Y k, L.verts ⊆ U

/-- A private terminal segment lying in a group body, with the leaf omitted,
and a subinterval admitting three disjoint connections to the sources. -/
def Channel (l : Link G A E) (H : Finset V) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b < l.p.length ∧
    walkSpan l.p a (l.p.length-1) ⊆ H ∧ Within G (walkSpan l.p a b) (A ∩ H) H 3

/-- The body omits all leaves. They may be attached only when used, so
discarding any unselected terminals has no effect on the stated linkages. -/
structure Service (lines : Linkage G A E b) (labels : Finset (Fin b)) (H : Finset V) : Prop where
  live : labels.Nonempty
  connected : ConnectedOn G H
  meets : ∀ j ∈ labels, ¬ Disjoint (lines.link j).verts H
  kind : (labels.card = 1 ∧ ∀ j ∈ labels,
      (lines.link j).verts.erase (lines.link j).y ⊆ H) ∨
    (∀ j ∈ labels, Channel (lines.link j) H)
  three : ∀ X ⊆ labels, X.card ≤ 3 →
    let leaves := X.image (fun j => (lines.link j).y)
    Within G leaves (A ∩ H) (H ∪ leaves) X.card

variable [Fintype V] {F : Set (Finset V)} {D : Finset V} {m s L T : ℕ}
    {R : Search.Field G F D m s L}

/-- Output of the group selection lemma at one donor row. -/
structure Package (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Plan) where
  W : Finset (Fin b)
  sub : W ⊆ eligible
  count : W.card = a.K
  groups : Finset (Finset (Fin b))
  cover : groups.biUnion id = W
  separate : (groups : Set (Finset (Fin b))).PairwiseDisjoint id
  small : ∀ C ∈ groups, C.card ≤ a.limit
  body : Finset (Fin b) → Finset V
  disjoint : (groups : Set (Finset (Fin b))).PairwiseDisjoint body
  inside : ∀ C ∈ groups, body C ⊆ (R.row i).C \ S₀
  starts : ∀ C ∈ groups, body C ∩ (R.row i).A ⊆ eligible.image (fun j => (P.path i j).x)
  serves : ∀ C ∈ groups, Service (P.lines i) C (body C)
  cost : h F (avoid (R.row i)) (groups.biUnion body) ≤
    S₀.card + b + 4*a.M*(a.K+a.limit)

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Paying separately for the cost and the lines spoiled by a support -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {Y V : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq V]
    {line : Y → Finset V} {U W : Finset V}

def touched (line : Y → Finset V) (U : Finset V) :=
  univ.filter fun y => ¬Disjoint (line y) U

omit [DecidableEq Y] in
@[simp] lemma mem_touched {y : Y} : y ∈ touched line U ↔ ¬Disjoint (line y) U := by
  simp [touched]

omit [DecidableEq Y] in
lemma touched_mono (line : Y → Finset V) (sub : U ⊆ W) : touched line U ⊆ touched line W :=
  fun _ h => mem_touched.mpr (fun d => mem_touched.mp h (Disjoint.mono_right sub d))

lemma touched_union (line : Y → Finset V) (U W : Finset V) :
    touched line (U ∪ W) = touched line U ∪ touched line W := by
  ext y
  simp only [mem_touched,mem_union,Finset.disjoint_union_right]
  tauto

omit [DecidableEq Y] in
lemma touched_bound (privateLines : Pairwise fun i j => Disjoint (line i) (line j)) (U : Finset V) :
    (touched line U).card ≤ U.card := by
  let T := touched line U
  have pick (i : T) : ∃ x : U, x.val ∈ line i.val := by
    obtain ⟨x,hx,hu⟩ := Finset.not_disjoint_iff.mp (mem_touched.mp i.property)
    exact ⟨⟨x,hu⟩,hx⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (privateLines (fun h => ne (Subtype.ext h))) (hf i)
      (by rw [eq]; exact hf j)
  have count := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_coe,T] using count

omit [DecidableEq Y] [DecidableEq V] in
lemma intact_label (privateLines : Pairwise fun i j => Disjoint (line i) (line j))
    {tags : Finset Y} {Z : Finset V} (small : Z.card < tags.card) :
    ∃ y ∈ tags, Disjoint (line y) Z := by
  obtain ⟨y,hy,off⟩ := exists_mem_notMem_of_card_lt_card
    ((touched_bound privateLines Z).trans_lt small)
  exact ⟨y,hy,of_not_not (fun h => off (mem_touched.mpr h))⟩

variable [Fintype V] {F : Set (Finset V)} {X : Finset V}

def mass (F : Set (Finset V)) (X : Finset V) (line : Y → Finset V) (U : Finset V) : ℕ :=
  h F X U + (touched line U).card

omit [DecidableEq Y] in
lemma mass_mono (F : Set (Finset V)) (X : Finset V) (line : Y → Finset V)
    (sub : U ⊆ W) : mass F X line U ≤ mass F X line W :=
  Nat.add_le_add (h_mono _ _ sub) (card_le_card (touched_mono _ sub))

omit [DecidableEq Y] in
lemma mass_card (privateLines : Pairwise fun i j => Disjoint (line i) (line j))
    (F : Set (Finset V)) (X U : Finset V) :
    mass F X line U ≤ 2*U.card := by
  rw [mass,two_mul]
  exact Nat.add_le_add (h_le_card _ _ _) (touched_bound privateLines U)

lemma mass_line (privateLines : Pairwise fun i j => Disjoint (line i) (line j))
    (F : Set (Finset V)) (X : Finset V) {i : Y} (sub : U ⊆ line i) :
    mass F X line U ≤ h F X U + 1 := by
  have few : touched line U ⊆ {i} := by
    intro j hj
    rw [mem_singleton]
    by_contra diff
    exact mem_touched.mp hj (Disjoint.mono_right sub (privateLines diff))
  exact Nat.add_le_add_left ((card_le_card few).trans (card_singleton i).le) _

omit [DecidableEq Y] in
@[simp] lemma mass_empty (F : Set (Finset V)) (X : Finset V) (line : Y → Finset V) :
    mass F X line ∅ = 0 := by simp [mass,touched]

lemma mass_split (F : Set (Finset V)) (X : Finset V) (line : Y → Finset V)
    (U W : Finset V) : mass F X line (U ∪ W) ≤ mass F X line U + mass F (X ∪ U) line W := by
  have c := h_split F X U W
  have l := card_union_le (touched line U) (touched line W)
  rw [mass,mass,mass,touched_union]
  omega

lemma mass_union (F : Set (Finset V)) (X : Finset V) (line : Y → Finset V)
    (U W : Finset V) : mass F X line (U ∪ W) ≤ mass F X line U + mass F X line W := by
  apply (mass_split F X line U W).trans
  exact Nat.add_le_add_left (Nat.add_le_add_right (h_anti _ _ subset_union_left) _) _

lemma mass_many {I : Type*} {S : Finset I} {P : I → Finset V} {M : ℕ}
    (each : ∀ i ∈ S, mass F X line (P i) ≤ M) :
    mass F X line (S.biUnion P) ≤ S.card * M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have more := ih (fun j hj => each j (mem_insert_of_mem hj))
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (mass_union _ _ _ _ _).trans (Nat.add_le_add (each i (mem_insert_self _ _)) more)

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Reachability inside a vertex budget and the extraction of disjoint paths -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U W X Y Z : Finset V}
    {x y z : V} {k : ℕ}

def Joins (G : SimpleGraph V) (U : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.support.toFinset ⊆ U

lemma Joins.refl (hx : x ∈ U) : Joins G U x x := ⟨.nil,by simp [hx]⟩

lemma Joins.left (j : Joins G U x y) : x ∈ U := by
  obtain ⟨p,inside⟩ := j
  exact inside (List.mem_toFinset.mpr p.start_mem_support)

lemma Joins.right (j : Joins G U x y) : y ∈ U := by
  obtain ⟨p,inside⟩ := j
  exact inside (List.mem_toFinset.mpr p.end_mem_support)

lemma Joins.symm (j : Joins G U x y) : Joins G U y x := by
  obtain ⟨p,inside⟩ := j
  exact ⟨p.reverse,by rwa [vertices_reverse]⟩

lemma Joins.trans (j : Joins G U x y) (k : Joins G U y z) : Joins G U x z := by
  obtain ⟨p,inside⟩ := j
  obtain ⟨q,inQ⟩ := k
  exact ⟨p.append q,by rw [vertices_append]; exact union_subset inside inQ⟩

lemma Joins.mono (j : Joins G U x y) (sub : U ⊆ W) : Joins G W x y := by
  obtain ⟨p,inside⟩ := j
  exact ⟨p,inside.trans sub⟩

lemma Joins.of_conn (conn : ConnectedOn G U) (hx : x ∈ U) (hy : y ∈ U) :
    Joins G U x y := conn x hx y hy

lemma Joins.via (conn : ConnectedOn G U) (hx : x ∈ U) (hy : y ∈ U)
    (sub : U ⊆ W) (free : Disjoint U Z) : Joins G (W \ Z) x y :=
  (Joins.of_conn conn hx hy).mono (fun _ h =>
    mem_sdiff.mpr ⟨sub h,Finset.disjoint_left.mp free h⟩)

lemma diff_mono (sub : U ⊆ W) : U \ Z ⊆ W \ Z :=
  fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

def part (G : SimpleGraph V) (U : Finset V) (x : V) : Finset V :=
  U.filter (Joins G U x)

@[simp] lemma mem_part : y ∈ part G U x ↔ Joins G U x y := by
  rw [part,mem_filter]
  exact ⟨And.right, fun h => ⟨h.right,h⟩⟩

lemma part_sub : part G U x ⊆ U := fun _ h => (mem_part.mp h).right

lemma self_part (hx : x ∈ U) : x ∈ part G U x := mem_part.mpr (.refl hx)

lemma Joins.restrict (j : Joins G U x y) (base : x ∈ part G U z) :
    Joins G (part G U z) x y := by
  obtain ⟨p,inside⟩ := j
  refine ⟨p,?_⟩
  intro v hv
  have toV := (Joins.of_conn (walk_connectedOn p)
    (List.mem_toFinset.mpr p.start_mem_support) hv).mono inside
  exact mem_part.mpr ((mem_part.mp base).trans toV)

lemma part_connected (G : SimpleGraph V) (U : Finset V) (x : V) :
    ConnectedOn G (part G U x) := by
  intro y hy z hz
  exact ((mem_part.mp hy).symm.trans (mem_part.mp hz)).restrict hy

lemma Joins.restrict_after (j : Joins G (U \ Z) x y) (base : x ∈ part G U z) :
    Joins G (part G U z \ Z) x y := by
  refine (j.restrict (self_part j.left)).mono ?_
  intro v hv
  have conn := mem_part.mp hv
  have sub : U \ Z ⊆ U := sdiff_subset
  exact mem_sdiff.mpr ⟨mem_part.mpr ((mem_part.mp base).trans (conn.mono sub)),
    (mem_sdiff.mp conn.right).2⟩

variable [Fintype V]

lemma within_of_deletions
    (robust : ∀ Z : Finset V, Z.card < k → ∃ x ∈ X, ∃ y ∈ Y, Joins G (U \ Z) x y) :
    Within G X Y U k := by
  obtain ⟨l,free⟩ := linkage_avoiding (S:=Uᶜ) (G:=G) (A:=X) (B:=Y) (k:=k) (by
    intro Z cut
    by_contra! small
    obtain ⟨x,hx,y,hy,p,inside⟩ := robust Z small
    obtain ⟨v,hv,mem⟩ := cut hx hy p
    obtain ⟨inU,away⟩ := mem_sdiff.mp (inside (List.mem_toFinset.mpr mem))
    exact (mem_union.mp hv).elim (fun h => mem_compl.mp h inU) away)
  refine ⟨l,?_⟩
  intro v hv
  obtain ⟨i,hi⟩ := Linkage.mem_verts.mp hv
  by_contra out
  exact Finset.disjoint_left.mp (free i) hi (mem_compl.mpr out)

end LargeTransversals.Upper.Physical.Network

end

end

section

/-!
# Pooling private linkages and indexing by their starts

The supports of different services are disjoint. A deletion too small to
block all starts therefore leaves one service with more paths than hits.
This argument also lets the destination set be enlarged to an interval.
-/

namespace LargeTransversals.Upper.Physical.Network.Within

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B H : Finset V} {k : ℕ}

/-- One path of a local linkage survives when the deletion meets the
named support in fewer than k vertices. -/
theorem survives (w : Within G A B H k) (Z : Finset V)
    (small : (Z ∩ H).card < k) :
    ∃ x ∈ A, ∃ y ∈ B, Joins G (H \ Z) x y := by
  obtain ⟨l, inside⟩ := w
  obtain ⟨i, _, free⟩ := intact_label (line := fun j => (l.link j).verts) l.disjoint
    (show (Z ∩ H).card < (univ : Finset (Fin k)).card by simpa)
  refine ⟨_, (l.link i).hx, _, (l.link i).hy, (l.link i).p, ?_⟩
  intro v hv
  have m : v ∈ (l.link i).verts := hv
  have h := inside (Linkage.mem_verts.mpr ⟨i,m⟩)
  exact mem_sdiff.mpr ⟨h, fun z => disjoint_left.mp free m (mem_inter.mpr ⟨z,h⟩)⟩

/-- Take every prescribed starting vertex at once. Only supports inside
the named sets are used. Different services may refer to different
subsets of the destination. -/
theorem combine [Fintype V] {ι : Type*} (groups : Finset ι)
    (starts targets bodies : ι → Finset V)
    (cover : groups.biUnion starts = A)
    (ends : ∀ i ∈ groups, targets i ⊆ B)
    (sub : ∀ i ∈ groups, bodies i ⊆ H)
    (distinct : (groups : Set ι).PairwiseDisjoint bodies)
    (localLinks : ∀ i ∈ groups, Within G (starts i) (targets i) (bodies i) (starts i).card) :
    Within G A B H A.card := by
  apply within_of_deletions
  intro Z small
  have hit : ∃ i ∈ groups, (Z ∩ bodies i).card < (starts i).card := by
    by_contra! no
    have pair : (groups : Set ι).PairwiseDisjoint (fun i => Z ∩ bodies i) :=
      fun i hi j hj ne => (distinct hi hj ne).mono inter_subset_right inter_subset_right
    have bound : (groups.biUnion fun i => Z ∩ bodies i).card ≤ Z.card :=
      card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)
    rw [card_biUnion pair] at bound
    rw [← cover] at small
    exact small.not_ge (le_trans card_biUnion_le
      ((sum_le_sum (fun i hi => no i hi)).trans bound))
  obtain ⟨i, hi, few⟩ := hit
  obtain ⟨x, hx, y, hy, path⟩ := (localLinks i hi).survives Z few
  have start : x ∈ A := by rw [← cover]; exact mem_biUnion.mpr ⟨i,hi,hx⟩
  exact ⟨x, start, y, ends i hi hy, path.mono (diff_mono (sub i hi))⟩

private def atStart (l : Link G A B) (v : V) (e : l.x = v) : Link G {v} B where
  x := l.x
  y := l.y
  hx := mem_singleton.mpr e
  hy := l.hy
  p := l.p
  isPath := l.isPath
  left _ h _ := (mem_singleton.mp h).trans e.symm
  right := l.right

/-- A full linkage from a set of distinct starts can be indexed by the
original requests. The endpoint sets are reduced to singletons. -/
theorem indexed {ι : Type*} [Fintype ι] (f : ι → V) (inj : Function.Injective f)
    (w : Within G (univ.image f) B H (univ.image f).card) :
    ∃ back : ∀ i, Link G {f i} B,
      Pairwise (fun i j => Disjoint (back i).verts (back j).verts) ∧
      ∀ i, (back i).verts ⊆ H := by
  obtain ⟨l, inside⟩ := w
  have all : univ.image (fun j => (l.link j).x) = univ.image f := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => (l.link i).hx
    · rw [card_image_of_injective _ l.x_injective, card_univ, Fintype.card_fin]
  have pick (i : ι) : ∃ j, (l.link j).x = f i := by
    have inSet : f i ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    rw [← all] at inSet
    obtain ⟨j, _, hj⟩ := mem_image.mp inSet
    exact ⟨j, hj⟩
  choose σ start using pick
  have one : Function.Injective σ := by
    intro i j eq
    apply inj
    rw [← start, ← start, eq]
  refine ⟨fun i => atStart (l.link (σ i)) _ (start i), ?_, ?_⟩
  · exact fun _ _ ne => l.disjoint (one.ne ne)
  · exact fun i _ h => inside (Linkage.mem_verts.mpr ⟨σ i,h⟩)

end LargeTransversals.Upper.Physical.Network.Within

end
