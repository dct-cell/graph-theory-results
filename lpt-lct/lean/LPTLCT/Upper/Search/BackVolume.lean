module

public import LPTLCT.Upper.Search.GridTerrain
public import LPTLCT.Upper.Arms
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

section

/-! # Physical return routes for the iterative search -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι ι' : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X D : Finset V}
    {σ L c n m s : ℕ} {a : ArmParams}

/-- A physical route back to the marked piece of the original cycle. -/
structure BackRoute (z : Arms G F X σ a) (wall : Finset V) (c : ℕ) (y : V) where
  path : Link G {y} z.d.support.toFinset
  tip : path.y ∈ z.piece
  price : h F z.d.support.toFinset path.verts ≤ c
  reserved : ∀ v ∈ path.verts, v ≠ y → v ∉ z.d.support.toFinset → v ∈ wall

variable {z : Arms G F X σ a} {wall : Finset V} {b : ι → V}

/-- Any at most 2L distinct labels may be routed simultaneously. This
is needed even though a single application uses only two gates. -/
def BackNet (z : Arms G F X σ a) (wall : Finset V) (L c : ℕ) (b : ι → V) : Prop :=
  ∀ n ≤ 2*L, ∀ f : Fin n → ι, Function.Injective f →
    ∃ r : ∀ j, BackRoute z wall c (b (f j)),
      Pairwise (fun i j => Disjoint (r i).path.verts (r j).path.verts)

/-- In a positive generation repeated requests at a gate are allowed.
The only possible common vertex is the starting gate itself. -/
def FanNet (z : Arms G F X σ a) (wall : Finset V) (L c : ℕ) (b : ι → V) : Prop :=
  ∀ n ≤ 2*L, ∀ f : Fin n → ι,
    ∃ r : ∀ j, BackRoute z wall c (b (f j)),
      ∀ i j, i ≠ j → ∀ v ∈ (r i).path.verts, v ∈ (r j).path.verts →
        v = b (f i) ∧ v = b (f j)

/-- The last field of `Search.Field`, factored out for use before assembly. -/
def BackReturns (row : Fin m → Row G F D s L) (pool : Finset V) : Prop :=
  ∀ i j, i ≠ j →
    ∃ (u : Fin L → Back row i) (v : Fin L → Back row j),
      (∀ a b, Disjoint (u a).path.verts (v b).path.verts) ∧
      (∀ y ∈ pool, y ≠ (row i).base →
        ∀ a b, y ∈ (u a).path.verts → y ∈ (u b).path.verts → a = b) ∧
      (∀ y ∈ pool, y ≠ (row j).base →
        ∀ a b, y ∈ (v a).path.verts → y ∈ (v b).path.verts → a = b)

/-- The wall need only include private interiors of the roots actually
requested. In particular the wall can be reduced after parent sampling. -/
def InitialWall (z : Arms G F X σ a) (wall : Finset V) (idx : ι → Fin a.q) : Prop :=
  ∀ i, ∀ v ∈ (z.links.link (idx i)).verts, v ≠ (z.links.link (idx i)).y →
    v ∉ z.d.support.toFinset → v ∈ wall

theorem BackNet.initial (z : Arms G F X σ a) (idx : ι → Fin a.q)
    (inj : Function.Injective idx) (incl : InitialWall z wall idx) (L : ℕ) :
    BackNet z wall L a.f (fun i => (z.links.link (idx i)).y) := by
  intro n _ f distinct
  let r (j : Fin n) : BackRoute z wall a.f (z.links.link (idx (f j))).y :=
    { path :=
        { x := (z.links.link (idx (f j))).y
          y := (z.links.link (idx (f j))).x
          hx := mem_singleton_self _
          hy := (z.links.link (idx (f j))).hx
          p := (z.links.link (idx (f j))).p.reverse
          isPath := (z.links.link (idx (f j))).isPath.reverse
          left := fun _ hv _ => mem_singleton.mp hv
          right := (z.links.link (idx (f j))).reverse.right }
      tip := z.locate _
      price := by
        change h F _ (z.links.link (idx (f j))).reverse.verts ≤ _
        rw [Link.verts_reverse]
        exact (h_anti F _ (empty_subset _)).trans (z.linkCost _)
      reserved := by
        change ∀ v ∈ (z.links.link (idx (f j))).reverse.verts, _
        rw [Link.verts_reverse]
        exact incl (f j) }
  refine ⟨r,fun i j ne => ?_⟩
  change Disjoint (z.links.link (idx (f i))).reverse.verts
    (z.links.link (idx (f j))).reverse.verts
  rw [Link.verts_reverse,Link.verts_reverse]
  exact z.links.disjoint (fun h => ne (distinct (inj h)))

theorem BackNet.reindex (h : BackNet z wall L c b) (f : ι' → ι)
    (inj : Function.Injective f) : BackNet z wall L c (b ∘ f) :=
  fun n hn g hg => h n hn (f ∘ g) (inj.comp hg)

theorem FanNet.reindex (h : FanNet z wall L c b) (f : ι' → ι) :
    FanNet z wall L c (b ∘ f) := fun n hn g => h n hn (f ∘ g)

theorem FanNet.back (h : FanNet z wall L c b) (inj : Function.Injective b) :
    BackNet z wall L c b := by
  intro n hn f hf
  obtain ⟨r,meet⟩ := h n hn f
  refine ⟨r,fun i j ne => disjoint_left.mpr ?_⟩
  intro v u w
  obtain ⟨e,e'⟩ := meet i j ne v u w
  exact ne (hf (inj (e.symm.trans e')))

end LargeTransversals.Upper.Search

end

section

/-! # Clearing a separated set of gate coordinates

One representative, called a pin below, covers each reserved basic
block.  There are at most two separated coordinates within distance
3d of a pin.  After discarding them, we remove only the first gate at
each rank in the order of the pins.  Every other gate has a reference
on the left across a completely unreserved interval.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

namespace GateSet

variable {Y U pins : Finset ℕ} {d : ℕ}

def Spaced (d : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → 4*d ≤ Nat.dist i j

theorem Spaced.subset (sp : Spaced d Y) (sub : U ⊆ Y) : Spaced d U :=
  fun i hi j hj => sp i (sub hi) j (sub hj)

/-- At most two possible losses at each pin. -/
theorem Spaced.near (sp : Spaced d Y) (pos : 0 < d) (p : ℕ) :
    (Y.filter fun i => Nat.dist i p ≤ 3*d).card ≤ 2 := by
  let left := Y.filter fun i => i ≤ p ∧ p ≤ i+3*d
  let right := Y.filter fun i => p < i ∧ i ≤ p+3*d
  have hl : left.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,l,h⟩ := mem_filter.mp hi
    obtain ⟨hj,r,k⟩ := mem_filter.mp hj
    by_contra ne
    have sep := sp i hi j hj ne
    unfold Nat.dist at sep
    omega
  have hr : right.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,l,h⟩ := mem_filter.mp hi
    obtain ⟨hj,r,k⟩ := mem_filter.mp hj
    by_contra ne
    have sep := sp i hi j hj ne
    unfold Nat.dist at sep
    omega
  have sub : (Y.filter fun i => Nat.dist i p ≤ 3*d) ⊆ left ∪ right := by
    intro i hi
    obtain ⟨hi,small⟩ := mem_filter.mp hi
    unfold Nat.dist at small
    rcases le_or_gt i p with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h,by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h,by omega⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hl hr))

theorem Spaced.off_pins (sp : Spaced d Y) (pos : 0 < d) (pins : Finset ℕ) :
    ∃ A ⊆ Y, Y.card ≤ A.card + 2*pins.card ∧
      ∀ i ∈ A, ∀ p ∈ pins, 3*d < Nat.dist i p := by
  let bad := pins.biUnion fun p => Y.filter fun i => Nat.dist i p ≤ 3*d
  have bound : bad.card ≤ 2*pins.card := by
    refine card_biUnion_le.trans ((sum_le_sum (fun p _ => sp.near pos p)).trans ?_)
    rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have sub : bad ⊆ Y := by
    intro i hi
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  refine ⟨Y \ bad,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset sub]
    omega
  · intro i hi p hp
    obtain ⟨hi,good⟩ := mem_sdiff.mp hi
    by_contra! small
    exact good (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,small⟩⟩)

def rank (pins : Finset ℕ) (i : ℕ) := (pins.filter fun x => x < i).card

theorem rank_gap {i j p : ℕ} (hp : p ∈ pins) (l : j < p) (r : p < i) :
    rank pins j < rank pins i := by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    obtain ⟨h,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,lt.trans (l.trans r)⟩
  · intro sub
    exact l.asymm (mem_filter.mp (sub (mem_filter.mpr ⟨hp,r⟩))).2

/-- Keep all but the first gate at every realized rank. -/
theorem references (Y pins : Finset ℕ) :
    ∃ U ⊆ Y, Y.card ≤ U.card + pins.card + 1 ∧
      ∀ i ∈ U, ∃ j ∈ Y, j < i ∧ rank pins j = rank pins i := by
  classical
  let U := Y.filter fun i => ∃ j ∈ Y, j < i ∧ rank pins j = rank pins i
  have sub : U ⊆ Y := filter_subset _ _
  have inj : Set.InjOn (rank pins) ↑(Y \ U) := by
    intro i hi j hj eq
    obtain ⟨hi,first⟩ := mem_sdiff.mp hi
    obtain ⟨hj,next⟩ := mem_sdiff.mp hj
    rcases lt_trichotomy i j with lt | e | gt
    · exact (next (mem_filter.mpr ⟨hj,i,hi,lt,eq⟩)).elim
    · exact e
    · exact (first (mem_filter.mpr ⟨hi,j,hj,gt,eq.symm⟩)).elim
  have bound : (Y \ U).card ≤ (Iic pins.card).card :=
    card_le_card_of_injOn (rank pins)
      (fun _ _ => mem_Iic.mpr (card_filter_le _ _)) inj
  rw [card_sdiff_of_subset sub,Nat.card_Iic] at bound
  exact ⟨U,sub,by omega,fun _ h => (mem_filter.mp h).2⟩

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P wall : Finset V} {σ : ℕ}
    {t : Track G P σ}

def Covers (t : Track G P σ) (wall : Finset V) (d : ℕ) (pins : Finset ℕ) : Prop :=
  ∀ i ≤ t.p.length, t.p.getVert i ∈ wall → ∃ p ∈ pins, Nat.dist i p ≤ d

def Clear (t : Track G P σ) (wall : Finset V) (d : ℕ) (Y : Finset ℕ) : Prop :=
  ∀ i ∈ Y, ∀ u ≤ t.p.length, Nat.dist i u ≤ 2*d → t.p.getVert u ∉ wall

theorem Clear.outside (clear : Clear t wall d Y) (range : ∀ i ∈ Y, i ≤ t.p.length) :
    ∀ i ∈ Y, t.p.getVert i ∉ wall :=
  fun i hi => clear i hi i (range i hi) (by simp [Nat.dist])

theorem Clear.subset (clear : Clear t wall d Y) (sub : U ⊆ Y) : Clear t wall d U :=
  fun i hi => clear i (sub hi)

/-- The reference set A includes gates which are not themselves
candidates. These are allowed as left neighbours in the ball test. -/
theorem clean (sp : Spaced d Y) (pos : 0 < d) (range : ∀ i ∈ Y, i ≤ t.p.length)
    (cover : Covers t wall d pins) :
    ∃ A ⊆ Y, ∃ U ⊆ A, Y.card ≤ U.card + 3*pins.card + 1 ∧
      Clear t wall d A ∧
      ∀ i ∈ U, ∃ j ∈ A, j+4*d ≤ i ∧ Disjoint (t.span j i) wall := by
  obtain ⟨A,sub,size,far⟩ := sp.off_pins pos pins
  obtain ⟨U,su,hu,ref⟩ := references A pins
  refine ⟨A,sub,U,su,by omega,?_,?_⟩
  · intro i hi x hx near hw
    obtain ⟨p,hp,close⟩ := cover x hx hw
    have f := far i hi p hp
    unfold Nat.dist at f near close
    omega
  · intro i hi
    obtain ⟨j,hj,lt,eq⟩ := ref i hi
    have st := sp j (sub hj) i (sub (su hi)) lt.ne
    rw [Nat.dist_eq_sub_of_le lt.le] at st
    refine ⟨j,hj,by omega,Finset.disjoint_left.mpr ?_⟩
    intro v hv hw
    obtain ⟨x,lo,up,rfl⟩ := t.mem_span.mp hv
    obtain ⟨p,hp,close⟩ := cover x (up.trans (range _ (sub (su hi)))) hw
    have f₁ := far j hj p hp
    have f₂ := far i (su hi) p hp
    unfold Nat.dist at f₁ f₂ close
    exact (rank_gap hp (by omega : j < p) (by omega : p < i)).ne eq

end GateSet
end LargeTransversals.Upper.Search

end

section

/-! # Extracting widely separated gates from a bucket

A maximal collection of gates separated by 4d, together with the two
ends of the track, covers every represented basic block not accounted
for by a supplying base.  Each covering interval costs only a bounded
number of basic blocks.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

namespace GateSet

variable {d g N : ℕ} {Y U : Finset ℕ}

/-- The number of basic blocks in a covering interval of radius 4d. -/
def width (d g : ℕ) := 2*(8*d/g)+3

/-- The geometric conditions needed when supplying candidates for
another generation. -/
structure Room (N d : ℕ) (Y : Finset ℕ) : Prop where
  left : ∀ i ∈ Y, 2*d ≤ i
  right : ∀ i ∈ Y, i+2*d ≤ N
  spaced : Spaced d Y

theorem Room.range (room : Room N d Y) (i : ℕ) (hi : i ∈ Y) : i ≤ N :=
  (Nat.le_add_right _ _).trans (room.right i hi)

theorem Room.subset (room : Room N d Y) (sub : U ⊆ Y) : Room N d U :=
  ⟨fun i hi => room.left i (sub hi), fun i hi => room.right i (sub hi),
    room.spaced.subset sub⟩

theorem Room.blocks (room : Room N d Y) (pos : 0 < g) (small : g ≤ d) :
    Set.InjOn (Grid.basic N g) ↑Y := by
  intro i hi j hj eq
  by_contra ne
  have sep := room.spaced i hi j hj ne
  have close := Grid.basic_dist pos eq
  omega

theorem maximal (Y : Finset ℕ) (d : ℕ) :
    ∃ S ⊆ Y, Spaced d S ∧ ∀ i ∈ Y, ∃ j ∈ S, Nat.dist i j ≤ 4*d := by
  classical
  let choices := Y.powerset.filter (Spaced d)
  have ne : choices.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨S,hs,top⟩ := choices.exists_max_image card ne
  obtain ⟨ps,sp⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp ps
  refine ⟨S,sub,sp,fun i hi => ?_⟩
  by_contra! no
  have out : i ∉ S := fun h => by simpa [Nat.dist] using no i h
  have bigger : Spaced d (insert i S) := by
    intro j hj k hk diff
    rcases mem_insert.mp hj with e | hjs <;> rcases mem_insert.mp hk with f | hks
    · exact (diff (e.trans f.symm)).elim
    · rw [e]
      exact (no _ hks).le
    · rw [f,Nat.dist_comm]
      exact (no _ hjs).le
    · exact sp _ hjs _ hks diff
  have more := top (insert i S)
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),bigger⟩)
  rw [card_insert_of_notMem out] at more
  omega

/-- Every excluded base is charged separately. All other represented
blocks are within 4d of a selected point or of a path end. -/
theorem spread (Y base : Finset ℕ) (N g d : ℕ) (bound : ∀ i ∈ Y, i ≤ N) :
    ∃ U ⊆ Y, Room N d U ∧ Disjoint U base ∧
      (Y.image (Grid.basic N g)).card ≤ width d g * (U.card + 2) + base.card := by
  let A := (Y \ base).filter fun i => 2*d ≤ i ∧ i+2*d ≤ N
  obtain ⟨U,sub,sp,near⟩ := maximal A d
  have ok (i : ℕ) (hi : i ∈ U) : (i ∈ Y ∧ i ∉ base) ∧ 2*d ≤ i ∧ i+2*d ≤ N :=
    ⟨mem_sdiff.mp (mem_filter.mp (sub hi)).1,(mem_filter.mp (sub hi)).2⟩
  have room : Room N d U := ⟨fun i h => (ok i h).2.1,fun i h => (ok i h).2.2,sp⟩
  refine ⟨U,fun i h => (ok i h).1.1,room,
    Finset.disjoint_left.mpr (fun i h => (ok i h).1.2),?_⟩
  let centers := insert 0 (insert N U)
  let reach := fun x => (Icc (x-4*d) (x+4*d)).image (Grid.basic N g)
  have cover : Y.image (Grid.basic N g) ⊆ centers.biUnion reach ∪ base.image (Grid.basic N g) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    by_cases hb : x ∈ base
    · exact mem_union_right _ (mem_image_of_mem _ hb)
    have find : ∃ y ∈ centers, Nat.dist x y ≤ 4*d := by
      by_cases hl : 2*d ≤ x
      · by_cases hr : x+2*d ≤ N
        · obtain ⟨y,hy,dist⟩ := near x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hb⟩,hl,hr⟩)
          exact ⟨y,mem_insert_of_mem (mem_insert_of_mem hy),dist⟩
        · have cap := bound _ hx
          exact ⟨N,mem_insert_of_mem (mem_insert_self _ _),by unfold Nat.dist; omega⟩
      · exact ⟨0,mem_insert_self _ _,by unfold Nat.dist; omega⟩
    obtain ⟨y,hy,dist⟩ := find
    unfold Nat.dist at dist
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨y,hy,mem_image_of_mem (Grid.basic N g) (mem_Icc.mpr ⟨by omega,by omega⟩)⟩)
  have cap (y : ℕ) : (reach y).card ≤ width d g := by
    refine Grid.basic_local N g (x := y-4*d) (u := 8*d) ?_
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    exact ⟨lo,by omega⟩
  have nC : centers.card ≤ U.card + 2 := by
    have h := card_insert_le 0 (insert N U)
    have l := card_insert_le N U
    unfold centers
    omega
  refine (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ?_ card_image_le))
  refine card_biUnion_le.trans ((sum_le_sum (fun y _ => cap y)).trans ?_)
  rw [sum_const,smul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ nC

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P wall : Finset V} {σ : ℕ}
    {t : Track G P σ}

/-- Each reserved basic block can be represented by one pin. -/
theorem pins (pos : 0 < g) (small : g ≤ d) (dirty : Finset ℕ)
    (marked : ∀ i ≤ t.p.length, t.p.getVert i ∈ wall → Grid.basic t.p.length g i ∈ dirty) :
    ∃ S : Finset ℕ, S.card ≤ dirty.card ∧ Covers t wall d S := by
  classical
  let f := Grid.basic t.p.length g
  let rep := fun j => if e : ∃ i, f i = j then Classical.choose e else 0
  have same (i : ℕ) : f (rep (f i)) = f i := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    dsimp only [rep]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨dirty.image rep,card_image_le,fun i hi hv => ?_⟩
  exact ⟨rep (f i),mem_image_of_mem rep (marked i hi hv),
    (Grid.basic_dist pos (same i).symm).le.trans small⟩

end GateSet

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {σ m s L Δ T : ℕ}
    {R : Field G F D m s L}

/-- Choose a gate in each retained basic block, separated from all
other gates and from the ends, avoiding every supplying base. -/
theorem Bucket.spread (B : Bucket R Δ T) (t : Track G P σ)
    (onP : B.gates ⊆ P) (g d : ℕ) :
    ∃ Y : Finset ℕ, GateSet.Room t.p.length d Y ∧
      (∀ i ∈ Y, t.p.getVert i ∈ B.gates) ∧
      (∀ i ∈ Y, ∀ j, t.p.getVert i ≠ (R.row j).base) ∧
      ((B.gates.image t.idx).image (Grid.basic t.p.length g)).card ≤
        GateSet.width d g * (Y.card + 2) + m := by
  let x := fun j => t.idx (R.row j).base
  have range : ∀ i ∈ B.gates.image t.idx, i ≤ t.p.length := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact t.idx_le (onP hv)
  obtain ⟨Y,sub,room,free,count⟩ :=
    GateSet.spread _ (univ.image x) _ g d range
  refine ⟨Y,room,?_,?_,count.trans (Nat.add_le_add_left ?_ _)⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (sub hi)
    rw [t.getVert_idx (onP hv)]
    exact hv
  · intro i hi j eq
    have e : i = x j := (t.idx_getVert (range _ (sub hi))).symm.trans (congrArg t.idx eq)
    exact disjoint_left.mp free hi (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
  · exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

end LargeTransversals.Upper.Search

end

section

/-! # Uniform exponent estimates for the two losses of gates -/

namespace LargeTransversals.Upper.Search

open Filter Real

/-- All asymptotic input used to absorb the two combinatorial losses. -/
structure GateScale (ξ : ℝ) (k : ℕ) : Prop where
  positive : 0 < ξ
  small : ξ ≤ 1/1000
  large : 1 ≤ (k : ℝ)
  spare : 10 ≤ (k : ℝ)^(η ξ / 1000)

namespace GateScale

variable {ξ p β : ℝ} {k : ℕ}

theorem eventually (pos : 0 < ξ) (tiny : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, GateScale ξ k := by
  have hη : 0 < η ξ / 1000 := by unfold η; positivity
  have lim : ∀ᶠ k : ℕ in atTop, 10 ≤ (k : ℝ)^(η ξ / 1000) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 10))
  filter_upwards [eventually_ge_atTop (1 : ℕ),lim] with k one room
  exact ⟨pos,tiny,by exact_mod_cast one,room⟩

private theorem absorb {x z : ℝ} (hx : 10 ≤ x) (hz : 1 ≤ z) :
    z + (z + (x * (z + 2) + z + z)) * x < x * x * x * z := by
  have px : 0 < x := by linarith
  have pz : 0 < z := by linarith
  have a : z ≤ x*z := le_mul_of_one_le_left pz.le (by linarith)
  have b : x*(z+2) ≤ 3*(x*z) := by
    linarith only [mul_le_mul_of_nonneg_left (show z+2 ≤ 3*z by linarith) px.le]
  have c : z + (x * (z + 2) + z + z) ≤ 6*(x*z) := by linarith
  have d : z ≤ x*(x*z) := a.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have e := mul_lt_mul_of_pos_right (show 7 < x by linarith)
    (show 0 < x*(x*z) by positivity)
  linarith only [d,e,mul_le_mul_of_nonneg_right c px.le]

theorem Q_le (s : GateScale ξ k) : Q ξ k ≤ k := by
  have hp := s.positive
  have ex : 1 - 2*η ξ ≤ 1 := by unfold η; linarith
  have h := Real.rpow_le_rpow_of_exponent_le s.large ex
  rw [Real.rpow_one] at h
  have le : (Q ξ k : ℝ) ≤ (k : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans h
  exact_mod_cast le

/-- The represented basic blocks survive the coarsening, the omission
of supplying bases, and the selection at mutual distance at least 4d. -/
theorem raw (s : GateScale ξ k) (hp : 0 ≤ p) (step : p + α₀ ξ ≤ β)
    {H labels singles extra factor width m n : ℕ}
    (source : (k : ℝ)^(1 + β - η ξ/16) ≤ H)
    (charge : H ≤ singles + (labels + (width * (n + 2) + m + extra)) * factor)
    (supply : m ≤ k)
    (rows : (labels : ℝ) ≤ (k : ℝ)^(1+p+η ξ/8))
    (bnd : (singles : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (stat : (extra : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (coef : (factor : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (w : (width : ℝ) ≤ (k : ℝ)^(η ξ/1000)) :
    (k : ℝ)^(1 + β - η ξ/8) ≤ n := by
  let x := (k : ℝ)^(η ξ/1000)
  let z := (k : ℝ)^(1 + β - η ξ/8)
  have hξ := s.positive
  have hx : 10 ≤ x := s.spare
  have hk := s.large
  have kpos := zero_lt_one.trans_le hk
  have e : 0 < η ξ := by unfold η; positivity
  have jump : p + η ξ ≤ β := by
    unfold α₀ at step
    unfold η
    linarith
  have one : (k : ℝ) ≤ z := by
    calc
      _ = (k : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have hz : 1 ≤ z := hk.trans one
  have cols : (m : ℝ) ≤ z := (Nat.cast_le.mpr supply).trans one
  have row : (labels : ℝ) ≤ z :=
    rows.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
  have sing : (singles : ℝ) ≤ z :=
    bnd.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
  have add : (extra : ℝ) ≤ z :=
    stat.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
  have high : x * x * x * z ≤ (H : ℝ) := by
    unfold x z
    rw [← Real.rpow_add kpos,← Real.rpow_add kpos,← Real.rpow_add kpos]
    exact (Real.rpow_le_rpow_of_exponent_le hk (by linarith)).trans source
  by_contra! low
  change (n : ℝ) < z at low
  have bound : (H : ℝ) ≤ (singles : ℝ) + (labels + (width * ((n : ℝ) + 2) + m + extra)) *
      (factor : ℝ) := by exact_mod_cast charge
  have small : (H : ℝ) ≤ z + (z + (x * (z + 2) + z + z)) * x := by
    refine bound.trans ?_
    have xp : 0 < x := by linarith
    have zp : 0 < z := by linarith
    gcongr
  exact (absorb hx hz).not_ge (high.trans small)

/-- The deterministic gate loss due to reservations and low arms is
small compared with the number kept by the parent grouping. -/
theorem good (s : GateScale ξ k) (floor : α₀ ξ ≤ β)
    {keep good dirty bad : ℕ}
    (many : (k : ℝ)^(1+β-η ξ/4) ≤ keep)
    (volume : (dirty : ℝ) ≤ (k : ℝ)^(β+0.9)) (small : bad ≤ k)
    (loss : keep ≤ good + 3*dirty + 1 + bad) :
    (k : ℝ)^(1+β-η ξ/3) ≤ good ∧ keep ≤ 2*good := by
  let z := (k : ℝ)^(1+β-η ξ/3)
  have hk := s.large
  have kpos := zero_lt_one.trans_le hk
  have hξ := s.positive
  have e : 0 < η ξ := by unfold η; positivity
  have e' : η ξ ≤ 1/10 := by
    unfold η
    linarith [s.small]
  have jump : η ξ ≤ β := by
    unfold α₀ at floor
    unfold η
    linarith
  have first : (k : ℝ) ≤ z := by
    calc
      _ = (k : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  have one : 1 ≤ z := hk.trans first
  have paid : (bad : ℝ) ≤ z := (Nat.cast_le.mpr small).trans first
  have walls : (dirty : ℝ) ≤ z :=
    volume.trans (Real.rpow_le_rpow_of_exponent_le hk (by linarith))
  have large : 10*z ≤ (keep : ℝ) := by
    refine (mul_le_mul_of_nonneg_right s.spare (by linarith : 0 ≤ z)).trans ?_
    unfold z
    rw [← Real.rpow_add kpos]
    exact (Real.rpow_le_rpow_of_exponent_le hk (by linarith)).trans many
  have cap : (keep : ℝ) ≤ (good : ℝ) + 3*dirty + 1 + bad := by exact_mod_cast loss
  have half : (keep : ℝ) ≤ 2*good := by linarith only [one,paid,walls,large,cap]
  exact ⟨show z ≤ (good : ℝ) by linarith only [one,large,half],by exact_mod_cast half⟩

end GateScale
end LargeTransversals.Upper.Search

end

section

/-! # The dispersed bucket gives a large family of separated gates -/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph

namespace GateSet

/-- Conversion from the basic grid width to the fixed scale constant. -/
theorem width_le {d g scale : ℕ} (pos : 0 < g) (cap : d/g ≤ 200*scale) :
    width d g ≤ 3200*scale + 19 := by
  have slack : d < (200*scale + 1)*g :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le cap)
  have bound : 8*d/g < 8*(200*scale + 1) := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left slack (by decide)
  unfold width
  omega

end GateSet

namespace Bucket

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {σ m s L Δ T : ℕ}
    {R : Field G F D m s L} {ξ p β : ℝ} {k : ℕ}

/-- Convert sparsity in rail coordinates to a bound for an arbitrary
sub-bucket of physically named terminals. -/
theorem project (B : Bucket R Δ T) (t : Track G P σ)
    {pool : Finset ℕ} {block : ℕ → ℕ} {labels singles factor : ℕ}
    (via : B.gates ⊆ pool.image t.p.getVert) (bound : ∀ i ∈ pool, i ≤ t.p.length)
    (sparse : ∀ X ⊆ pool, X.card ≤ singles + (labels + (X.image block).card)*factor) :
    B.gates ⊆ P ∧ B.gates.image t.idx ⊆ pool ∧
    B.gates.card ≤ singles + (labels + ((B.gates.image t.idx).image block).card)*factor := by
  have onP : B.gates ⊆ P := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp (via hv)
    exact t.mem i
  have sub : B.gates.image t.idx ⊆ pool := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (via hv)
    rw [t.idx_getVert (bound _ hj)]
    exact hj
  have inj : Set.InjOn t.idx ↑B.gates :=
    fun _ hv _ hw eq => t.idx_inj (onP hv) (onP hw) eq
  have h := sparse _ sub
  rw [card_image_of_injOn inj] at h
  exact ⟨onP,sub,h⟩

/-- Sparsity on a refined grid is used only for the set of gates in the
bucket. No lower bound for individual subintervals is needed. -/
theorem raw (B : Bucket R Δ T) (t : Track G P σ)
    {pool : Finset ℕ} {block : ℕ → ℕ} {labels singles factor extra : ℕ}
    (via : B.gates ⊆ pool.image t.p.getVert) (bound : ∀ i ∈ pool, i ≤ t.p.length)
    (sparse : ∀ X ⊆ pool, X.card ≤ singles + (labels + (X.image block).card)*factor)
    (g d : ℕ)
    (refined : ∀ X ⊆ pool, (X.image block).card ≤
      (X.image (Grid.basic t.p.length g)).card + extra)
    (scale : GateScale ξ k) (hp : 0 ≤ p) (step : p + α₀ ξ ≤ β)
    (source : (k : ℝ)^(1 + β - η ξ/16) ≤ B.gates.card)
    (supply : m ≤ k)
    (rows : (labels : ℝ) ≤ (k : ℝ)^(1+p+η ξ/8))
    (bnd : (singles : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (stat : (extra : ℝ) ≤ (k : ℝ)^(1+p+η ξ/4))
    (coef : (factor : ℝ) ≤ (k : ℝ)^(η ξ/1000))
    (w : (GateSet.width d g : ℝ) ≤ (k : ℝ)^(η ξ/1000)) :
    ∃ Y : Finset ℕ, GateSet.Room t.p.length d Y ∧
      (∀ i ∈ Y, t.p.getVert i ∈ B.gates) ∧
      (∀ i ∈ Y, ∀ j, t.p.getVert i ≠ (R.row j).base) ∧
      (k : ℝ)^(1 + β - η ξ/8) ≤ Y.card := by
  obtain ⟨onP,sub,start⟩ := B.project t via bound sparse
  obtain ⟨Y,room,gates,diff,load⟩ := B.spread t onP g d
  have parts := (refined _ sub).trans (Nat.add_le_add_right load extra)
  have charge := start.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left parts _)) _)
  exact ⟨Y,room,gates,diff,scale.raw hp step source charge supply rows bnd stat coef w⟩

/-- The refinement estimate for the concrete grid is uniform over all
subsets of the terminal pool. -/
theorem refinement (N g : ℕ) (fixed pool : Finset ℕ) :
    ∀ X ⊆ pool, (X.image (Grid.refined N g fixed)).card ≤
      (X.image (Grid.basic N g)).card + 2*fixed.card :=
  fun X _ => Grid.refined_card N g fixed X

end Bucket
end LargeTransversals.Upper.Search

end

section

/-! # Supplying the two families of return paths for a physical field -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X D : Finset V}
    {σ L c m s : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall pool : Finset V} {y : V}

theorem Row.base_mem (r : Row G F D s L) : r.base ∈ r.J :=
  List.mem_toFinset.mpr r.path.start_mem_support

theorem Row.disjoint_D (r : Row G F D s L) : Disjoint (r.C ∪ r.J) D :=
  disjoint_union_left.mpr ⟨(disjoint_union_right.mp r.free).1,r.away⟩

theorem BackRoute.start (r : BackRoute z wall c y) : r.path.x = y :=
  mem_singleton.mp r.path.hx

theorem BackRoute.mem (r : BackRoute z wall c y) : y ∈ r.path.verts :=
  by
    have m := r.path.x_mem
    rw [r.start] at m
    exact m

theorem BackRoute.disposition (r : BackRoute z wall c y) (v : V) (hv : v ∈ r.path.verts) :
    v = y ∨ v ∈ wall ∨ v ∈ z.d.support.toFinset := by
  by_cases e : v = y
  · exact Or.inl e
  by_cases d : v ∈ z.d.support.toFinset
  · exact Or.inr (Or.inr d)
  exact Or.inr (Or.inl (r.reserved v hv e d))

theorem BackRoute.meet_D (r : BackRoute z wall c y) {v : V}
    (hv : v ∈ r.path.verts) (hd : v ∈ z.d.support.toFinset) : v ∈ z.piece :=
  (r.path.right v hd (Link.mem_verts.mp hv)).symm ▸ r.tip

private def toBack (row : Fin m → Row G F z.d.support.toFinset s L)
    (cost : L^5 * c ≤ τ F) (free : ∀ i, Disjoint wall ((row i).C ∪ (row i).J))
    (i : Fin m) (r : BackRoute z wall c y) (eq : y = (row i).base) : Back row i where
  path :=
    { x := r.path.x
      y := r.path.y
      hx := mem_singleton.mpr (r.start.trans eq)
      hy := r.path.hy
      p := r.path.p
      isPath := r.path.isPath
      left := fun _ hv _ => (mem_singleton.mp hv).trans (r.start.trans eq).symm
      right := r.path.right }
  cheap := (Nat.mul_le_mul_left _ r.price).trans cost
  clean := by
    intro j
    apply Finset.disjoint_left.mpr
    intro v hv hj
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    rcases r.disposition v hv with h | h | h
    · exact ne (h.trans eq)
    · exact disjoint_left.mp (free j) h hj
    · exact disjoint_left.mp (row j).disjoint_D hj h

/-- In a positive generation a gate may be requested L times, and
coincidences at terminals other than its own base are impossible. -/
theorem FanNet.returns (row : Fin m → Row G F z.d.support.toFinset s L)
    (net : FanNet z wall L c (fun i => (row i).base))
    (cost : L^5 * c ≤ τ F) (free : ∀ i, Disjoint wall ((row i).C ∪ (row i).J))
    (apart : Pairwise fun i j => Disjoint (row i).J (row j).J) (pool : Finset V) :
    BackReturns row pool := by
  intro i j ne
  let l (a : Fin L) : Fin (2*L) := ⟨a.val,by omega⟩
  let r (a : Fin L) : Fin (2*L) := ⟨a.val+L,by omega⟩
  let f (v : Fin (2*L)) := if v.val < L then i else j
  have left (a : Fin L) : f (l a) = i := ite_eq_left a.isLt
  have right (a : Fin L) : f (r a) = j := ite_eq_right (Nat.not_lt.mpr (Nat.le_add_left _ _))
  obtain ⟨p,meet⟩ := net _ le_rfl f
  refine ⟨fun a => toBack row cost free i (p (l a)) (by rw [left]),
    fun a => toBack row cost free j (p (r a)) (by rw [right]),?_,?_,?_⟩
  · intro a b
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have d : l a ≠ r b := fun e => ne ((left a).symm.trans ((congrArg f e).trans (right b)))
    obtain ⟨u,w⟩ := meet _ _ d v hv hv'
    rw [left] at u
    rw [right] at w
    exact disjoint_left.mp (apart ne) (u.symm ▸ (row i).base_mem : v ∈ (row i).J)
      (w.symm ▸ (row j).base_mem)
  · intro v _ diff a b ha hb
    by_contra ne'
    have d : l a ≠ l b := fun h => ne' (Fin.ext (congrArg (fun t : Fin (2*L) => t.val) h))
    have e := (meet _ _ d v ha hb).1
    rw [left] at e
    exact diff e
  · intro v _ diff a b ha hb
    by_contra ne'
    have d : r a ≠ r b := fun h => ne' (Fin.ext (Nat.add_right_cancel (congrArg (fun t : Fin (2*L) => t.val) h)))
    have e := (meet _ _ d v ha hb).1
    rw [right] at e
    exact diff e

/-- In the initial generation we can repeat the same pair of routes,
since the pool is disjoint from both the cycle and the wall. -/
theorem BackNet.returns (row : Fin m → Row G F z.d.support.toFinset s L)
    (net : BackNet z wall L c (fun i => (row i).base))
    (cost : L^5 * c ≤ τ F) (free : ∀ i, Disjoint wall ((row i).C ∪ (row i).J))
    (miss : Disjoint pool (wall ∪ z.d.support.toFinset)) (pos : 1 ≤ L) :
    BackReturns row pool := by
  intro i j ne
  let f : Fin 2 → Fin m := fun t => if t = 0 then i else j
  have inj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  obtain ⟨r,ds⟩ := net 2 (by omega) f inj
  have l : f 0 = i := rfl
  have q : f 1 = j := rfl
  have no (t : Fin 2) (v : V) (hv : v ∈ pool) (hit : v ∈ (r t).path.verts) :
      v = (row (f t)).base := by
    exact ((r t).disposition v hit).resolve_right fun h =>
      disjoint_left.mp miss hv (mem_union.mpr h)
  refine ⟨fun _ => toBack row cost free i (r 0) (by rw [l]),
    fun _ => toBack row cost free j (r 1) (by rw [q]),fun _ _ => ds (by decide : (0 : Fin 2) ≠ 1),
    ?_,?_⟩
  · intro v hv diff _ _ ha _
    exact (diff ((no 0 v hv ha).trans (by rw [l]))).elim
  · intro v hv diff _ _ ha _
    exact (diff ((no 1 v hv ha).trans (by rw [q]))).elim

end LargeTransversals.Upper.Search

end

section

/-! # The two-link stability test in a reserved region

The two paths starting at a single gate need only be disjoint from
one another away from that gate.  The path supplied at the opposite end
of a long track interval may meet both of them.  Menger's theorem in
their union then gives the two links needed for an exterior ear.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X D : Finset V}
    {σ L c : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall : Finset V} {x y : V} {b : ι → V}

/-- Two routes which have no common vertex beyond their gate. -/
structure BackFork (z : Arms G F X σ a) (wall : Finset V) (c : ℕ) (x : V) where
  l : BackRoute z wall c x
  r : BackRoute z wall c x
  meet : ∀ v ∈ l.path.verts, v ∈ r.path.verts → v = x

theorem FanNet.fork (net : FanNet z wall L c b) (pos : 1 ≤ L) (i : ι) :
    Nonempty (BackFork z wall c (b i)) := by
  obtain ⟨r,h⟩ := net 2 (by omega) (fun _ => i)
  exact ⟨⟨r 0,r 1,fun v hv hv' => (h 0 1 (by decide) v hv hv').1⟩⟩

theorem BackRoute.connected (r : BackRoute z wall c x) : ConnectedOn G r.path.verts :=
  walk_connectedOn r.path.p

theorem BackRoute.touch (r : BackRoute z wall c x) :
    ¬ Disjoint r.path.verts z.d.support.toFinset :=
  not_disjoint_iff.mpr ⟨_,r.path.y_mem,r.path.hy⟩

theorem BackRoute.off (r : BackRoute z wall c x) {A : Finset V}
    (aw : Disjoint A wall) (ad : Disjoint A z.d.support.toFinset)
    {v : V} (hv : v ∈ r.path.verts) (ha : v ∈ A) : v = x := by
  rcases r.disposition v hv with e | h | h
  · exact e
  · exact (disjoint_left.mp aw ha h).elim
  · exact (disjoint_left.mp ad ha h).elim

namespace BackFork

variable (u : BackFork z wall c x)

def core := u.l.path.verts ∪ u.r.path.verts

theorem mem : x ∈ u.core := mem_union_left _ u.l.mem

theorem price : h F z.d.support.toFinset u.core ≤ 2*c :=
  (h_union_le _ _ _ _).trans ((Nat.add_le_add u.l.price u.r.price).trans
    (by rw [two_mul]))

theorem connected : ConnectedOn G u.core :=
  u.l.connected.union u.r.connected (not_disjoint_iff.mpr ⟨x,u.l.mem,u.r.mem⟩)

theorem touch : ¬ Disjoint u.core z.d.support.toFinset :=
  fun h => u.l.touch (disjoint_union_left.mp h).1

theorem meet_D {v : V} (hv : v ∈ u.core) (hd : v ∈ z.d.support.toFinset) :
    v ∈ z.piece := by
  rcases mem_union.mp hv with h | h
  · exact u.l.meet_D h hd
  · exact u.r.meet_D h hd

theorem off {A : Finset V} (aw : Disjoint A wall)
    (ad : Disjoint A z.d.support.toFinset)
    {v : V} (hv : v ∈ u.core) (ha : v ∈ A) : v = x := by
  rcases mem_union.mp hv with h | h
  · exact u.l.off aw ad h ha
  · exact u.r.off aw ad h ha

/-- The paths inside a permitted support from D to the long segment
cannot have a separator of order at most one. -/
private theorem two_links {A C : Finset V} (ha : x ∈ A) (hy : y ∈ A)
    (cc : ConnectedOn G C) (hit : ¬ Disjoint C z.d.support.toFinset)
    (start : y ∈ C) (miss : x ∉ C) :
    ∃ R : Linkage G z.d.support.toFinset A 2, ∀ i, (R.link i).verts ⊆ u.core ∪ C := by
  let H := u.core ∪ C
  suffices flow : ∀ S, Separator G z.d.support.toFinset A (Hᶜ ∪ S) → 2 ≤ S.card by
    obtain ⟨R,free⟩ := linkage_avoiding flow
    refine ⟨R,fun i v hv => ?_⟩
    by_contra no
    exact disjoint_left.mp (free i) hv (mem_compl.mpr no)
  intro S sep
  by_contra! small
  have uniq : ∀ v ∈ S, ∀ w ∈ S, v = w :=
    fun _ hv _ hw => Finset.card_le_one_iff.mp (by omega : S.card ≤ 1) hv hw
  have meetS (B : Finset V) (sub : B ⊆ H) (cb : ConnectedOn G B)
      (d : ¬ Disjoint B z.d.support.toFinset) {v : V} (vb : v ∈ B) (va : v ∈ A) :
      ∃ w ∈ S, w ∈ B := by
    obtain ⟨t,hb,hd⟩ := not_disjoint_iff.mp d
    obtain ⟨q,hq⟩ := cb t hb v vb
    obtain ⟨w,hs,hw⟩ := sep hd va q
    have wb := hq (List.mem_toFinset.mpr hw)
    exact ⟨w,(mem_union.mp hs).resolve_left (fun h => mem_compl.mp h (sub wb)),wb⟩
  obtain ⟨v,hv,vl⟩ := meetS _ (subset_union_left.trans subset_union_left)
    u.l.connected u.l.touch u.l.mem ha
  obtain ⟨w,hw,wr⟩ := meetS _ (subset_union_right.trans subset_union_left)
    u.r.connected u.r.touch u.r.mem ha
  obtain ⟨t,ht,tc⟩ := meetS _ subset_union_right cc hit start hy
  have e := u.meet v vl ((uniq v hv w hw).symm ▸ wr)
  exact miss ((e.symm.trans (uniq v hv t ht)).symm ▸ tc)

/-- A cheap opposite end is enough for the forbidden growth.  The
opposite connected set need not avoid the two physical return routes. -/
theorem no_ear (fit : a.Fits (τ F) (Fintype.card V) σ) {p : G.Walk x y}
    (hp : p.IsPath) (ne : x ≠ y)
    (len : z.d.length/a.scale ≤ p.length)
    (ad : Disjoint p.support.toFinset z.d.support.toFinset)
    (aw : Disjoint p.support.toFinset wall)
    {C : Finset V} (cc : ConnectedOn G C) (hit : ¬ Disjoint C z.d.support.toFinset)
    (start : y ∈ C) (clean : ∀ v ∈ C, v ∈ p.support.toFinset → v = y)
    (piece : ∀ v ∈ C, v ∈ z.d.support.toFinset → v ∈ z.piece)
    (cost : h F z.d.support.toFinset (u.core ∪ C ∪ p.support.toFinset) ≤ 4*a.w) :
    False := by
  have hx := List.mem_toFinset.mpr p.start_mem_support
  have hy := List.mem_toFinset.mpr p.end_mem_support
  obtain ⟨R,sub⟩ := u.two_links hx hy cc hit start (fun h => ne (clean x h hx))
  have inPiece (i : Fin 2) : (R.link i).x ∈ z.piece := by
    rcases mem_union.mp (sub i (R.link i).x_mem) with h | h
    · exact u.meet_D h (R.link i).hx
    · exact piece _ h (R.link i).hx
  have side (i : Fin 2) : (R.link i).y = x ∨ (R.link i).y = y := by
    rcases mem_union.mp (sub i (R.link i).y_mem) with h | h
    · exact Or.inl (u.off aw ad h (R.link i).hy)
    · exact Or.inr (clean _ h (R.link i).hy)
  have apart := R.disjoint (by decide : (0 : Fin 2) ≠ 1)
  have diff := Link.y_ne apart
  have mid : ∃ q : G.Walk (R.link 0).y (R.link 1).y, q.IsPath ∧
      q.support.toFinset = p.support.toFinset ∧ q.length = p.length := by
    rcases side 0 with e | e <;> rcases side 1 with f | f
    · exact (diff (e.trans f.symm)).elim
    · rw [e,f]
      exact ⟨p,hp,rfl,rfl⟩
    · rw [e,f]
      exact ⟨p.reverse,hp.reverse,vertices_reverse _,Walk.length_reverse _⟩
    · exact (diff (e.trans f.symm)).elim
  obtain ⟨q,hq,eq,lq⟩ := mid
  let d : ArmPiece z.toAnchored :=
    ⟨z.lo,z.hi,z.ordered,z.inRange,z.pieceWidth,z.pieceMarks⟩
  apply d.no_ear fit (inPiece 0) (inPiece 1) (Link.x_ne apart)
    (Link.across_exterior apart ad.symm hq eq.le)
  · rw [Link.length_across,lq]
    omega
  · rw [Link.vertices_across,eq]
    exact (h_mono F _ (union_subset
      (union_subset ((sub 0).trans subset_union_left) subset_union_right)
      ((sub 1).trans subset_union_left))).trans cost

end BackFork

/-- Even before forming the auxiliary balls, a clear long gap cannot
be cheap.  This applies to either orientation of the track. -/
theorem FanNet.gap_high (net : FanNet z wall L c b)
    (fit : a.Fits (τ F) (Fintype.card V) σ) (pos : 1 ≤ L) (cost : c ≤ a.w)
    (t : Track G z.P σ) {i j : ι} (hi : b i ∈ z.P) (hj : b j ∈ z.P)
    (gap : t.idx (b i) + z.d.length/a.scale ≤ t.idx (b j))
    (free : Disjoint (t.span (t.idx (b i)) (t.idx (b j))) wall) :
    a.w < h F z.d.support.toFinset (t.span (t.idx (b i)) (t.idx (b j))) := by
  by_contra! low
  obtain ⟨u⟩ := net.fork pos i
  obtain ⟨v⟩ := net.fork pos j
  have scale := fit.scale
  have room : 40 ≤ z.d.length/a.scale :=
    (Nat.le_div_iff_mul_le (by omega : 0 < a.scale)).mpr (fit.large.trans z.toAnchored.length)
  have ne : b i ≠ b j := by
    intro eq
    rw [eq] at gap
    omega
  obtain ⟨p,hp,span,len⟩ := t.slice (by omega : t.idx (b i) ≤ t.idx (b j)) (t.idx_le hj)
    (t.getVert_idx hi) (t.getVert_idx hj)
  have ad : Disjoint p.support.toFinset z.d.support.toFinset :=
    Disjoint.mono_left (span.le.trans (t.span_subset _ _)) z.miss.symm
  have aw : Disjoint p.support.toFinset wall := Disjoint.mono_left span.le free
  refine u.no_ear fit hp ne (by omega) ad aw v.l.connected v.l.touch v.l.mem
    (fun _ => v.l.off aw ad) (fun _ => v.l.meet_D) ?_
  rw [span]
  apply (h_union_le _ _ _ _).trans
  have e := (h_union_le _ _ _ _).trans (Nat.add_le_add u.price v.l.price)
  exact (Nat.add_le_add e low).trans (by omega)

end LargeTransversals.Upper.Search

end

section

/-! # Balls at the far ends of inexpensive short arms

For each gate only its own arm and two physical routes are deleted.
The routes for different gates may overlap.  Any cheap contact with
another gate's data would yield the forbidden ear of `BackFork.no_ear`.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
    {σ c r : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall : Finset V}

/-- The tip is one step past the deleted interval, so that it remains
available as the centre of a ball. -/
structure LowArm (z : Arms G F X σ a) (wall : Finset V) (c : ℕ) where
  base : V
  tip : V
  fork : BackFork z wall c base
  p : G.Walk base tip
  simple : p.IsPath
  diff : base ≠ tip
  len : z.d.length/a.scale ≤ p.length
  away : Disjoint p.support.toFinset z.d.support.toFinset
  clear : Disjoint p.support.toFinset wall
  low : 2*c + h F z.d.support.toFinset (p.support.toFinset.erase tip) ≤ a.w

namespace LowArm

variable (u : LowArm z wall c)

/-- The local deletion, not counting the cycle. -/
def cut := u.fork.core ∪ u.p.support.toFinset.erase u.tip

def closed := u.fork.core ∪ u.p.support.toFinset

def blocked := z.d.support.toFinset ∪ u.cut

noncomputable def ball (r : ℕ) := costBall G F u.blocked {u.tip} r

theorem tip_mem : u.tip ∈ u.p.support.toFinset :=
  List.mem_toFinset.mpr u.p.end_mem_support

theorem base_mem : u.base ∈ u.p.support.toFinset :=
  List.mem_toFinset.mpr u.p.start_mem_support

theorem cut_price : h F z.d.support.toFinset u.cut ≤ a.w :=
  (h_union_le _ _ _ _).trans ((Nat.add_le_add u.fork.price le_rfl).trans u.low)

theorem closed_eq : u.closed = insert u.tip u.cut := by
  unfold closed cut
  rw [← union_insert,insert_erase u.tip_mem]

theorem closed_price : h F z.d.support.toFinset u.closed ≤ a.w + 1 := by
  rw [u.closed_eq]
  exact (h_insert_le _ _ _ _).trans (Nat.add_le_add_right u.cut_price _)

theorem connected : ConnectedOn G u.closed :=
  u.fork.connected.union (walk_connectedOn _)
    (not_disjoint_iff.mpr ⟨u.base,u.fork.mem,u.base_mem⟩)

theorem touch : ¬ Disjoint u.closed z.d.support.toFinset :=
  fun h => u.fork.touch (disjoint_union_left.mp h).1

theorem meet_D (v : V) (hv : v ∈ u.closed) (hd : v ∈ z.d.support.toFinset) :
    v ∈ z.piece := by
  rcases mem_union.mp hv with h | h
  · exact u.fork.meet_D h hd
  · exact (disjoint_left.mp u.away h hd).elim

theorem closed_disjoint (v : LowArm z wall c)
    (apart : Disjoint u.p.support.toFinset v.p.support.toFinset) :
    Disjoint u.closed v.p.support.toFinset := by
  refine disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr ?_,apart⟩
  intro x hx hv
  have e := u.fork.off v.clear v.away hx hv
  exact disjoint_left.mp apart u.base_mem (e ▸ hv)

/-- The cost is charged first to the arm and its two return paths, then
to the witness in the family still present after that deletion. -/
theorem joined_price {A : Finset V} (atTip : u.tip ∈ A)
    (price : h F u.blocked A ≤ r) : h F z.d.support.toFinset (u.closed ∪ A) ≤ a.w + r := by
  have eq : u.closed ∪ A = u.cut ∪ A := by
    rw [u.closed_eq,insert_union,insert_eq_of_mem (mem_union_right _ atTip)]
  rw [eq]
  exact (h_split _ _ _ _).trans (Nat.add_le_add u.cut_price price)

theorem separated (fit : a.Fits (τ F) (Fintype.card V) σ)
    {B : Finset V} (cb : ConnectedOn G B)
    (hits : ¬ Disjoint B z.d.support.toFinset)
    (piece : ∀ v ∈ B, v ∈ z.d.support.toFinset → v ∈ z.piece)
    (miss : Disjoint B (u.p.support.toFinset.erase u.tip))
    (budget : r + h F z.d.support.toFinset B ≤ 3*a.w) :
    Disjoint (u.ball r) B := by
  refine Finset.disjoint_left.mpr ?_
  intro v hv hb
  obtain ⟨A,ca,avoid,ht,va,price⟩ := costBall_mem.mp hv
  have atTip : u.tip ∈ A := by
    obtain ⟨w,hw,h⟩ := not_disjoint_iff.mp ht
    exact mem_singleton.mp h ▸ hw
  have ac : Disjoint A (u.p.support.toFinset.erase u.tip) :=
    Disjoint.mono_right (subset_union_right.trans subset_union_right) avoid
  have ad : Disjoint A z.d.support.toFinset := Disjoint.mono_right subset_union_left avoid
  refine u.fork.no_ear fit u.simple u.diff u.len u.away u.clear
    (ca.union cb (not_disjoint_iff.mpr ⟨v,va,hb⟩))
    (fun h => hits (disjoint_union_left.mp h).2) (mem_union_left _ atTip) ?_ ?_ ?_
  · intro y hy hp
    by_contra ne
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨ac,miss⟩) hy (mem_erase.mpr ⟨ne,hp⟩)
  · intro y hy hd
    exact piece _ ((mem_union.mp hy).resolve_left (fun h => disjoint_left.mp ad h hd)) hd
  · have eq : u.fork.core ∪ (A ∪ B) ∪ u.p.support.toFinset = u.closed ∪ A ∪ B := by
      unfold closed
      ac_rfl
    rw [eq]
    exact (h_union_le _ _ _ _).trans
      ((Nat.add_le_add_right (u.joined_price atTip price) _).trans (by omega))

end LowArm

end LargeTransversals.Upper.Search

end

section

/-! # Packing the low-arm balls -/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset

variable {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
    {σ c : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {wall : Finset V}

namespace LowArm

variable (u : LowArm z wall c)

/-- The neighbouring gate suffices for the two-sided ball estimate.
Only a surviving connecting path is required. -/
theorem volume (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A)
    {y : V} (r : BackRoute z wall c y)
    (outside : y ∉ u.p.support.toFinset.erase u.tip)
    (joined : ¬ Separator G {u.tip} {y} u.blocked) :
    a.w.choose 2 ≤ (u.ball a.w).card := by
  apply costBall_card int conn joined
  refine Disjoint.mono_right (singleton_subset_iff.mpr r.mem)
    (u.separated fit r.connected r.touch (fun _ => r.meet_D) ?_ ?_)
  · refine Finset.disjoint_left.mpr ?_
    intro v hv hp
    have e := r.off u.clear u.away hv (mem_erase.mp hp).2
    exact outside (e ▸ hp)
  · have := u.low
    have := r.price
    omega

/-- The cost in a ball is measured after its own private deletion.
Two intersecting witnesses would jointly bridge the arms, even though
the physical return paths themselves could intersect one another. -/
theorem disjoint (fit : a.Fits (τ F) (Fintype.card V) σ)
    (v : LowArm z wall c) (apart : Disjoint u.p.support.toFinset v.p.support.toFinset) :
    Disjoint (u.ball a.w) (v.ball a.w) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hu hv
  obtain ⟨A,ca,avoid,ht,xa,price⟩ := costBall_mem.mp hv
  have atTip : v.tip ∈ A := by
    obtain ⟨w,hw,h⟩ := not_disjoint_iff.mp ht
    exact mem_singleton.mp h ▸ hw
  have av : Disjoint A u.closed :=
    Disjoint.mono_left (subset_costBall ca avoid ht price)
      (v.separated fit u.connected u.touch u.meet_D
        (Disjoint.mono_right (erase_subset _ _) (u.closed_disjoint v apart)) (by
          have := fit.cheap
          have := u.closed_price
          omega))
  have avoidD : Disjoint A z.d.support.toFinset := Disjoint.mono_right subset_union_left avoid
  have cv := v.connected.union ca (not_disjoint_iff.mpr
    ⟨v.tip,mem_union_right _ v.tip_mem,atTip⟩)
  have ds : Disjoint (v.closed ∪ A) (u.p.support.toFinset.erase u.tip) :=
    Disjoint.mono_right (erase_subset _ _)
      (disjoint_union_left.mpr ⟨v.closed_disjoint u apart.symm,
        Disjoint.mono_right subset_union_right av⟩)
  have piece : ∀ y ∈ v.closed ∪ A, y ∈ z.d.support.toFinset → y ∈ z.piece := by
    intro y hy hd
    exact v.meet_D y ((mem_union.mp hy).resolve_right
      (fun h => disjoint_left.mp avoidD h hd)) hd
  have budget : a.w + h F z.d.support.toFinset (v.closed ∪ A) ≤ 3*a.w := by
    have := v.joined_price atTip price
    omega
  exact disjoint_left.mp (u.separated fit cv
    (fun h => v.touch (disjoint_union_left.mp h).1) piece ds budget)
      hu (mem_union_right _ xa)

/-- Total count of inexpensive arms; no simultaneous routing of all
the test gates is needed. -/
theorem count [Fintype ι] (fit : a.Fits (τ F) (Fintype.card V) σ)
    (A : ι → LowArm z wall c)
    (apart : Pairwise fun i j => Disjoint (A i).p.support.toFinset (A j).p.support.toFinset)
    (big : ∀ i, a.w.choose 2 ≤ ((A i).ball a.w).card) :
    Fintype.card ι < a.bad := by
  classical
  have dis : (↑(univ : Finset ι) : Set _).PairwiseDisjoint (fun i => (A i).ball a.w) :=
    fun _ _ _ _ ne => (A _).disjoint fit (A _) (apart ne)
  have bound := card_le_univ (univ.biUnion fun i => (A i).ball a.w)
  rw [card_biUnion dis] at bound
  have total := (sum_le_sum (s := (univ : Finset ι)) (fun i _ => big i)).trans bound
  simp only [sum_const,card_univ,smul_eq_mul] at total
  by_contra! many
  exact fit.balls.not_ge ((Nat.mul_le_mul_right _ many).trans total)

end LowArm

end LargeTransversals.Upper.Search

end
