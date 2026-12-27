module

public import Six.Tree
public import Six.GeometryProjection
public import Six.MarkerDefs
public import Six.DirectionDefs

/-! The labelled word graph before restriction to a distance class. -/

@[expose] public section

namespace Six

open Finset Geo

/-- All choices needed to define the graph. The table on the whole leaf
set provides the extra marker. -/
structure GraphData (Ω α : Type) [DecidableEq Ω] [Fintype Ω]
    (d R D E r k kM : ℕ) where
  tree : Tree Ω d R
  h : ℕ
  dec : Decoder Ω
  f : UniformTable Ω α (Grid E r)
  locality : UniformLocal f
  leaves : Fintype.card Ω ≤ D
  q0 : Grid E r
  index : Pattern Ω → Node Ω → Fin D
  index_inj (P : Pattern Ω) : tree.Legal h P →
    Set.InjOn (index P) (↑(tree.layer (heightOf h P)) : Set (Node Ω))
  marker : Marker (Pattern Ω) (Grid E r) kM
  dir : DirectionPolicy (Pattern Ω) (Pattern Ω) (Pattern Ω × Node Ω) (Node Ω)
    (Dir E) (Grid E r) (pivots D E r) k

namespace GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R D E r k kM : ℕ}
variable (G : GraphData Ω α d R D E r k kM)

def active (P L : Pattern Ω) : Pattern Ω := G.tree.layer (heightOf G.h P) \ L

def coeff (P L : Pattern Ω) (i : ↥(G.active P L)) : Fin D := G.index P i.val

def vals (P L : Pattern Ω) (x : Ω → α) (i : ↥(G.active P L)) : Grid E r :=
  G.f P i.val x

def mark (P : Pattern Ω) (x : Ω → α) : Grid E r := G.f P univ x

def payload (L : Pattern Ω) (x : Ω → α) (i : Pattern Ω × Node Ω) : Grid E r :=
  if i.2 ⊆ cover L then G.f i.1 i.2 x else G.q0

def out (P L : Pattern Ω) (x : Ω → α) (j : Node Ω) : Grid E r :=
  if j ∈ G.active P L then G.f P j x else G.q0

def low (P : Pattern Ω) (x y : Ω → α) : Prop :=
  ∀ Q ⊂ P, ∀ i ∈ G.tree.pos G.h Q, G.f Q i x = G.f Q i y

structure Edge (P L : Pattern Ω) (x y : Ω → α) : Prop where
  valid : G.tree.Valid G.h G.dec P L
  agrees : ∀ i ∈ cover L, x i = y i
  lower : G.low P x y
  marked : G.marker.rel (G.mark P x) (G.mark P y) L
  direction : ∃ w : Dir E, w ≠ 0 ∧ Along (G.coeff P L) (G.vals P L x) (G.vals P L y) w ∧
    G.dir.ok P w L (G.payload L x) (G.out P L x) (G.out P L y)

variable {G} {P L : Pattern Ω} {x y : Ω → α}

theorem payload_eq (G : GraphData Ω α d R D E r k kM)
    (he : ∀ i ∈ cover L, x i = y i) : G.payload L x = G.payload L y := by
  funext i
  unfold payload
  split
  · rename_i h
    exact G.locality _ _ _ _ (fun a ha => he _ (h ha))
  · rfl

theorem Edge.symm (e : G.Edge P L x y) : G.Edge P L y x := by
  obtain ⟨w, hw, ha, hd⟩ := e.direction
  refine ⟨e.valid, fun a h => (e.agrees a h).symm,
    fun Q hQ i hi => (e.lower Q hQ i hi).symm, G.marker.symm e.marked,
    -w, neg_ne_zero.mpr hw, ha.symm, ?_⟩
  rw [← G.payload_eq e.agrees]
  exact G.dir.symm hd

theorem Edge.ne (e : G.Edge P L x y) : x ≠ y := by
  rintro rfl
  exact G.marker.loopless e.marked

variable (G) in
def graph : SimpleGraph (Ω → α) where
  Adj x y := ∃ P L, G.Edge P L x y
  symm := ⟨by
    rintro x y ⟨P, L, e⟩
    exact ⟨P, L, e.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨P, L, e⟩
    exact e.ne rfl⟩

variable (G) in
def induced (V : Finset (Ω → α)) : SimpleGraph ↥V :=
  G.graph.induce (↑V : Set (Ω → α))

theorem Edge.adj (e : G.Edge P L x y) : G.graph.Adj x y := ⟨P, L, e⟩

theorem coeff_injective (G : GraphData Ω α d R D E r k kM)
    (hp : G.tree.Legal G.h P) :
    Function.Injective (G.coeff P L) := by
  intro i j he
  exact Subtype.ext (G.index_inj P hp (mem_sdiff.mp i.property).1
    (mem_sdiff.mp j.property).1 he)

end GraphData
end Six
