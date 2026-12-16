module

public import LPTLCT.Upper.Search.Interface
public import LPTLCT.Upper.Prices

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Local line data for the physical argument

All selected connections are paths of the ambient graph. Prices are
required to satisfy the overlap inequalities on the relevant zone
only, so a row never receives an artificial shortcut through the
transmitting region of another row.
-/

variable {V : Type*}

/-- Restriction of the edges of G to a set U, on the same vertex type. -/
def zone (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D A B : Finset V} {m s L b T : ℕ}

/-- The exclusions defining the residual cost h₀ in a donor row. -/
def avoid (row : Search.Row G F D s L) : Finset V := D ∪ row.cut ∪ row.J

/-- The standard integral price certificate transported to the ambient
graph. Tightness is along the line in the direction from A to B. -/
structure LocalPrices (U : Finset V) (lines : Linkage G A B b) where
  price : V → ℕ
  lo : V → ℕ
  hi : V → ℕ
  value : ℕ
  width : ∀ v, hi v = lo v + (1 + price v)
  off : ∀ v, v ∉ lines.verts → price v = 0
  source : ∀ x ∈ A, lo x = 0
  sink : ∀ y ∈ B, value ≤ hi y
  overlap : ∀ {x y}, x ∈ U → y ∈ U → G.Adj x y → lo y ≤ hi x
  tight : ∀ j, (lines.link j).p.support.IsChain (fun x y => hi x = lo y)
  finish : ∀ j, hi (lines.link j).y = value
  link_cost : ∀ j, ∑ v ∈ (lines.link j).verts, (1 + price v) = value
  duality : lines.verts.card + ∑ v, price v = b * value

/-- A system of b priced lines per row, retained throughout classification. -/
structure LineFamily (R : Search.Field G F D m s L) (b T : ℕ) where
  lines : ∀ i, Linkage G (R.row i).A (R.row i).exits b
  via : ∀ i j, ((lines i).link j).verts ⊆ (R.row i).C ∪ {((lines i).link j).y}
  cost : ∀ i, LocalPrices ((R.row i).C ∪ (R.row i).exits) (lines i)
  value_le : ∀ i, (cost i).value ≤ T
  short : ∀ i j, ((lines i).link j).verts.card ≤ T

namespace LocalPrices
variable {U : Finset V} {lines : Linkage G A B b} (P : LocalPrices U lines)

def weight (v : V) := 1 + P.price v

theorem sum_price : ∑ v, P.price v ≤ b * P.value := by
  rw [← P.duality]; exact Nat.le_add_left _ _

theorem weight_bound (S : Finset V) : ∑ v ∈ S, P.weight v ≤ S.card + b * P.value := by
  simp only [weight,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  exact Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ _)).trans P.sum_price) _

theorem line_bound (j : Fin b) : (lines.link j).verts.card ≤ P.value := by
  have hc := P.link_cost j
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hc
  omega

end LocalPrices

namespace LineFamily
variable {R : Search.Field G F D m s L} (A : LineFamily R b T)

abbrev path (i : Fin m) (j : Fin b) := (A.lines i).link j
abbrev terminal (i : Fin m) (j : Fin b) := (A.path i j).y
def terminals (i : Fin m) := univ.image (A.terminal i)

lemma terminal_inj (i : Fin m) : Function.Injective (A.terminal i) :=
  (A.lines i).y_injective

lemma terminal_exits (i : Fin m) (j : Fin b) : A.terminal i j ∈ (R.row i).exits :=
  (A.path i j).hy

lemma terminal_pool (i : Fin m) (j : Fin b) : A.terminal i j ∈ R.pool :=
  R.sites i (A.terminal_exits i j)

lemma terminal_not_start (i : Fin m) (j : Fin b) : A.terminal i j ∉ (R.row i).J :=
  fun h => Finset.disjoint_left.mp (R.row i).off (A.terminal_exits i j) (mem_union_left _ h)

lemma terminal_card (i : Fin m) : (A.terminals i).card = b := by
  rw [terminals,card_image_of_injective _ (A.terminal_inj i),card_univ,Fintype.card_fin]

theorem off_terminal (i : Fin m) {v : V} (hv : v ∈ (R.row i).exits)
    (new : v ∉ A.terminals i) : (A.cost i).price v = 0 := by
  apply (A.cost i).off v
  intro inside
  obtain ⟨j,hj⟩ := Linkage.mem_verts.mp inside
  exact new (mem_image.mpr ⟨j,mem_univ _,((A.path i j).right v hv (Link.mem_verts.mp hj)).symm⟩)

end LineFamily

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-!
## Dyadic classes of lines

An entry is a row together with its actual terminal vertex. This is a
simple incidence system because the lines of a single row have distinct
terminals. The parent and terminal fibres are literal finite sets.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

abbrev Table (V : Type*) (m : ℕ) := Finset (Fin m × V)

namespace Table

def parents (E : Table V m) (y : V) := univ.filter (fun i => (i,y) ∈ E)
def terms (E : Table V m) (i : Fin m) := univ.filter (fun y => (i,y) ∈ E)
def gates (E : Table V m) := E.image Prod.snd
def rows (E : Table V m) := E.image Prod.fst

variable {E : Table V m} {i : Fin m} {y : V}

omit [Fintype V] in
@[simp] lemma mem_parents : i ∈ parents E y ↔ (i,y) ∈ E := by simp [parents]

@[simp] lemma mem_terms : y ∈ terms E i ↔ (i,y) ∈ E := by simp [terms]

omit [Fintype V] in
lemma mem_gates : y ∈ gates E ↔ ∃ i, (i,y) ∈ E := by
  constructor
  · rintro h
    obtain ⟨⟨i,z⟩,he,rfl⟩ := mem_image.mp h
    exact ⟨i,he⟩
  rintro ⟨i,he⟩
  exact mem_image.mpr ⟨_,he,rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma mem_rows : i ∈ rows E ↔ ∃ y, (i,y) ∈ E := by
  constructor
  · intro h
    obtain ⟨⟨j,y⟩,he,rfl⟩ := mem_image.mp h
    exact ⟨y,he⟩
  rintro ⟨y,he⟩
  exact mem_image.mpr ⟨_,he,rfl⟩

end Table

variable {A : LineFamily R b T}

structure Class (A : LineFamily R b T) where
  entries : Table V m
  nonempty : entries.Nonempty
  low : ℕ
  degree : ℕ
  pow_low : ∃ a : ℕ, low = 2^a
  pow_degree : ∃ a : ℕ, degree = 2^a
  serves : ∀ i y, (i,y) ∈ entries → ∃ j : Fin b, A.terminal i j = y ∧
    low ≤ (A.path i j).verts.card ∧ (A.path i j).verts.card < 2*low

namespace Class

variable (C : Class A)

abbrev gates := Table.gates C.entries
abbrev rows := Table.rows C.entries
abbrev parents := Table.parents C.entries
abbrev terms := Table.terms C.entries

lemma low_pos : 0 < C.low := by obtain ⟨a,h⟩ := C.pow_low; rw [h]; positivity
lemma degree_pos : 0 < C.degree := by obtain ⟨a,h⟩ := C.pow_degree; rw [h]; positivity

def index (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) : Fin b :=
  Classical.choose (C.serves i y he)

abbrev path (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) :=
  A.path i (C.index i y he)

lemma endpoint (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) :
    (C.path i y he).y = y := (Classical.choose_spec (C.serves i y he)).1

lemma band (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) :
    C.low ≤ (C.path i y he).verts.card ∧ (C.path i y he).verts.card < 2*C.low :=
  (Classical.choose_spec (C.serves i y he)).2

lemma short (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) :
    (C.path i y he).verts.card ≤ T := A.short _ _

lemma via (i : Fin m) (y : V) (he : (i,y) ∈ C.entries) :
    (C.path i y he).verts ⊆ (R.row i).C ∪ {y} := by
  have sub : (C.path i y he).verts ⊆ (R.row i).C ∪ {(C.path i y he).y} := A.via _ _
  rwa [C.endpoint] at sub

lemma sub : C.gates ⊆ R.pool := by
  intro y hy
  obtain ⟨i,he⟩ := Table.mem_gates.mp hy
  exact C.endpoint i y he ▸ R.sites i (C.path i y he).hy

lemma line_disjoint {i : Fin m} {y z : V}
    (hy : (i,y) ∈ C.entries) (hz : (i,z) ∈ C.entries) (ne : y ≠ z) :
    Disjoint (C.path i y hy).verts (C.path i z hz).verts := by
  apply (A.lines i).disjoint
  intro eq
  exact ne ((C.endpoint i y hy).symm.trans
    ((congrArg (A.terminal i) eq).trans (C.endpoint i z hz)))

/-- Degree interval before pruning. -/
def Dyadic : Prop := ∀ y ∈ C.gates,
  C.degree ≤ (C.parents y).card ∧ (C.parents y).card < 2*C.degree

/-- Every retained terminal avoids every retained extended start. -/
def ClearStarts : Prop := ∀ i ∈ C.rows, Disjoint C.gates (R.row i).J

/-- Density after the two-sided deletion step. Here q is the original
number of rows, and loss the product of the two bucket counts, with
an additional factor four if starts are to be avoided. -/
structure Pruned (q loss : ℕ) : Prop where
  mass : q*b ≤ 2*loss*C.entries.card
  columns : ∀ y ∈ C.gates, C.degree ≤ 4*(C.parents y).card ∧
    (C.parents y).card < 2*C.degree
  dense : ∀ i ∈ C.rows, b ≤ 4*loss*(C.terms i).card

/-- Return the very same physical paths to the search. -/
def bucket (Δ : ℕ) (lower : ∀ y ∈ C.gates, Δ ≤ (C.parents y).card) :
    Search.Bucket R Δ T where
  gates := C.gates
  sub := C.sub
  parents := C.parents
  degree := lower
  path y _ i hi := C.path i y (Table.mem_parents.mp hi)
  endpoint y _ i hi := C.endpoint i y (Table.mem_parents.mp hi)
  via y _ i hi := C.via i y (Table.mem_parents.mp hi)
  short y _ i hi := C.short i y (Table.mem_parents.mp hi)

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-!
## Restriction to a row, and transport of the dual certificate

We retain the vertex type of the ambient graph. Only edges within
the zone remain, so the statements about disjointness and price
intervals can use the original labels without extra coercions.
-/

open scoped Sym2

variable {V : Type*} {G H : SimpleGraph V} {A B C U : Finset V} {x y : V} {b r : ℕ}

lemma zone_le (G : SimpleGraph V) (U : Finset V) : zone G U ≤ G :=
  fun _ _ e => e.1

lemma support_in_zone (p : (zone G U).Walk x y) (hx : x ∈ U) :
    ∀ v ∈ p.support, v ∈ U := by
  induction p with
  | nil => simpa
  | @cons u v w e p ih =>
    rw [Walk.support_cons]
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact hx
    exact ih e.2.2 t h

def changeGraph (l : Link G A B) (H : SimpleGraph V) (ok : ∀ e ∈ l.p.edges, e ∈ H.edgeSet) :
    Link H A B where
  x := l.x
  y := l.y
  hx := l.hx
  hy := l.hy
  p := l.p.transfer H ok
  isPath := l.isPath.transfer ok
  left v hv h := l.left v hv (by simpa only [Walk.support_transfer] using h)
  right v hv h := l.right v hv (by simpa only [Walk.support_transfer] using h)

variable [DecidableEq V]

@[simp] lemma change_verts (l : Link G A B) (ok) : (changeGraph l H ok).verts = l.verts := by
  simp only [Link.verts,changeGraph,Walk.support_transfer]

lemma inside_zone {l : Link G A B} (sub : l.verts ⊆ U) :
    ∀ e ∈ l.p.edges, e ∈ (zone G U).edgeSet := by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    exact ⟨l.p.adj_of_mem_edges he, sub (Link.mem_verts.mpr (l.p.fst_mem_support_of_mem_edges he)),
      sub (Link.mem_verts.mpr (l.p.snd_mem_support_of_mem_edges he))⟩

def down (M : Linkage G A B b) (U : Finset V) (sub : ∀ i, (M.link i).verts ⊆ U) :
    Linkage (zone G U) A B b where
  link i := changeGraph (M.link i) _ (inside_zone (sub i))
  disjoint := by
    intro i j ne
    rw [change_verts,change_verts]
    exact M.disjoint ne

def up (M : Linkage (zone G U) A B b) : Linkage G A B b where
  link i := changeGraph (M.link i) G
    (fun _ he => edgeSet_mono (zone_le G U) ((M.link i).p.edges_subset_edgeSet he))
  disjoint := by
    intro i j ne
    rw [change_verts,change_verts]
    exact M.disjoint ne

def firstLinks (M : Linkage G A B r) (le : b ≤ r) : Linkage G A B b where
  link j := M.link (Fin.castLE le j)
  disjoint := fun _ _ ne => M.disjoint (fun eq => ne (Fin.ext (congrArg (@Fin.val r) eq)))

@[simp] lemma up_link (M : Linkage (zone G U) A B b) (j : Fin b) :
    ((up M).link j).verts = (M.link j).verts := change_verts _ _

@[simp] lemma up_support (M : Linkage (zone G U) A B b) (j : Fin b) :
    ((up M).link j).p.support = (M.link j).p.support := Walk.support_transfer _ _

@[simp] lemma up_verts (M : Linkage (zone G U) A B b) : (up M).verts = M.verts := by
  simp only [Linkage.verts,up_link]

@[simp] lemma down_link (M : Linkage G A B b) (sub : ∀ i, (M.link i).verts ⊆ U) (j : Fin b) :
    ((down M U sub).link j).verts = (M.link j).verts := change_verts _ _

@[simp] lemma down_verts (M : Linkage G A B b) (sub : ∀ i, (M.link i).verts ⊆ U) :
    (down M U sub).verts = M.verts := by
  simp only [Linkage.verts,down_link]

lemma zone_via (M : Linkage (zone G (C ∪ B)) A B b) (h : A ⊆ C) (j : Fin b) :
    ((up M).link j).verts ⊆ C ∪ {((up M).link j).y} := by
  intro v hv
  rw [up_link] at hv
  have mem := Link.mem_verts.mp hv
  have all := support_in_zone (M.link j).p (mem_union_left _ (h (M.link j).hx)) v mem
  rcases mem_union.mp all with a|a
  · exact mem_union_left _ a
  exact mem_union_right _ (mem_singleton.mpr ((M.link j).right v a mem))

/-- The terminal set itself may be large. Count only the used endpoints. -/
lemma row_volume (M : Linkage G A B r)
    (sub : ∀ j, (M.link j).verts ⊆ C ∪ {(M.link j).y}) : M.verts.card ≤ C.card + r := by
  let E := univ.image fun j => (M.link j).y
  have few : E.card ≤ r := card_image_le.trans (by simp)
  have all : M.verts ⊆ C ∪ E := by
    intro v hv
    obtain ⟨j,hj⟩ := Linkage.mem_verts.mp hv
    rcases mem_union.mp (sub j hj) with a|a
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,(mem_singleton.mp a).symm⟩)
  exact (card_le_card all).trans ((card_union_le _ _).trans (Nat.add_le_add_left few _))

variable [Fintype V]

def localPrice {M : Linkage (zone G U) A B b} (P : Prices M) : LocalPrices U (up M) where
  price := P.price
  lo := P.lo
  hi := P.hi
  value := P.value
  width := P.width
  off v hv := P.off v (by rwa [up_verts] at hv)
  source := P.source
  sink := P.sink
  overlap a b e := P.overlap ⟨e,a,b⟩
  tight j := by rw [up_support]; exact P.tight j
  finish j := P.finish j
  link_cost j := by rw [up_link]; exact P.link_cost j
  duality := by rw [up_verts]; exact P.duality

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Minimum-order lines in each issuing region -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

theorem priced_row (r : Search.Row G F D s L) (less : b < s/2)
    (volume : r.C.card + s/2 ≤ (s/2 - b) * T) :
    ∃ M : Linkage G r.A r.exits b, ∃ P : LocalPrices (r.C ∪ r.exits) M,
      P.value ≤ T ∧ ∀ j, (M.link j).verts ⊆ r.C ∪ {(M.link j).y} := by
  obtain ⟨a,via⟩ := r.paths
  have sub (i : Fin (s/2)) : (a.link i).verts ⊆ r.C ∪ r.exits :=
    (via i).trans (union_subset_union (subset_refl _) (singleton_subset_iff.mpr (a.link i).hy))
  let ref := down a (r.C ∪ r.exits) sub
  have small : ref.verts.card ≤ r.C.card + s/2 := by
    rw [down_verts]
    exact row_volume a via
  obtain ⟨M,⟨P⟩⟩ := priced_linkage (G:=zone G (r.C ∪ r.exits)) (A:=r.A)
    (B:=r.exits) (k:=b) ⟨firstLinks ref less.le⟩
  have bound := (P.value_bound ref).trans (small.trans volume)
  exact ⟨up M,localPrice P,Nat.le_of_mul_le_mul_left bound (Nat.sub_pos_of_lt less),
    zone_via M inter_subset_right⟩

theorem priced_lines (R : Search.Field G F D m s L) (less : b < s/2)
    (volume : ∀ i, (R.row i).C.card + s/2 ≤ (s/2 - b) * T) :
    Nonempty (LineFamily R b T) := by
  choose lines cost bounds using fun i => priced_row (R.row i) less (volume i)
  exact ⟨⟨lines,fun i => (bounds i).2,cost,fun i => (bounds i).1,
    fun i j => ((cost i).line_bound j).trans (bounds i).1⟩⟩

theorem tenth_lines (R : Search.Field G F D m s L) (hs : 10 ≤ s)
    (volume : ∀ i, (R.row i).C.card + s/2 ≤ (s/2 - s/10) * T) :
    Nonempty (LineFamily R (s/10) T) :=
  priced_lines R (by omega) volume

namespace LineFamily

variable (A : LineFamily R b T)

theorem region_weight (i : Fin m) :
    ∑ x ∈ (R.row i).C, (A.cost i).weight x ≤ (R.row i).C.card + b*T :=
  ((A.cost i).weight_bound _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left b (A.value_le i)) _)

lemma in_cell (i : Fin m) (j : Fin b) {x : V} (hx : x ∈ (A.path i j).verts)
    (off : x ≠ A.terminal i j) : x ∈ (R.row i).C :=
  (mem_union.mp (A.via _ _ hx)).resolve_right (fun h => off (mem_singleton.mp h))

lemma only_mark (i : Fin m) (j : Fin b) {x : V} (hx : x ∈ (A.path i j).verts)
    (hj : x ∈ (R.row i).J) : x = (A.path i j).x := by
  have ne : x ≠ A.terminal i j := fun e => A.terminal_not_start _ _ (e ▸ hj)
  have hC := A.in_cell i j hx ne
  have hI := (R.row i).own (mem_inter.mpr ⟨hC,hj⟩)
  exact (A.path i j).left x (mem_inter.mpr ⟨hI,hC⟩) (Link.mem_verts.mp hx)

lemma across_rows {i u : Fin m} (ne : i ≠ u) (j k : Fin b) :
    Disjoint ((A.path i j).verts.erase (A.terminal i j)) (A.path u k).verts := by
  apply Finset.disjoint_left.mpr
  intro x hx hu
  have hC := A.in_cell i j (mem_erase.mp hx).2 (mem_erase.mp hx).1
  rcases mem_union.mp (A.via u k hu) with h|h
  · exact Finset.disjoint_left.mp (R.cells ne) hC (mem_union_left _ h)
  have pool : x ∈ R.pool := (mem_singleton.mp h).symm ▸ A.terminal_pool u k
  exact Finset.disjoint_left.mp (R.external i) pool hC

lemma away_D (i : Fin m) (j : Fin b) : Disjoint (A.path i j).verts D := by
  apply Finset.disjoint_left.mpr
  intro x hx hd
  rcases mem_union.mp (A.via i j hx) with c|e
  · exact Finset.disjoint_left.mp (R.row i).free c (mem_union_left _ hd)
  have pool : x ∈ R.pool := (mem_singleton.mp e).symm ▸ A.terminal_pool i j
  exact Finset.disjoint_left.mp R.miss pool hd

end LineFamily

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## How a dyadic class meets the starts and the other lines -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace Class
variable {A : LineFamily R b T} (C : Class A) {i u : Fin m} {x y z : V}

lemma row_mem (he : (i,y) ∈ C.entries) : i ∈ C.rows := Table.mem_rows.mpr ⟨_,he⟩

lemma gate_mem (he : (i,y) ∈ C.entries) : y ∈ C.gates := Table.mem_gates.mpr ⟨_,he⟩

lemma in_cell (he : (i,y) ∈ C.entries) (hx : x ∈ (C.path i y he).verts) (ne : x ≠ y) :
    x ∈ (R.row i).C :=
  (mem_union.mp (C.via _ _ _ hx)).resolve_right (fun h => ne (mem_singleton.mp h))

lemma away_D (he : (i,y) ∈ C.entries) : Disjoint (C.path i y he).verts D :=
  A.away_D _ _

lemma away_pool (he : (i,y) ∈ C.entries) :
    Disjoint ((C.path i y he).verts.erase y) R.pool := by
  apply Finset.disjoint_left.mpr
  intro v hv pool
  exact Finset.disjoint_left.mp (R.external i) pool
    (C.in_cell he (mem_erase.mp hv).2 (mem_erase.mp hv).1)

lemma only_mark (he : (i,y) ∈ C.entries) (hx : x ∈ (C.path i y he).verts)
    (mark : x ∈ (R.row i).J) : x = (C.path i y he).x :=
  A.only_mark i (C.index i y he) hx mark

lemma clean_j (clean : C.ClearStarts) (he : (i,y) ∈ C.entries) (hu : u ∈ C.rows)
    (hx : x ∈ (C.path i y he).verts) (atJ : x ∈ (R.row u).J) :
    i = u ∧ x = (C.path i y he).x := by
  by_cases eq : i = u
  · subst u
    exact ⟨rfl,C.only_mark he hx atJ⟩
  have diff : x ≠ y := fun h =>
    Finset.disjoint_left.mp (clean u hu) (C.gate_mem he) (h ▸ atJ)
  exact (Finset.disjoint_left.mp (R.cells eq) (C.in_cell he hx diff)
    (mem_union_right _ atJ)).elim

lemma off_other (clean : C.ClearStarts) (he : (i,y) ∈ C.entries)
    (hu : u ∈ C.rows) (ne : i ≠ u) :
    Disjoint (C.path i y he).verts (R.row u).J :=
  Finset.disjoint_left.mpr (fun _ hx hj => ne (C.clean_j clean he hu hx hj).1)

lemma interior_off_starts (he : (i,y) ∈ C.entries) (u : Fin m) :
    Disjoint (((C.path i y he).verts.erase y).erase (C.path i y he).x) (R.row u).J := by
  apply Finset.disjoint_left.mpr
  intro a ha mark
  obtain ⟨diff,ha⟩ := mem_erase.mp ha
  obtain ⟨last,inside⟩ := mem_erase.mp ha
  by_cases eq : i = u
  · subst u
    exact diff (C.only_mark he inside mark)
  exact Finset.disjoint_left.mp (R.cells eq) (C.in_cell he inside last) (mem_union_right _ mark)

lemma private_part (hy : (i,y) ∈ C.entries) (hz : (u,z) ∈ C.entries) (ne : i ≠ u) :
    Disjoint ((C.path i y hy).verts.erase y) (C.path u z hz).verts := by
  have h := A.across_rows ne (C.index i y hy) (C.index u z hz)
  have eq : A.terminal i (C.index i y hy) = y := C.endpoint _ _ hy
  rw [eq] at h
  exact h

lemma disjoint (hy : (i,y) ∈ C.entries) (hz : (u,z) ∈ C.entries) (ne : y ≠ z) :
    Disjoint (C.path i y hy).verts (C.path u z hz).verts := by
  by_cases eq : i = u
  · subst u
    exact C.line_disjoint hy hz ne
  apply Finset.disjoint_left.mpr
  intro v hv h
  by_cases hit : v=y
  · exact Finset.disjoint_left.mp (C.private_part hz hy (Ne.symm eq))
      (mem_erase.mpr ⟨fun same => ne (hit.symm.trans same),h⟩) hv
  exact Finset.disjoint_left.mp (C.private_part hy hz eq) (mem_erase.mpr ⟨hit,hv⟩) h

lemma distinct_marks (hy : (i,y) ∈ C.entries) (hz : (i,z) ∈ C.entries) (ne : y ≠ z) :
    (C.path i y hy).x ≠ (C.path i z hz).x := by
  intro eq
  exact Finset.disjoint_left.mp (C.disjoint hy hz ne)
    (C.path i y hy).x_mem (eq.symm ▸ (C.path i z hz).x_mem)

lemma upper : C.low ≤ T := by
  obtain ⟨⟨i,y⟩,he⟩ := C.nonempty
  exact (C.band i y he).1.trans (C.short i y he)

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Double counting the row-terminal incidence table -/

namespace Table

variable {V : Type*} [DecidableEq V] [Fintype V] {m : ℕ} {E H : Table V m}

omit [Fintype V] in
lemma parents_card (E : Table V m) (y : V) :
    (parents E y).card = (E.filter fun z => z.2 = y).card := by
  apply card_bij (fun i _ => (i,y))
  · exact fun _ hi => mem_filter.mpr ⟨mem_parents.mp hi,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1
  · rintro ⟨i,v⟩ h
    obtain ⟨hi,hv⟩ := mem_filter.mp h
    change v=y at hv
    subst v
    exact ⟨i,mem_parents.mpr hi,rfl⟩

lemma terms_card (E : Table V m) (i : Fin m) :
    (terms E i).card = (E.filter fun z => z.1 = i).card := by
  apply card_bij (fun y _ => (i,y))
  · exact fun _ hy => mem_filter.mpr ⟨mem_terms.mp hy,rfl⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2
  · rintro ⟨j,y⟩ h
    obtain ⟨hy,hj⟩ := mem_filter.mp h
    change j=i at hj
    subst j
    exact ⟨y,mem_terms.mpr hy,rfl⟩

omit [Fintype V] in
theorem sum_parents (E : Table V m) : ∑ y ∈ gates E, (parents E y).card = E.card := by
  simp_rw [parents_card]
  rw [sum_card_fiberwise_eq_card_filter E (gates E) Prod.snd,gates,
    filter_true_of_mem (fun _ h => mem_image_of_mem Prod.snd h)]

theorem sum_terms (E : Table V m) : ∑ i ∈ rows E, (terms E i).card = E.card := by
  simp_rw [terms_card]
  rw [sum_card_fiberwise_eq_card_filter E (rows E) Prod.fst,rows,
    filter_true_of_mem (fun _ h => mem_image_of_mem Prod.fst h)]

omit [Fintype V] in
lemma parents_mono (sub : H ⊆ E) (y : V) : parents H y ⊆ parents E y :=
  fun _ hi => mem_parents.mpr (sub (mem_parents.mp hi))

omit [Fintype V] in
lemma gates_mono (sub : H ⊆ E) : gates H ⊆ gates E := image_subset_image sub

omit [Fintype V] [DecidableEq V] in
lemma rows_mono (sub : H ⊆ E) : rows H ⊆ rows E := image_subset_image sub

omit [Fintype V] in
lemma parents_rows (E : Table V m) (y : V) : parents E y ⊆ rows E :=
  fun _ h => mem_rows.mpr ⟨y,mem_parents.mp h⟩

lemma terms_gates (E : Table V m) (i : Fin m) : terms E i ⊆ gates E :=
  fun _ h => mem_gates.mpr ⟨i,mem_terms.mp h⟩

omit [Fintype V] in
lemma columns_le (E : Table V m) (d : ℕ)
    (upper : ∀ y ∈ gates E, (parents E y).card ≤ d) :
    E.card ≤ (gates E).card * d := by
  calc
    _ = ∑ y ∈ gates E, (parents E y).card := (sum_parents E).symm
    _ ≤ ∑ _y ∈ gates E, d := sum_le_sum upper
    _ = _ := by rw [sum_const,smul_eq_mul]

end Table

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace Class

variable {A : LineFamily R b T} {C : Class A} {q loss : ℕ}

lemma gates_nonempty (C : Class A) : C.gates.Nonempty := C.nonempty.image _

lemma rows_nonempty (C : Class A) : C.rows.Nonempty := C.nonempty.image _

lemma all_terms (C : Class A) (i : Fin m) : C.terms i ⊆ A.terminals i := by
  intro y hy
  obtain ⟨j,hj,_⟩ := C.serves _ _ (Table.mem_terms.mp hy)
  exact mem_image.mpr ⟨j,mem_univ _,hj⟩

lemma row_le (C : Class A) (i : Fin m) : (C.terms i).card ≤ b :=
  (card_le_card (C.all_terms i)).trans_eq (A.terminal_card i)

theorem Dyadic.lower (dy : C.Dyadic) : C.gates.card * C.degree ≤ C.entries.card := by
  calc
    _ = ∑ _y ∈ C.gates, C.degree := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ y ∈ C.gates, (C.parents y).card := sum_le_sum (fun _ hy => (dy _ hy).1)
    _ = _ := Table.sum_parents _

theorem Dyadic.upper (dy : C.Dyadic) : C.entries.card ≤ C.gates.card * (2*C.degree) :=
  Table.columns_le _ _ (fun _ hy => (dy _ hy).2.le)

theorem Pruned.lower (pr : C.Pruned q loss) :
    C.gates.card * C.degree ≤ 4*C.entries.card := by
  calc
    _ = ∑ _y ∈ C.gates, C.degree := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ y ∈ C.gates, 4*(C.parents y).card := sum_le_sum (fun _ hy => (pr.columns _ hy).1)
    _ = _ := by rw [← mul_sum,Table.sum_parents]

theorem Pruned.upper (pr : C.Pruned q loss) : C.entries.card ≤ C.gates.card * (2*C.degree) :=
  Table.columns_le _ _ (fun _ hy => (pr.columns _ hy).2.le)

theorem Pruned.delta (pr : C.Pruned q loss) (y : V) (hy : y ∈ C.gates) :
    (C.degree+3)/4 ≤ (C.parents y).card ∧ (C.parents y).card < 8*((C.degree+3)/4) := by
  have := pr.columns y hy
  omega

end Class

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## The original rows and removal of terminals on the retained starts -/

open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace LineFamily
variable (A : LineFamily R b T)

def supply (S : Finset (Fin m)) : Table V m :=
  (S ×ˢ (univ : Finset (Fin b))).image fun z => (z.1,A.terminal z.1 z.2)

lemma mem_supply {S : Finset (Fin m)} {i : Fin m} {y : V} :
    (i,y) ∈ A.supply S ↔ i ∈ S ∧ ∃ j, A.terminal i j = y := by
  constructor
  · intro e
    obtain ⟨⟨u,j⟩,h,eq⟩ := mem_image.mp e
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    exact ⟨(mem_product.mp h).1,j,he⟩
  · rintro ⟨h,j,rfl⟩
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩

lemma supply_card (S : Finset (Fin m)) : (A.supply S).card = S.card * b := by
  have inj : Function.Injective (fun z : Fin m × Fin b => (z.1,A.terminal z.1 z.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ eq
    have same : i=k := (Prod.mk.inj eq).1
    subst k
    exact Prod.ext rfl (A.terminal_inj i (Prod.mk.inj eq).2)
  rw [supply,card_image_of_injective _ inj,card_product,card_univ,Fintype.card_fin]

lemma rows_supply (S : Finset (Fin m)) : Table.rows (A.supply S) ⊆ S := by
  intro i hi
  obtain ⟨y,hy⟩ := Table.mem_rows.mp hi
  exact (A.mem_supply.mp hy).1

lemma supply_start {S : Finset (Fin m)} {p : Fin m × V} (hp : p ∈ A.supply S) :
    p.2 ∉ (R.row p.1).J := by
  rcases p with ⟨i,y⟩
  obtain ⟨_,j,rfl⟩ := A.mem_supply.mp hp
  exact A.terminal_not_start i j

end LineFamily

/-- A row is kept and the terminal of the given incidence is outside
every kept row. -/
def retain (R : Search.Field G F D m s L) (p : Fin m × V) (S : Finset (Fin m)) : Prop :=
  p.1 ∈ S ∧ ∀ i ∈ S, p.2 ∉ (R.row i).J

/-- For one incidence at least a quarter of all choices keep the row
and exclude the possible blocking row. -/
theorem retain_count (p : Fin m × V) (off : p.2 ∉ (R.row p.1).J) :
    (univ : Finset (Fin m)).powerset.card ≤
      4 * (univ.powerset.filter (retain R p)).card := by
  obtain ⟨j,unique⟩ : ∃ j : Fin m, ∀ i, p.2 ∈ (R.row i).J → i=j := by
    by_cases blocked : ∃ i, p.2 ∈ (R.row i).J
    · obtain ⟨j,hj⟩ := blocked
      refine ⟨j,fun i hi => ?_⟩
      by_contra ne
      exact Finset.disjoint_left.mp (R.starts ne) hi hj
    exact ⟨p.1,fun i hi => (blocked ⟨i,hi⟩).elim⟩
  let W := (univ : Finset (Fin m)) \ {p.1,j}
  have cap : (univ : Finset (Fin m)).card ≤ W.card + 2 := by
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
    exact (card_insert_le _ _).trans (by simp)
  have enough : W.powerset.card ≤ (univ.powerset.filter (retain R p)).card := by
    have missing (S : Finset (Fin m)) (h : S ∈ W.powerset) : p.1 ∉ S :=
      fun hi => (mem_sdiff.mp (mem_powerset.mp h hi)).2 (by simp)
    apply card_le_card_of_injOn (fun S => insert p.1 S)
    · intro S hS
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),mem_insert_self _ _,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact off
      intro hb
      have hi' := mem_powerset.mp hS hi
      exact (mem_sdiff.mp hi').2 (by simp [unique i hb])
    · intro S hs T ht eq
      have er := congrArg (fun X : Finset (Fin m) => X.erase p.1) eq
      simpa only [erase_insert (missing S hs),erase_insert (missing T ht)] using er
  refine le_trans ?_ (Nat.mul_le_mul_left 4 enough)
  rw [card_powerset,card_powerset]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) cap).trans
    (by rw [pow_add]; exact le_of_eq (by ring))

/-- A deterministic double count gives the simultaneous deletion of
blocking rows without a probability space. -/
theorem separate_starts (E : Table V m) (off : ∀ p ∈ E, p.2 ∉ (R.row p.1).J) :
    ∃ H ⊆ E, E.card ≤ 4*H.card ∧
      ∀ i ∈ Table.rows H, Disjoint (Table.gates H) (R.row i).J := by
  let all := (univ : Finset (Fin m)).powerset
  let kept (S : Finset (Fin m)) := E.filter (fun p => retain R p S)
  have some : all.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨S,_,opt⟩ := exists_max_image all (fun S => (kept S).card) some
  refine ⟨kept S,filter_subset _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr some)
    calc
      _ = ∑ _p ∈ E, all.card := by rw [sum_const,smul_eq_mul,mul_comm]
      _ ≤ ∑ p ∈ E, 4 * (all.filter (retain R p)).card :=
        sum_le_sum (fun p hp => retain_count p (off p hp))
      _ = ∑ U ∈ all, 4*(kept U).card := by
        simp only [kept,card_filter,← mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _U ∈ all, 4*(kept S).card := sum_le_sum (fun U hu => Nat.mul_le_mul_left _ (opt U hu))
      _ = _ := by rw [sum_const,smul_eq_mul]
  · intro i hi
    obtain ⟨x,hx⟩ := Table.mem_rows.mp hi
    apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨j,hj⟩ := Table.mem_gates.mp hy
    exact (mem_filter.mp hj).2.2 i (mem_filter.mp hx).2.1

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## Selecting common ranges of length and terminal degree -/

section Scales

/-- One binary order class contains at least the average number of entries. -/
lemma binary_class {α : Type*} (E : Finset α) (w : α → ℕ) {n : ℕ}
    (ne : E.Nonempty) (ok : ∀ x ∈ E, 0 < w x ∧ w x < 2^n) :
    ∃ j < n, (E.filter (fun x => Nat.log 2 (w x) = j)).Nonempty ∧
      E.card ≤ n * (E.filter (fun x => Nat.log 2 (w x) = j)).card := by
  let label (x : α) := Nat.log 2 (w x)
  let S := E.image label
  have sub : S ⊆ range n := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (ok x hx).1.ne' (ok x hx).2)
  have size : S.card ≤ n := (card_le_card sub).trans_eq (card_range _)
  obtain ⟨j,hj,opt⟩ := exists_max_image S (fun j => (E.filter (fun x => label x = j)).card)
    (ne.image label)
  refine ⟨j,mem_range.mp (sub hj),?_,?_⟩
  · obtain ⟨x,hx,h⟩ := mem_image.mp hj
    exact ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  calc
    _ = ∑ k ∈ S, (E.filter fun x => label x = k).card := by
      rw [sum_card_fiberwise_eq_card_filter E S label]
      congr 1
      exact (filter_true_of_mem (fun x hx => mem_image_of_mem label hx)).symm
    _ ≤ ∑ _k ∈ S, (E.filter fun x => label x = j).card := sum_le_sum opt
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ size

lemma order_interval {n j : ℕ} (pos : 0 < n) (logEq : Nat.log 2 n = j) :
    2^j ≤ n ∧ n < 2*(2^j) := by
  subst j
  refine ⟨Nat.pow_log_le_self _ pos.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) n

end Scales

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

variable {M N : ℕ}

namespace LineFamily
variable (A : LineFamily R b T)

/-- Order of the unique line of row i ending at y, or zero when no
such line exists. -/
def lengthOf (p : Fin m × V) :=
  ∑ j : Fin b, if A.terminal p.1 j = p.2 then (A.path p.1 j).verts.card else 0

lemma lengthOf_eq {i : Fin m} {y : V} {j : Fin b} (eq : A.terminal i j = y) :
    A.lengthOf (i,y) = (A.path i j).verts.card := by
  rw [lengthOf,sum_eq_single j _ (by simp)]
  · exact ite_eq_left eq
  intro k _ ne
  exact ite_eq_right (fun e => ne (A.terminal_inj i (e.trans eq.symm)))

lemma length_range {S : Finset (Fin m)} (ht : T < 2^N) (p : Fin m × V)
    (hp : p ∈ A.supply S) : 0 < A.lengthOf p ∧ A.lengthOf p < 2^N := by
  rcases p with ⟨i,y⟩
  obtain ⟨_,j,eq⟩ := A.mem_supply.mp hp
  rw [A.lengthOf_eq eq]
  exact ⟨card_pos.mpr ⟨_,(A.path i j).x_mem⟩, (A.short i j).trans_lt ht⟩

/-- First classify the entries by path order, then classify by the
number of retained paths ending at the same gate. The latter step
keeps all or none of the entries at each gate. -/
theorem classify (S : Finset (Fin m)) (E : Table V m) (sub : E ⊆ A.supply S)
    (ne : E.Nonempty) (size : S.card < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.entries ⊆ E ∧ C.Dyadic ∧ E.card ≤ M*N*C.entries.card := by
  obtain ⟨a,_,ne₁,mass₁⟩ := binary_class E A.lengthOf ne (fun p hp =>
    A.length_range time p (sub hp))
  let H := E.filter (fun p => Nat.log 2 (A.lengthOf p) = a)
  have first : H ⊆ E := filter_subset _ _
  let degree (y : V) := (Table.parents H y).card
  have range (p : Fin m × V) (hp : p ∈ H) : 0 < degree p.2 ∧ degree p.2 < 2^M := by
    have above : Table.parents H p.2 ⊆ S :=
      (Table.parents_rows _ _).trans ((Table.rows_mono (first.trans sub)).trans (A.rows_supply S))
    exact ⟨card_pos.mpr ⟨p.1,Table.mem_parents.mpr hp⟩,(card_le_card above).trans_lt size⟩
  obtain ⟨j,_,ne₂,mass₂⟩ := binary_class H (fun p => degree p.2) ne₁ range
  let K := H.filter (fun p => Nat.log 2 (degree p.2) = j)
  have second : K ⊆ H := filter_subset _ _
  let C : Class A := {
    entries := K
    nonempty := ne₂
    low := 2^a
    degree := 2^j
    pow_low := ⟨a,rfl⟩
    pow_degree := ⟨j,rfl⟩
    serves := by
      intro i y he
      have h := second he
      have orig := sub (first h)
      obtain ⟨_,k,hk⟩ := A.mem_supply.mp orig
      have span := order_interval (A.length_range time (i,y) orig).1 (mem_filter.mp h).2
      rw [A.lengthOf_eq hk] at span
      exact ⟨k,hk,span⟩ }
  refine ⟨C,second.trans first,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := Table.mem_gates.mp hy
    have hit : Nat.log 2 (degree y) = j := (mem_filter.mp hi).2
    have whole : Table.parents K y = Table.parents H y := by
      apply Subset.antisymm (Table.parents_mono second _)
      exact fun u hu => Table.mem_parents.mpr (mem_filter.mpr ⟨Table.mem_parents.mp hu,hit⟩)
    change 2^j ≤ (Table.parents K y).card ∧ (Table.parents K y).card < 2*2^j
    rw [whole]
    exact order_interval (range (i,y) (second hi)).1 hit
  · have bound : E.card ≤ N * (M * K.card) := mass₁.trans (Nat.mul_le_mul_left _ mass₂)
    exact bound.trans_eq (by change N*(M*K.card) = M*N*K.card; ring)

end LineFamily

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

/-! ## The two dyadic classifications, with or without avoiding the starts -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace LineFamily
variable (A : LineFamily R b T) {M N : ℕ}

theorem dyadic (S : Finset (Fin m)) (ne : S.Nonempty) (pos : 0 < b)
    (size : S.card < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.rows ⊆ S ∧ C.Dyadic ∧ S.card * b ≤ (M*N) * C.entries.card := by
  have full : (A.supply S).Nonempty := card_pos.mp (by
    rw [A.supply_card]; exact Nat.mul_pos (card_pos.mpr ne) pos)
  obtain ⟨C,sub,dy,bound⟩ := A.classify S (A.supply S) (subset_refl _) full size time
  rw [A.supply_card] at bound
  exact ⟨C,(Table.rows_mono sub).trans (A.rows_supply _),dy,bound⟩

theorem dyadic_clear (S : Finset (Fin m)) (ne : S.Nonempty) (pos : 0 < b)
    (size : S.card < 2^M) (time : T < 2^N) :
    ∃ C : Class A, C.rows ⊆ S ∧ C.ClearStarts ∧ C.Dyadic ∧
      S.card * b ≤ (4*M*N) * C.entries.card := by
  obtain ⟨E,sub,kept,clear⟩ := separate_starts (R:=R) (A.supply S)
    (fun _ hp => A.supply_start hp)
  rw [A.supply_card] at kept
  have nonempty : E.Nonempty := by
    apply card_pos.mp
    have := Nat.mul_pos (card_pos.mpr ne) pos
    omega
  obtain ⟨C,part,dy,bound⟩ := A.classify S E sub nonempty size time
  refine ⟨C,(Table.rows_mono (part.trans sub)).trans (A.rows_supply _),?_,dy,?_⟩
  · exact fun i hi => Disjoint.mono_left (Table.gates_mono part)
      (clear i (Table.rows_mono part hi))
  · exact kept.trans ((Nat.mul_le_mul_left 4 bound).trans_eq (by ring))

end LineFamily

end LargeTransversals.Upper.Physical

end

end
