module

public import LPTLCT.Upper.Rail.RandomRouting
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

section

/-!
# Blocks of two rails

A matching of the positions of the rails is given by an involution exchanging
the two sides. Its projection to blocks is allowed to have multiplicities.
-/

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-- A block is specified by a side and its ordinal on that side. -/
abbrev Block (n : ℕ) := Bool × Fin n

/-- A position in one of the blocks of the two rails. -/
abbrev Position (n d : ℕ) := Block n × Fin d

variable {n d L : ℕ}

/-- The underlying simple graph of the block matching. For arbitrary maps
we require a certificate in each direction. For involutions they are equivalent. -/
def graph (p : Position n d → Position n d) : SimpleGraph (Block n) where
  Adj x y := x ≠ y ∧ (∃ i, (p (x,i)).1 = y) ∧ ∃ j, (p (y,j)).1 = x
  symm := by
    constructor
    rintro x y ⟨hne,hxy,hyx⟩
    exact ⟨hne.symm,hyx,hxy⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidable (p : Position n d → Position n d) :
    DecidableRel (graph p).Adj := fun x y => by
  change Decidable (x ≠ y ∧ (∃ i, (p (x,i)).1 = y) ∧ ∃ j, (p (y,j)).1 = x)
  infer_instance

/-- A piece of the block graph, on the type of its own vertices. -/
abbrev pieceGraph (p : Position n d → Position n d) (X : Finset (Block n)) :
    SimpleGraph X := (graph p).induce (X : Set (Block n))

theorem pieceGraph_edge {p : Position n d → Position n d} {X : Finset (Block n)}
    {x y : X} (h : (pieceGraph p X).Adj x y) :
    ∃ i, (p (x.1,i)).1 = y.1 := h.2.1

/-- A matching of repeated block pairs, with two positions on the first
rail exhibiting each repetition. -/
structure Repeated (p : Position n d → Position n d) where
  F : Finset (Block n)
  te : Block n → Fin d × Fin d
  left : ∀ x ∈ F, x.1 = false
  ne : ∀ x ∈ F, (te x).1 ≠ (te x).2
  same : ∀ x ∈ F, (p (x,(te x).1)).1 = (p (x,(te x).2)).1
  inj : Set.InjOn (fun x => (p (x,(te x).1)).1) (F : Set (Block n))
  lower : n * d ≤ 2 * d ^ 3 * F.card

/-- A family of expanding pieces obtained after deleting few edges. -/
structure Pieces (p : Position n d → Position n d) (L : ℕ) where
  parts : Finset (Finset (Block n))
  disj : (parts : Set (Finset (Block n))).PairwiseDisjoint id
  nonempty : ∀ X ∈ parts, X.Nonempty
  large : n ≤ ∑ X ∈ parts, X.card
  minimum : ∀ X ∈ parts, ∀ v : X, d ≤ 8 * (pieceGraph p X).degree v
  maximum : ∀ X ∈ parts, ∀ v : X, (pieceGraph p X).degree v ≤ d
  expansion : ∀ X ∈ parts, ∀ A : Finset X,
    d * min A.card Aᶜ.card ≤ 16 * L * ∑ v ∈ A, ((pieceGraph p X).neighborFinset v ∩ Aᶜ).card

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Projecting the local connections back to matching positions

The local connections determine a set of positions closed under the
matching. The last field records that no component is detached from
all the prescribed pairs.
-/

variable {n d : ℕ} {I : Type*} [Fintype I]

/-- Positions carrying matching edges in one piece. -/
structure Projection (p : Position n d → Position n d) (X : Finset (Block n)) (S : Finset X)
    (a b : I → X) where
  F : Finset (Position n d)
  closed : ∀ f ∈ F, f.1 ∈ X ∧ p f ∈ F
  ends : ∀ v ∈ S, (F.filter fun f => f.1 = v.val).card =
    (univ.filter fun i => a i = v).card + (univ.filter fun i => b i = v).card
  internal : ∀ v : X, v ∉ S →
    (F.filter fun f => f.1 = v.val).card = 0 ∨ (F.filter fun f => f.1 = v.val).card = 2
  propagation : ∀ q : Block n → Prop, (∀ f ∈ F, q f.1 ↔ q (p f).1) →
    (∀ i, q (a i).val ↔ q (b i).val) ∧ (∀ f ∈ F, ∃ i, q f.1 ↔ q (a i).val)

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Matching positions realizing one simple path of blocks

The two matching positions for its first edge are fresh because its
initial block cannot be visited by the remaining path. This observation
suffices for the degree identities. Length at least two ensures that
each used matching edge touches an interior block.
-/

variable {n d : ℕ} {p : Position n d → Position n d}
  {X : Finset (Block n)} {x y z : X}

def posDegree (F : Finset (Position n d)) (v : Block n) : ℕ :=
  (F.filter fun f => f.1 = v).card

theorem posDegree_step (F : Finset (Position n d)) (e : Position n d)
    (fresh : e ∉ F) (v : Block n) :
    posDegree (insert e F) v = posDegree F v + if e.1 = v then 1 else 0 := by
  by_cases eq : e.1 = v
  · have no : e ∉ F.filter (fun f => f.1 = v) := fun h => fresh (mem_filter.mp h).1
    simp [posDegree,filter_insert,eq,no]
  · simp [posDegree,filter_insert,eq]

/-- The matching edges on a single path, represented by both positions. -/
structure Realized (w : (pieceGraph p X).Walk x y) where
  F : Finset (Position n d)
  closed : ∀ e ∈ F, p e ∈ F
  supported : ∀ e ∈ F, ∃ v ∈ w.support, e.1 = v.val
  balance : ∀ v : X, posDegree F v.val + (if x = v then 1 else 0) +
      (if y = v then 1 else 0) = if v ∈ w.support then 2 else 0
  via : 2 ≤ w.length → ∀ e ∈ F,
    ∃ v ∈ w.support.toFinset \ {x,y}, e.1 = v.val ∨ (p e).1 = v.val
  propagate : ∀ q : Block n → Prop, (∀ e ∈ F, q e.1 ↔ q (p e).1) →
    ∀ v ∈ w.support, q v.val ↔ q x.val

private theorem long_first {w : (pieceGraph p X).Walk z y}
    (h : (pieceGraph p X).Adj x z) (path : w.IsPath)
    (long : 2 ≤ (Walk.cons h w).length) : z ≠ y := by
  rintro rfl
  have hnil := Walk.isPath_iff_nil.mp path
  cases hnil
  simp at long

private theorem private_tail {w : (pieceGraph p X).Walk z y}
    (h : (pieceGraph p X).Adj x z) (miss : x ∉ w.support)
    (f : Realized w) (flip : ∀ u, (p u).1.1 ≠ u.1.1)
    (e : Position n d) (he : e ∈ f.F) :
    ∃ v ∈ (Walk.cons h w).support.toFinset \ {x,y}, e.1 = v.val ∨ (p e).1 = v.val := by
  have mid (v : X) (hv : v ∈ w.support) (ne : v ≠ y) :
      v ∈ (Walk.cons h w).support.toFinset \ {x,y} := by
    have nx : v ≠ x := fun eq => miss (eq ▸ hv)
    simp [hv,nx,ne]
  obtain ⟨v,hv,eq⟩ := f.supported _ he
  by_cases ne : v = y
  · obtain ⟨u,hu,eq'⟩ := f.supported _ (f.closed _ he)
    have ny : u ≠ y := by
      intro same
      apply flip e
      rw [eq',same,eq,ne]
    exact ⟨u,mid _ hu ny,Or.inr eq'⟩
  · exact ⟨v,mid _ hv ne,Or.inl eq⟩

private theorem balance_prepend {w : (pieceGraph p X).Walk z y}
    (h : (pieceGraph p X).Adj x z) (miss : x ∉ w.support)
    (f : Realized w) {e : Position n d} (src : e.1 = x.val) (dst : (p e).1 = z.val)
    (fresh : e ∉ insert (p e) f.F) (fresh' : p e ∉ f.F) (v : X) :
    posDegree (insert e (insert (p e) f.F)) v.val + (if x = v then 1 else 0) +
      (if y = v then 1 else 0) = if v ∈ (Walk.cons h w).support then 2 else 0 := by
  simp only [posDegree_step _ e fresh,posDegree_step _ (p e) fresh',src,dst,
    Subtype.val_inj,Walk.support_cons,List.mem_cons]
  have c := f.balance v
  by_cases eq : x = v
  · subst v
    simp only [miss,ite_false] at c
    simp only [true_or,ite_true]
    omega
  · simp only [eq,Ne.symm eq,ite_false,false_or]
    omega

/-- Select the two ends above each consecutive pair of blocks. -/
theorem realize_path (inv : Function.Involutive p) (flip : ∀ u, (p u).1.1 ≠ u.1.1)
    (w : (pieceGraph p X).Walk x y) (path : w.IsPath) : Nonempty (Realized w) := by
  induction w with
  | nil =>
    refine ⟨⟨∅,by simp,by simp,?_,by simp,?_⟩⟩
    · intro v
      simp [posDegree,eq_comm]
      split <;> norm_num
    · intro q _ v hv
      rw [Walk.support_nil,List.mem_singleton] at hv
      exact hv ▸ Iff.rfl
  | @cons x z y h w ih =>
    obtain ⟨hp,miss⟩ := (Walk.cons_isPath_iff h w).mp path
    obtain ⟨f⟩ := ih hp
    obtain ⟨j,edge⟩ := pieceGraph_edge h
    let e : Position n d := (x.val,j)
    have src : e.1 = x.val := rfl
    have dst : (p e).1 = z.val := edge
    have out : e ∉ f.F := by
      intro he
      obtain ⟨v,hv,eq⟩ := f.supported _ he
      have ex : x = v := Subtype.ext (src.symm.trans eq)
      exact miss (ex ▸ hv)
    have out' : p e ∉ f.F := fun he => out ((inv e) ▸ f.closed _ he)
    have ne : e ≠ p e := fun eq => flip e (by rw [← eq])
    have fresh : e ∉ insert (p e) f.F := by simp [out,ne]
    refine ⟨⟨insert e (insert (p e) f.F),?_,?_,
      balance_prepend h miss f src dst fresh out',?_,?_⟩⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact mem_insert_of_mem (mem_insert_self _ _)
      rcases mem_insert.mp hu' with rfl | old
      · rw [inv e]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (f.closed _ old))
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu'
      · exact ⟨x,(Walk.cons h w).start_mem_support,src⟩
      rcases mem_insert.mp hu' with rfl | old
      · exact ⟨z,List.mem_cons.mpr (Or.inr w.start_mem_support),dst⟩
      obtain ⟨v,hv,eq⟩ := f.supported _ old
      exact ⟨v,List.mem_cons.mpr (Or.inr hv),eq⟩
    · intro long u hu
      have nz := long_first h hp long
      have mem : z ∈ (Walk.cons h w).support.toFinset \ {x,y} := by
        simp [h.ne.symm,nz,w.start_mem_support]
      rcases mem_insert.mp hu with rfl | hu'
      · exact ⟨z,mem,Or.inr dst⟩
      rcases mem_insert.mp hu' with rfl | old
      · exact ⟨z,mem,Or.inl dst⟩
      · exact private_tail h miss f flip u old
    · intro q respect v hv
      have step := respect e (mem_insert_self _ _)
      rw [src,dst] at step
      rcases List.mem_cons.mp hv with eq | mem
      · exact eq ▸ Iff.rfl
      exact (f.propagate q
        (fun _ hu => respect _ (mem_insert_of_mem (mem_insert_of_mem hu))) _ mem).trans step.symm

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Assembling all the prescribed connections in a piece

An interior vertex on one routed edge occurs on no other path. Thus the
realizations have disjoint sets of positions even though some endpoints
coincide. The terminal counts add, while a nonterminal belongs to at most
one interior.
-/

variable {n d : ℕ} {p : Position n d → Position n d} {X : Finset (Block n)}
  {S : Finset X} {x y u v : X} {w : (pieceGraph p X).Walk x y}

theorem Realized.mem_support (f : Realized w) {e : Position n d} (he : e ∈ f.F)
    {z : X} (eq : e.1 = z.val) : z ∈ w.support := by
  obtain ⟨z',hz',eq'⟩ := f.supported e he
  have same : z' = z := Subtype.ext (eq'.symm.trans eq)
  exact same ▸ hz'

theorem Realized.disjoint {w' : (pieceGraph p X).Walk u v}
    (f : Realized w) (l : 2 ≤ w.length) (g : Realized w')
    (hu : u ∈ S) (hv : v ∈ S) (clear : Disjoint (w.support.toFinset \ {x,y}) S)
    (dis : Disjoint (w.support.toFinset \ {x,y}) (w'.support.toFinset \ {u,v})) :
    Disjoint f.F g.F := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨z,hz,hit⟩ := f.via l e he
  have no := Finset.disjoint_left.mp clear hz
  have inOther : z ∈ w'.support := by
    rcases hit with a | a
    · exact g.mem_support hf a
    · exact g.mem_support (g.closed _ hf) a
  refine Finset.disjoint_left.mp dis hz
    (mem_sdiff.mpr ⟨List.mem_toFinset.mpr inOther,?_⟩)
  intro h
  rcases mem_insert.mp h with rfl | h'
  · exact no hu
  · exact no ((mem_singleton.mp h').symm ▸ hv)

theorem Realized.terminal (f : Realized w) (diff : x ≠ y)
    (clear : Disjoint (w.support.toFinset \ {x,y}) S) (hv : v ∈ S) :
    posDegree f.F v.val = (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  have c := f.balance v
  by_cases a : x = v
  · subst v
    simp [diff.symm,w.start_mem_support] at c ⊢
    omega
  by_cases b : y = v
  · subst v
    simp [diff,w.end_mem_support] at c ⊢
    omega
  have out : v ∉ w.support := by
    intro mem
    exact Finset.disjoint_left.mp clear
      (mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem,by simp [Ne.symm a,Ne.symm b]⟩) hv
  simpa [a,b,out] using c

theorem Realized.internal (f : Realized w) (hx : x ∈ S) (hy : y ∈ S) (hv : v ∉ S) :
    posDegree f.F v.val = if v ∈ w.support.toFinset \ {x,y} then 2 else 0 := by
  have vx : v ≠ x := fun eq => hv (eq ▸ hx)
  have vy : v ≠ y := fun eq => hv (eq ▸ hy)
  simpa [vx.symm,vy.symm,vx,vy] using f.balance v

variable {I : Type*} [Fintype I] {a b : I → X}
  {routes : ∀ i, (pieceGraph p X).Walk (a i) (b i)}

theorem total_degrees (f : ∀ i, Realized (routes i))
    (dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => (f i).F)) (v : X) :
    posDegree (univ.biUnion fun i => (f i).F) v.val = ∑ i, posDegree (f i).F v.val := by
  unfold posDegree
  rw [filter_biUnion]
  apply card_biUnion
  intro i hi j hj ne
  exact (dis hi hj ne).mono (filter_subset _ _) (filter_subset _ _)

theorem sum_interiors (f : ∀ i, Realized (routes i))
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (sep : ∀ i j, i ≠ j →
      Disjoint ((routes i).support.toFinset \ {a i,b i})
        ((routes j).support.toFinset \ {a j,b j})) (hv : v ∉ S) :
    (∑ i, posDegree (f i).F v.val) = 0 ∨ (∑ i, posDegree (f i).F v.val) = 2 := by
  let mid := fun i => (routes i).support.toFinset \ {a i,b i}
  have deg (i : I) : posDegree (f i).F v.val = if v ∈ mid i then 2 else 0 :=
    (f i).internal (ha i) (hb i) hv
  by_cases someInt : ∃ i, v ∈ mid i
  · obtain ⟨i,hi⟩ := someInt
    right
    rw [sum_eq_single_of_mem i (mem_univ _),deg,ite_eq_left hi]
    intro j _ ne
    rw [deg,ite_eq_right]
    exact Finset.disjoint_left.mp (sep i j ne.symm) hi
  · left
    exact sum_eq_zero (fun i _ => (deg i).trans (ite_eq_right (fun h => someInt ⟨i,h⟩)))

/-- Project a simultaneous routing to the matching positions in use.
Every prescribed step contributes one incidence at each of its two
terminals. The interiors contribute either zero or two at each block. -/
theorem projection (p : Position n d → Position n d) (p_invol : Function.Involutive p)
    (p_flip : ∀ x, (p x).1.1 ≠ x.1.1) (X : Finset (Block n)) (S : Finset X)
    {I : Type*} [Fintype I] [DecidableEq I]
    (conn : LocalLemma.Routable (pieceGraph p X) S I)
    (a b : I → X) (aS : ∀ i, a i ∈ S) (bS : ∀ i, b i ∈ S) (dist : ∀ i, a i ≠ b i)
    (mult : ∀ v, (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2) : Nonempty (Projection p X S a b) := by
  obtain ⟨routes,path,long,clear,sep⟩ := conn a b aS bS dist mult
  let f := fun i => Classical.choice (realize_path p_invol p_flip (routes i) (path i))
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => (f i).F) :=
    fun i _ j _ ne => (f i).disjoint (long i) (f j) (aS j) (bS j) (clear i) (sep i j ne)
  let F := univ.biUnion fun i => (f i).F
  have sub (i : I) : (f i).F ⊆ F := fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨z,_,eq⟩ := (f i).supported _ hi
    exact ⟨eq.symm ▸ z.2,sub i ((f i).closed _ hi)⟩
  · intro v hv
    change posDegree F v.val = _
    rw [total_degrees f dis,card_filter,card_filter,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (f i).terminal (dist i) (clear i) hv
  · intro v hv
    change posDegree F v.val = 0 ∨ posDegree F v.val = 2
    rw [total_degrees f dis]
    exact sum_interiors f aS bS sep hv
  · intro q respect
    have along (i : I) := (f i).propagate q (fun e he => respect e (sub i he))
    refine ⟨fun i => (along i _ (routes i).end_mem_support).symm,?_⟩
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    obtain ⟨z,hz,eq⟩ := (f i).supported _ hi
    exact ⟨i,eq.symm ▸ along i z hz⟩

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Spaced waypoints in a piece

Each step of the packing removes at most one centre and the vertices
reachable in one or two steps. Double counting the terminal incidences
shows that at least half the vertices are available at the start.
-/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ}

/-- Natural-valued adjacency used for the double counts. -/
def edgeWeight (x y : V) : ℕ := if G.Adj x y then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem edgeWeight_symm (x y : V) : edgeWeight G x y = edgeWeight G y x := by
  simp [edgeWeight, G.adj_comm (u := x) (v := y)]

theorem sum_edgeWeight (x : V) (S : Finset V) :
    ∑ y ∈ S, edgeWeight G x y = (G.neighborFinset x ∩ S).card := by
  unfold edgeWeight
  rw [sum_boole,Nat.cast_id]
  congr 1
  ext y
  simp [and_comm]

omit [DecidableEq V] in
theorem degree_sum_edgeWeight (x : V) :
    ∑ y, edgeWeight G x y = G.degree x := by
  classical
  simpa using sum_edgeWeight G x univ

theorem incidences (B : Finset V) :
    ∑ v, (G.neighborFinset v ∩ B).card = ∑ w ∈ B, G.degree w := by
  simp_rw [← sum_edgeWeight G,← degree_sum_edgeWeight G]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => edgeWeight_symm G y x

/-- The ball of radius two, avoiding a charge for return steps. -/
def twoBall (x : V) : Finset V :=
  insert x (G.neighborFinset x ∪
    (G.neighborFinset x).biUnion fun y => (G.neighborFinset y).erase x)

theorem twoBall_mem (x : V) : x ∈ twoBall G x := mem_insert_self _ _

theorem twoBall_adj {x y : V} (a : G.Adj x y) : y ∈ twoBall G x :=
  mem_insert_of_mem (mem_union_left _ ((G.mem_neighborFinset x y).mpr a))

theorem twoBall_shared {x y z : V} (a : G.Adj z x) (b : G.Adj z y) :
    y ∈ twoBall G x := by
  by_cases h : y = x
  · exact h ▸ twoBall_mem G y
  · apply mem_insert_of_mem
    apply mem_union_right
    exact mem_biUnion.mpr ⟨z,(G.mem_neighborFinset x z).mpr a.symm,
      mem_erase.mpr ⟨h,(G.mem_neighborFinset z y).mpr b⟩⟩

theorem twoBall_card (hmax : ∀ v, G.degree v ≤ d) (x : V) :
    (twoBall G x).card ≤ 1 + d ^ 2 := by
  have second : ((G.neighborFinset x).biUnion fun y =>
      (G.neighborFinset y).erase x).card ≤ d * (d - 1) := by
    refine card_biUnion_le.trans ?_
    have bound : ∀ y ∈ G.neighborFinset x, ((G.neighborFinset y).erase x).card ≤ d - 1 := by
      intro y hy
      have a := (G.mem_neighborFinset x y).mp hy
      rw [card_erase_of_mem ((G.mem_neighborFinset y x).mpr a.symm),card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hmax y) _
    refine (sum_le_card_nsmul _ _ _ bound).trans ?_
    rw [smul_eq_mul,card_neighborFinset_eq_degree]
    exact Nat.mul_le_mul_right _ (hmax x)
  unfold twoBall
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1 |>.trans ?_)
  rw [card_neighborFinset_eq_degree]
  have eq : d * (d - 1) = d * d - d := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have := hmax x
  have hsq : d ≤ d*d := Nat.le_mul_self d
  rw [sq]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The centres are pairwise nonadjacent and no two have a common neighbour. -/
def Separated (W : Finset V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ¬ G.Adj x y ∧ ∀ z, G.Adj z x → ¬ G.Adj z y

/-- Greedy packing within an arbitrary subset, measuring distances in the
whole graph. -/
theorem pack (hmax : ∀ v, G.degree v ≤ d) (Y : Finset V) :
    ∃ W ⊆ Y, Separated G W ∧ Y.card ≤ (1 + d ^ 2) * W.card := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp [Separated],by simp⟩
    have lt : Y \ twoBall G x ⊂ Y :=
      ⟨sdiff_subset,fun inc => (mem_sdiff.mp (inc hx)).2 (twoBall_mem G x)⟩
    obtain ⟨W,sub,sep,count⟩ := ih _ lt
    have away : ∀ y ∈ W, y ∉ twoBall G x := fun y hy => (mem_sdiff.mp (sub hy)).2
    have out : x ∉ W := fun h => away x h (twoBall_mem G x)
    refine ⟨insert x W,insert_subset hx (sub.trans sdiff_subset),?_,?_⟩
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl | huW <;> rcases mem_insert.mp hv with rfl | hvW
      · exact (ne rfl).elim
      · exact ⟨fun e => away _ hvW (twoBall_adj G e),
          fun _ e f => away _ hvW (twoBall_shared G e f)⟩
      · exact ⟨fun e => away _ huW (twoBall_adj G e.symm),
          fun _ e f => away _ huW (twoBall_shared G f e)⟩
      · exact sep _ huW _ hvW ne
    · rw [card_insert_of_notMem out,Nat.mul_succ]
      have b := (card_le_card (inter_subset_right (s₁ := Y) (s₂ := twoBall G x))).trans
        (twoBall_card G hmax x)
      have s := card_sdiff_add_card_inter Y (twoBall G x)
      omega

theorem few_neighbors {W : Finset V} (sep : Separated G W) (v : V) :
    (G.neighborFinset v ∩ W).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨h3,h4⟩ := mem_inter.mp hy
  by_contra ne
  exact (sep _ h2 _ h4 ne).2 v ((G.mem_neighborFinset _ _).mp h1)
    ((G.mem_neighborFinset _ _).mp h3)

theorem terminals_small (hd : 0 < d) (ht : 2 ≤ t) (hmin : ∀ v, d ≤ 8 * G.degree v)
    (B : Finset V) (hs : ∀ v, (G.neighborFinset v ∩ B).card ≤ d / t ^ 4) :
    2 * B.card ≤ Fintype.card V := by
  have basic : 16 * (d / t ^ 4) ≤ d := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 16 ≤ t ^ 4 from Nat.pow_le_pow_left ht 4)).trans
      (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    2 * B.card * d = 2 * ∑ _ ∈ B, d := by simp [mul_assoc]
    _ ≤ 2 * ∑ v ∈ B, 8 * G.degree v := by
      exact Nat.mul_le_mul_left _ (sum_le_sum fun v _ => hmin v)
    _ = 16 * ∑ v, (G.neighborFinset v ∩ B).card := by
      rw [← mul_sum, ← incidences,← mul_assoc]
      norm_num
    _ ≤ 16 * ∑ _ : V, d / t ^ 4 :=
      Nat.mul_le_mul_left _ (sum_le_sum fun v _ => hs v)
    _ = Fintype.card V * (16 * (d / t ^ 4)) := by
      simp only [sum_const,card_univ,smul_eq_mul]
      ring
    _ ≤ Fintype.card V * d := Nat.mul_le_mul_left _ basic

theorem waypoints (hd : 0 < d) (ht : 2 ≤ t) (hn : Nonempty V)
    (hmin : ∀ v, d ≤ 8 * G.degree v) (hmax : ∀ v, G.degree v ≤ d)
    (B : Finset V) (hs : ∀ v, (G.neighborFinset v ∩ B).card ≤ d / t ^ 4) :
    ∃ W : Finset V, W.Nonempty ∧ Disjoint W B ∧
      (∀ v, (G.neighborFinset v ∩ W).card ≤ 1) ∧
      Fintype.card V ≤ 4 * d ^ 2 * W.card ∧
      (∀ v, (G.neighborFinset v ∩ (B ∪ W)).card ≤ d / t ^ 4 + 1) := by
  have small := terminals_small G hd ht hmin B hs
  obtain ⟨W,sub,sep,count⟩ := pack G hmax (univ \ B)
  have total := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at total
  have size : Fintype.card V ≤ 4 * d ^ 2 * W.card := by
    have hp : 0 < d ^ 2 := by positivity
    calc
      Fintype.card V ≤ 2 * ((1 + d ^ 2) * W.card) := by omega
      _ ≤ 2 * ((2 * d ^ 2) * W.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 4 * d ^ 2 * W.card := by ring
  refine ⟨W,?_,disjoint_left.mpr (fun _ h => (mem_sdiff.mp (sub h)).2),
    few_neighbors G sep,size,?_⟩
  · by_contra h
    have hz := not_nonempty_iff_eq_empty.mp h
    rw [hz,card_empty,mul_zero] at size
    exact (Fintype.card_pos_iff.mpr hn).not_ge size
  · intro v
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (hs v) (few_neighbors G sep v))

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Recursive decomposition with reference volumes

The two applications need different notions of volume. In the block graph
we charge each vertex equally. In a multigraph a reference weight can
instead be an upper bound on a vertex degree. The same proof covers both.
All cut and degree thresholds below have a common denominator `R`.
-/

namespace Weight

variable {V : Type*}
variable (m : V → V → ℕ) (q : V → ℕ)

/-- Weight across a rectangle. Thus `mass m Y Y` is a sum of degrees. -/
def mass (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ y ∈ B, m x y

/-- A retained part has minimum degree at least `D/R` times the
reference weight. Every cut has weight at least `C/R` times the
smaller reference volume. -/
structure Good [DecidableEq V] (D C R : ℕ) (Y : Finset V) : Prop where
  nonempty : Y.Nonempty
  degree : ∀ x ∈ Y, D * q x ≤ R * ∑ y ∈ Y, m x y
  cuts : ∀ A B : Finset V, Disjoint A B → A ∪ B = Y →
    C * min (A.sum q) (B.sum q) ≤ R * mass m A B

/-- A collection of pairwise disjoint retained parts of `Y`. -/
structure Family [DecidableEq V] (D C R : ℕ) (Y : Finset V) (P : Finset (Finset V)) : Prop where
  sub : ∀ X ∈ P, X ⊆ Y
  disj : (P : Set (Finset V)).PairwiseDisjoint id
  good : ∀ X ∈ P, Good m q D C R X

variable {m q} {D C R : ℕ} {Y A B : Finset V} {P U : Finset (Finset V)}

theorem mass_symm (symm : ∀ x y, m x y = m y x) (A B : Finset V) :
    mass m A B = mass m B A := by
  unfold mass
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => symm y x

variable [DecidableEq V]

theorem mass_partition (symm : ∀ x y, m x y = m y x)
    (dis : Disjoint A B) (u : A ∪ B = Y) :
    mass m Y Y = mass m A A + mass m B B + 2 * mass m A B := by
  subst Y
  have ba := mass_symm symm B A
  unfold mass at ba ⊢
  simp_rw [sum_union dis,sum_add_distrib]
  omega

theorem mass_remove (symm : ∀ x y, m x y = m y x) {x : V} (hx : x ∈ Y) :
    mass m Y Y ≤ mass m (Y.erase x) (Y.erase x) + 2 * ∑ y ∈ Y, m x y := by
  have dis : Disjoint ({x} : Finset V) (Y.erase x) := by simp
  have part := mass_partition symm dis (show {x} ∪ Y.erase x = Y by simp [hx])
  rw [part,← add_sum_erase Y (m x) hx]
  simp only [mass,sum_singleton]
  omega

theorem Family.mono (a : Family m q D C R A P) (sub : A ⊆ Y) :
    Family m q D C R Y P :=
  ⟨fun X hx => (a.sub X hx).trans sub,a.disj,a.good⟩

theorem Family.disjoint (a : Family m q D C R A P) (b : Family m q D C R B U)
    (h : Disjoint A B) : Disjoint P U := by
  refine disjoint_left.mpr fun X ha hb => ?_
  obtain ⟨x,hx⟩ := (a.good X ha).nonempty
  exact disjoint_left.mp h (a.sub X ha hx) (b.sub X hb hx)

theorem Family.union (a : Family m q D C R A P) (b : Family m q D C R B U)
    (h : Disjoint A B) (u : A ∪ B = Y) : Family m q D C R Y (P ∪ U) := by
  subst Y
  refine ⟨?_,?_,?_⟩
  · intro X hx
    exact (mem_union.mp hx).elim
      (fun hX => (a.sub _ hX).trans subset_union_left)
      (fun hX => (b.sub _ hX).trans subset_union_right)
  · intro X hx Z hz ne
    rcases mem_union.mp hx with x | x <;> rcases mem_union.mp hz with z | z
    · exact a.disj x z ne
    · exact h.mono (a.sub X x) (b.sub Z z)
    · exact h.symm.mono (b.sub X x) (a.sub Z z)
    · exact b.disj x z ne
  · intro X hx
    exact (mem_union.mp hx).elim (a.good X) (b.good X)

private theorem split_case (symm : ∀ x y, m x y = m y x)
    (pos : Y.Nonempty) (mindeg : ∀ x ∈ Y, D * q x ≤ R * ∑ y ∈ Y, m x y)
    (fail : ¬ Good m q D C R Y) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Y ∧ A.sum q ≤ B.sum q ∧
      R * mass m A B < C * A.sum q := by
  by_contra! no
  apply fail
  refine ⟨pos,mindeg,?_⟩
  intro A B dis u
  rcases le_total (A.sum q) (B.sum q) with ab | ba
  · rw [min_eq_left ab]
    exact no A B dis u ab
  · rw [min_eq_right ba,mass_symm symm A B]
    exact no B A dis.symm ((union_comm _ _).trans u) ba

private theorem erase_budget {x : V} {L : ℕ} (symm : ∀ x y, m x y = m y x)
    (hx : x ∈ Y) (cheap : R * ∑ y ∈ Y, m x y < D * q x)
    (h : R * mass m (Y.erase x) (Y.erase x) ≤
        R * ∑ X ∈ P, mass m X X + 2 * (D + C * L) * (Y.erase x).sum q) :
    R * mass m Y Y ≤ R * ∑ X ∈ P, mass m X X + 2 * (D + C * L) * Y.sum q := by
  have charge := cheap.le.trans (Nat.mul_le_mul_right (q x) (Nat.le_add_right D (C*L)))
  calc
    _ ≤ R * (mass m (Y.erase x) (Y.erase x) + 2 * ∑ y ∈ Y, m x y) :=
      Nat.mul_le_mul_left _ (mass_remove symm hx)
    _ = R * mass m (Y.erase x) (Y.erase x) + 2 * (R * ∑ y ∈ Y, m x y) := by ring
    _ ≤ _ := by
      rw [← add_sum_erase Y q hx, Nat.mul_add, ← Nat.mul_assoc]
      linarith

private theorem split_budget {L : ℕ} (symm : ∀ x y, m x y = m y x)
    (dis : Disjoint A B) (u : A ∪ B = Y) (parts : Disjoint P U)
    (cheap : R * mass m A B < C * A.sum q)
    (a : R * mass m A A ≤ R * ∑ X ∈ P, mass m X X + 2 * (D + C * L) * A.sum q)
    (b : R * mass m B B ≤
      R * ∑ X ∈ U, mass m X X + 2 * (D + C * (L+1)) * B.sum q) :
    R * mass m Y Y ≤
      R * ∑ X ∈ P ∪ U, mass m X X + 2 * (D + C * (L+1)) * Y.sum q := by
  have eq : Y.sum q = A.sum q + B.sum q := by rw [← u,sum_union dis]
  rw [mass_partition symm dis u,eq,sum_union parts]
  linarith

/-- A weighted decomposition for any integral thresholds.

There are two loss terms, each counting both ends of the erased edges.
The first pays for deleting low-degree vertices. The second pays for
cuts, and each time a vertex pays it moves into a set of at most half
the previous volume. This is encoded by decreasing `L` in one branch. -/
theorem decompose (m : V → V → ℕ) (q : V → ℕ) (D C R : ℕ)
    (symm : ∀ x y, m x y = m y x) (Y : Finset V) {L : ℕ} (cap : Y.sum q ≤ 2 ^ L) :
    ∃ P : Finset (Finset V), Family m q D C R Y P ∧
      R * mass m Y Y ≤ R * ∑ X ∈ P, mass m X X + 2 * (D + C * L) * Y.sum q := by
  induction Y using Finset.strongInductionOn generalizing L with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with rfl | pos
    · refine ⟨∅,⟨?_,?_,?_⟩,?_⟩ <;> simp [mass]
    by_cases mindeg : ∀ x ∈ Y, D * q x ≤ R * ∑ y ∈ Y, m x y
    · by_cases g : Good m q D C R Y
      · refine ⟨{Y},⟨?_,?_,?_⟩,?_⟩ <;> simp [g]
      obtain ⟨A,B,dis,u,small,cheap⟩ := split_case symm pos mindeg g
      have total : A.sum q + B.sum q = Y.sum q := by rw [← sum_union dis,u]
      have ap : 0 < A.sum q := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt cheap)
      have bp := ap.trans_le small
      have na : A.Nonempty := nonempty_iff_ne_empty.mpr (by
        rintro rfl
        simp at ap)
      have nb : B.Nonempty := nonempty_iff_ne_empty.mpr (by
        rintro rfl
        simp at bp)
      have sa : A ⊂ Y := by
        rw [← u]
        obtain ⟨x,hx⟩ := nb
        exact ⟨subset_union_left,fun sub =>
          disjoint_left.mp dis (sub (mem_union_right _ hx)) hx⟩
      have sb : B ⊂ Y := by
        rw [← u]
        obtain ⟨x,hx⟩ := na
        exact ⟨subset_union_right,fun sub =>
          disjoint_left.mp dis hx (sub (mem_union_left _ hx))⟩
      cases L with
      | zero => rw [pow_zero] at cap; omega
      | succ L =>
        have smallcap : A.sum q ≤ 2 ^ L := by rw [pow_succ] at cap; omega
        obtain ⟨P,a,ha⟩ := ih A sa smallcap
        obtain ⟨U,b,hb⟩ := ih B sb (show B.sum q ≤ 2 ^ (L+1) by omega)
        exact ⟨P ∪ U,a.union b dis u,split_budget symm dis u (a.disjoint b dis) cheap ha hb⟩
    · push Not at mindeg
      obtain ⟨x,hx,cheap⟩ := mindeg
      have cap' : (Y.erase x).sum q ≤ 2 ^ L := by
        rw [← add_sum_erase Y q hx] at cap
        exact (Nat.le_add_left _ _).trans cap
      obtain ⟨P,a,h⟩ := ih _ (erase_ssubset hx) cap'
      exact ⟨P,a.mono (erase_subset _ _),erase_budget symm hx cheap h⟩

end Weight

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Sparse cuts in a simple graph

Each vertex has reference weight one. Taking the degree and cut prices to
be `2Ld` and `d`, respectively, over the common denominator `16L` loses at
most three eighths of the degree budget. The concluding vertex count is
obtained by summing the upper degree bound over the surviving parts.
-/

variable {V : Type*} [DecidableEq V] {d n L : ℕ}

/-- Forget the subtype of a set of vertices. -/
def ambient {X : Finset V} (S : Finset X) : Finset V := S.image Subtype.val

theorem ambient_card {X : Finset V} (S : Finset X) : (ambient S).card = S.card :=
  card_image_of_injective _ Subtype.val_injective

theorem ambient_full (X : Finset V) : ambient (univ : Finset X) = X := by
  ext y
  simp [ambient]

theorem ambient_disjoint {X : Finset V} (S : Finset X) :
    Disjoint (ambient S) (ambient Sᶜ) := by
  apply Finset.disjoint_left.mpr
  intro v hv hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,eq⟩ := mem_image.mp hu
  exact mem_compl.mp hy (Subtype.val_injective eq ▸ hx)

theorem ambient_union {X : Finset V} (S : Finset X) :
    ambient S ∪ ambient Sᶜ = X := by
  unfold ambient
  rw [← image_union,union_compl]
  exact ambient_full X

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_induced (X : Finset V) (x : X) (S : Finset X) :
    ∑ y ∈ ambient S, edgeWeight G x.1 y =
      ((G.induce (X : Set V)).neighborFinset x ∩ S).card := by
  unfold ambient
  rw [sum_image Subtype.val_injective.injOn,← sum_edgeWeight]
  apply sum_congr rfl
  intro y _
  simp [edgeWeight]

theorem degree_piece (X : Finset V) (x : X) :
    ∑ y ∈ X, edgeWeight G x.1 y = (G.induce (X : Set V)).degree x := by
  simpa only [ambient_full,inter_univ,card_neighborFinset_eq_degree] using
    degree_induced G X x univ

theorem cut_induced (X : Finset V) (S : Finset X) :
    Weight.mass (edgeWeight G) (ambient S) (ambient Sᶜ) =
      ∑ v ∈ S, ((G.induce (X : Set V)).neighborFinset v ∩ Sᶜ).card := by
  unfold Weight.mass
  rw [show ambient S = S.image Subtype.val from rfl,sum_image Subtype.val_injective.injOn]
  exact sum_congr rfl fun x _ => degree_induced G X x Sᶜ

theorem piece_minimum (hL : 1 ≤ L) {X : Finset V}
    (good : Weight.Good (edgeWeight G) (fun _ => 1) (2 * L * d) d (16 * L) X)
    (x : X) : d ≤ 8 * (G.induce (X : Set V)).degree x := by
  have h := good.degree x.1 x.2
  rw [mul_one,degree_piece G X x] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * L by omega)
  exact h.trans_eq (by ring)

theorem piece_expansion {X : Finset V}
    (good : Weight.Good (edgeWeight G) (fun _ => 1) (2 * L * d) d (16 * L) X)
    (A : Finset X) :
    d * min A.card Aᶜ.card ≤ 16 * L *
      ∑ v ∈ A, ((G.induce (X : Set V)).neighborFinset v ∩ Aᶜ).card := by
  have c := good.cuts _ _ (ambient_disjoint A) (ambient_union A)
  simpa only [cut_induced,sum_const,smul_eq_mul,mul_one,ambient_card] using c

variable [Fintype V]

omit [DecidableEq V] in
theorem sum_degree_bound (maxdeg : ∀ x, G.degree x ≤ d)
    (X : Finset V) (x : V) : ∑ y ∈ X, edgeWeight G x y ≤ d := by
  refine (sum_le_sum_of_subset (subset_univ X)).trans ?_
  exact (degree_sum_edgeWeight G x).le.trans (maxdeg x)

theorem piece_maximum (maxdeg : ∀ x, G.degree x ≤ d) {X : Finset V} (x : X) :
    (G.induce (X : Set V)).degree x ≤ d := by
  rw [← degree_piece]
  exact sum_degree_bound G maxdeg X _

omit [DecidableEq V] in
theorem mass_bound (maxdeg : ∀ x, G.degree x ≤ d) (P : Finset (Finset V)) :
    ∑ X ∈ P, Weight.mass (edgeWeight G) X X ≤ (∑ X ∈ P, X.card) * d := by
  rw [sum_mul]
  apply sum_le_sum
  intro X _
  simpa only [Weight.mass,smul_eq_mul] using
    sum_le_card_nsmul X (fun x => ∑ y ∈ X, edgeWeight G x y) d
      (fun x _ => sum_degree_bound G maxdeg X x)

/-- The numerical form used on the two rails, with `2n` original blocks. -/
theorem graph_decomposition (hd : 0 < d) (hL : 1 ≤ L) (size : Fintype.card V = 2 * n)
    (hn : 2 * n ≤ 2 ^ L) (maxdeg : ∀ x, G.degree x ≤ d)
    (many : 7 * n * d ≤ 4 * Weight.mass (edgeWeight G) univ univ) :
    ∃ P : Finset (Finset V),
       Weight.Family (edgeWeight G) (fun _ => 1) (2 * L * d) d (16 * L) univ P ∧
       n ≤ ∑ X ∈ P, X.card := by
  have eq : (∑ _ : V, (1 : ℕ)) = 2 * n := by simp [size]
  obtain ⟨P,pieces,budget⟩ := Weight.decompose (edgeWeight G) (fun _ => 1)
    (2 * L * d) d (16 * L) (edgeWeight_symm G) univ (eq.le.trans hn)
  refine ⟨P,pieces,?_⟩
  rw [eq] at budget
  have initial := Nat.mul_le_mul_left (4*L) many
  have final := Nat.mul_le_mul_left (16*L) (mass_bound G maxdeg P)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 * L * d by positivity)
  linarith

end LargeTransversals.Upper.Sparse

end

section

namespace LargeTransversals.Upper.Sparse

open Finset SimpleGraph

/-!
## Repeated pairs of blocks

Call a block of the first rail defective if its matching edges have a
repeated target block. Rather than count all repeated pairs, we select a
single witness for each defective block. Each target can occur at most
`d` times. If too few defective blocks exist, every remaining block of
the first rail has degree exactly `d` in the underlying simple graph.
-/

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Keep one preimage in `Y` of every represented value. -/
theorem representatives (f : A → B) (Y : Finset A) :
    ∃ F ⊆ Y, Set.InjOn f (F : Set A) ∧ F.card = (Y.image f).card := by
  let Z := Y.image f
  have exists_rep (y : Z) : ∃ x ∈ Y, f x = y.1 := mem_image.mp y.2
  let r := fun y : Z => (exists_rep y).choose
  have hit (y : Z) : f (r y) = y.1 := (exists_rep y).choose_spec.2
  have ri : Function.Injective r := by
    intro y z eq
    exact Subtype.ext ((hit y).symm.trans ((congrArg f eq).trans (hit z)))
  refine ⟨Z.attach.image r,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (exists_rep y).choose_spec.1
  · intro x hx x' hx' eq
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y',_,rfl⟩ := mem_image.mp hx'
    rw [hit,hit] at eq
    exact congrArg r (Subtype.ext eq)
  · rw [card_image_of_injective _ ri,card_attach]

variable {n d L : ℕ} (p : Position n d → Position n d)

theorem max_degree (x : Block n) : (graph p).degree x ≤ d := by
  let f := fun j => (p (x,j)).1
  have s : (graph p).neighborFinset x ⊆ univ.image f := by
    intro y hy
    obtain ⟨j,hj⟩ := (((graph p).mem_neighborFinset x y).mp hy).2.1
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  exact (card_le_card s).trans (card_image_le.trans (by simp))

theorem slot_adj (inv : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (x : Block n) (j : Fin d) : (graph p).Adj x (p (x,j)).1 :=
  ⟨fun h => flip (x,j) (congrArg Prod.fst h.symm),⟨j,rfl⟩,
   ⟨(p (x,j)).2,congrArg Prod.fst (inv (x,j))⟩⟩

/-- Bound the number of first-rail blocks that can use a fixed target.
The actual matching position at the target supplies the extra coordinate. -/
theorem target_bound (inv : Function.Involutive p) (Y : Finset (Block n))
    (j : Block n → Fin d) :
    Y.card ≤ (Y.image (fun x => (p (x,j x)).1)).card * d := by
  let Z := Y.image (fun x => (p (x,j x)).1)
  have s : Y.card ≤ (Z ×ˢ (univ : Finset (Fin d))).card := by
    refine card_le_card_of_injOn (fun x => p (x,j x)) ?_ ?_
    · intro x hx
      exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    · intro x _ y _ eq
      exact congrArg Prod.fst (inv.injective eq)
  simpa only [card_product,card_univ,Fintype.card_fin,Z] using s

private def leftBlocks (n : ℕ) : Finset (Block n) := {false} ×ˢ univ

private theorem left_mem {x : Block n} : x ∈ leftBlocks n ↔ x.1 = false := by
  rw [leftBlocks,mem_product,mem_singleton,and_iff_left (mem_univ _)]

private theorem left_card : (leftBlocks n).card = n := by simp [leftBlocks]

private theorem right_mem {x : Block n} : x ∈ (leftBlocks n)ᶜ ↔ x.1 ≠ false := by
  rw [mem_compl,left_mem]

private theorem many_defective (inv : Function.Involutive p) (hd : 0 < d)
    (Y : Finset (Block n)) (left : Y ⊆ leftBlocks n)
    (rep : ∀ x ∈ Y, ¬ Function.Injective (fun j => (p (x,j)).1))
    (many : n ≤ 2 * d * Y.card) : Nonempty (Repeated p) := by
  have witness (x : Block n) :
      ∃ s : Fin d × Fin d, x ∈ Y → s.1 ≠ s.2 ∧ (p (x,s.1)).1 = (p (x,s.2)).1 := by
    by_cases hx : x ∈ Y
    · have no := rep x hx
      unfold Function.Injective at no
      push Not at no
      obtain ⟨j,k,h,ne⟩ := no
      exact ⟨(j,k),fun _ => ⟨ne,h⟩⟩
    · exact ⟨(⟨0,hd⟩,⟨0,hd⟩),fun h => (hx h).elim⟩
  let te := fun x => (witness x).choose
  let f := fun x => (p (x,(te x).1)).1
  obtain ⟨F,sub,inj,size⟩ := representatives f Y
  refine ⟨⟨F,te,fun _ hx => left_mem.mp (left (sub hx)),
    fun x hx => ((witness x).choose_spec (sub hx)).1,
    fun x hx => ((witness x).choose_spec (sub hx)).2,inj,?_⟩⟩
  have count : Y.card ≤ F.card * d := by
    rw [size]
    exact target_bound p inv Y (fun x => (te x).1)
  calc
    n * d ≤ 2 * d * Y.card * d := Nat.mul_le_mul_right _ many
    _ ≤ 2 * d * (F.card * d) * d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ count)
    _ = 2 * d ^ 3 * F.card := by ring

private theorem full_cross (inv : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (x : Block n) (left : x ∈ leftBlocks n)
    (inj : Function.Injective (fun j => (p (x,j)).1)) :
    d ≤ ∑ y ∈ (leftBlocks n)ᶜ, edgeWeight (graph p) x y := by
  rw [sum_edgeWeight]
  let f := fun j => (p (x,j)).1
  have sub : univ.image f ⊆ (graph p).neighborFinset x ∩ (leftBlocks n)ᶜ := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_inter.mpr ⟨((graph p).mem_neighborFinset _ _).mpr (slot_adj p inv flip x j),?_⟩
    exact right_mem.mpr (fun h => flip (x,j) (h.trans (left_mem.mp left).symm))
  simpa only [f,card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub

private theorem few_defective (inv : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (hd : 8 ≤ d) (Y : Finset (Block n)) (left : Y ⊆ leftBlocks n)
    (no : ∀ x ∈ leftBlocks n \ Y, Function.Injective (fun j => (p (x,j)).1))
    (few : 2 * d * Y.card < n) :
    7 * n * d ≤ 4 * Weight.mass (edgeWeight (graph p)) univ univ := by
  let X := leftBlocks n \ Y
  have lb : X.card * d ≤
      Weight.mass (edgeWeight (graph p)) (leftBlocks n) (leftBlocks n)ᶜ := by
    calc
      X.card * d = ∑ _ ∈ X, d := by simp
      _ ≤ ∑ x ∈ X, ∑ y ∈ (leftBlocks n)ᶜ, edgeWeight (graph p) x y :=
        sum_le_sum fun x hx => full_cross p inv flip x (mem_sdiff.mp hx).1 (no x hx)
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have size : X.card + Y.card = n := (card_sdiff_add_card_eq_card left).trans left_card
  have part := Weight.mass_partition (edgeWeight_symm (graph p))
    (disjoint_compl_right (a := leftBlocks n)) (union_compl (leftBlocks n))
  have big := Nat.mul_le_mul_right n hd
  have card := congrArg (· * d) size
  linarith

theorem repeated_or_dense (inv : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (hd : 8 ≤ d) :
    Nonempty (Repeated p) ∨ 7 * n * d ≤ 4 * Weight.mass (edgeWeight (graph p)) univ univ := by
  classical
  let Y := (leftBlocks n).filter fun x => ¬ Function.Injective (fun j => (p (x,j)).1)
  have sub : Y ⊆ leftBlocks n := filter_subset _ _
  rcases le_or_gt n (2 * d * Y.card) with many | few
  · exact Or.inl (many_defective p inv (by omega) Y sub
      (fun _ hx => (mem_filter.mp hx).2) many)
  · refine Or.inr (few_defective p inv flip hd Y sub ?_ few)
    intro x hx
    exact not_not.mp (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))

/-- Either many disjoint repeated pairs are available immediately, or the
matching gives disjoint expanding pieces on at least half the blocks. -/
theorem split (p_invol : Function.Involutive p) (p_flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (hd : 8 ≤ d) (hL : 1 ≤ L) (hn : 2 * n ≤ 2 ^ L) :
    Nonempty (Repeated p) ∨ Nonempty (Pieces p L) := by
  rcases repeated_or_dense p p_invol p_flip hd with reps | many
  · exact Or.inl reps
  have size : Fintype.card (Block n) = 2 * n := by simp [Block]
  obtain ⟨P,parts,large⟩ := graph_decomposition (graph p) (by omega : 0 < d) hL
    size hn (max_degree p) many
  exact Or.inr ⟨⟨P,parts.disj,fun X hx => (parts.good X hx).nonempty,large,
    fun X hx => piece_minimum _ hL (parts.good X hx),
    fun _ _ => piece_maximum _ (max_degree p),
    fun X hx => piece_expansion _ (parts.good X hx)⟩⟩

end LargeTransversals.Upper.Sparse

end
