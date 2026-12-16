module

public import LPTLCT.Upper.Basic

@[expose] public section

section

/-!
# Rooted binary trees inside a graph

An embedded tree is tracked by its root, its full support and its fork vertices.
We count all the terminals in its support, including internal terminals.
Consequently a path ending at a terminal is already an admissible rooted tree.
The forest consists of disjoint trees, each containing at least three terminals.
-/

namespace LargeTransversals.Upper.TreeCut

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- A rooted binary tree in the ambient graph. Only the leaves are required
to be terminals. In a fork the child trees occupy disjoint vertex sets. -/
inductive Tree (G : SimpleGraph V) (E : Finset V) : V → Finset V → Finset V → Prop
  | leaf {x} (hx : x ∈ E) : Tree G E x {x} ∅
  | line {x y A B} (e : G.Adj x y) (fresh : x ∉ A) (T : Tree G E y A B) :
      Tree G E x (insert x A) B
  | fork {x y z A B C D} (e : G.Adj x y) (f : G.Adj x z) (fresh : x ∉ A ∪ C)
      (sep : Disjoint A C) (T : Tree G E y A B) (U : Tree G E z C D) :
      Tree G E x (insert x (A ∪ C)) (insert x (B ∪ D))

/-- Disjoint trees having at least three terminals apiece. -/
inductive Forest (G : SimpleGraph V) (E : Finset V) : Finset V → Finset V → Prop
  | empty : Forest G E ∅ ∅
  | add {x A B C D} (T : Tree G E x A B) (large : 3 ≤ (A ∩ E).card)
      (F : Forest G E C D) (sep : Disjoint A C) : Forest G E (A ∪ C) (B ∪ D)

variable {G : SimpleGraph V} {E A B C D H K : Finset V} {x y z v w : V}

theorem terminals_union (E : Finset V) (sep : Disjoint A C) :
    ((A ∪ C) ∩ E).card = (A ∩ E).card + (C ∩ E).card := by
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact Disjoint.mono inter_subset_left inter_subset_left sep

theorem Tree.of_path {p : G.Walk x y} (hp : p.IsPath) (hy : y ∈ E) :
    Tree G E x p.support.toFinset ∅ := by
  induction p with
  | nil => simpa using (Tree.leaf (G := G) hy)
  | @cons x y z e p ih =>
    rw [Walk.support_cons, List.toFinset_cons]
    exact .line e (fun hx => (Walk.cons_isPath_iff e p |>.mp hp).2 (List.mem_toFinset.mp hx))
      (ih hp.of_cons hy)

theorem Tree.root (T : Tree G E x A B) : x ∈ A := by
  cases T <;> simp

/-- The number of forks is strictly smaller than the number of terminals. -/
theorem Tree.forks (T : Tree G E x A B) : B ⊆ A ∧ B.card + 1 ≤ (A ∩ E).card := by
  induction T with
  | leaf hx => simp [hx]
  | @line x y A B e fresh T ih =>
    exact ⟨ih.1.trans (subset_insert _ _),
      ih.2.trans (card_le_card (inter_subset_inter_right (subset_insert _ _)))⟩
  | @fork x y z A B C D e f fresh sep T U ih jh =>
    refine ⟨insert_subset_insert x (union_subset_union ih.1 jh.1), ?_⟩
    apply le_trans _ (card_le_card (inter_subset_inter_right (subset_insert x (A ∪ C))))
    rw [terminals_union E sep]
    have i := ih.2
    have j := jh.2
    have k := card_insert_le x (B ∪ D)
    have l := card_union_le B D
    omega

theorem Forest.forks (F : Forest G E A B) : B ⊆ A ∧ B.card ≤ (A ∩ E).card := by
  induction F with
  | empty => simp
  | @add x A B C D T large F sep ih =>
    refine ⟨union_subset_union T.forks.1 ih.1, ?_⟩
    rw [terminals_union E sep]
    exact (card_union_le _ _).trans (Nat.add_le_add (Nat.le_of_succ_le T.forks.2) ih.2)

/-- Any vertex other than an existing fork accepts a new child. -/
theorem Tree.graft (T : Tree G E x A B) (hv : v ∈ A) (free : v ∉ B)
    (U : Tree G E w H K) (sep : Disjoint A H) (edge : G.Adj v w) :
    ∃ B', Tree G E x (A ∪ H) B' := by
  induction T with
  | @leaf x hx =>
    have eq := mem_singleton.mp hv
    subst v
    rw [singleton_union]
    exact ⟨_, .line edge (disjoint_singleton_left.mp sep) U⟩
  | @line x y A B e fresh T ih =>
    rw [insert_union]
    obtain ⟨xh,ah⟩ := disjoint_insert_left.mp sep
    rcases mem_insert.mp hv with h | h
    · subst v
      exact ⟨_, .fork e edge (fun hx => (mem_union.mp hx).elim fresh xh) ah T U⟩
    · obtain ⟨B',T'⟩ := ih h free ah
      exact ⟨_, .line e (fun hx => (mem_union.mp hx).elim fresh xh) T'⟩
  | @fork x y z A B C D e f fresh dis T W ih jh =>
    rw [insert_union]
    obtain ⟨xh,ac⟩ := disjoint_insert_left.mp sep
    obtain ⟨ah,ch⟩ := disjoint_union_left.mp ac
    have xv : v ≠ x := fun eq => free (mem_insert.mpr (Or.inl eq))
    have nf : v ∉ B ∪ D := fun h => free (mem_insert_of_mem h)
    have xm : x ∉ (A ∪ C) ∪ H := fun h => (mem_union.mp h).elim fresh xh
    rcases mem_union.mp ((mem_insert.mp hv).resolve_left xv) with h | h
    · obtain ⟨B',T'⟩ := ih h (fun hb => nf (mem_union_left _ hb)) ah
      rw [union_right_comm A C H] at xm ⊢
      exact ⟨_, .fork e f xm (disjoint_union_left.mpr ⟨dis,ch.symm⟩) T' W⟩
    · obtain ⟨D',W'⟩ := jh h (fun hd => nf (mem_union_right _ hd)) ch
      rw [union_assoc A C H] at xm ⊢
      exact ⟨_, .fork e f xm (disjoint_union_right.mpr ⟨dis,ah⟩) T W'⟩

theorem Forest.graft (F : Forest G E A B) (hv : v ∈ A) (free : v ∉ B)
    (U : Tree G E w H K) (sep : Disjoint A H) (edge : G.Adj v w) :
    ∃ B', Forest G E (A ∪ H) B' := by
  induction F with
  | empty => simp at hv
  | @add x A B C D T large F dis ih =>
    obtain ⟨ah,ch⟩ := disjoint_union_left.mp sep
    rcases mem_union.mp hv with h | h
    · obtain ⟨B',T'⟩ := T.graft h (fun hb => free (mem_union_left _ hb)) U ah edge
      rw [union_right_comm A C H]
      exact ⟨_, .add T' (large.trans (card_le_card (inter_subset_inter_right subset_union_left)))
        F (disjoint_union_left.mpr ⟨dis,ch.symm⟩)⟩
    · obtain ⟨D',F'⟩ := ih h (fun hd => free (mem_union_right _ hd)) ch
      rw [union_assoc A C H]
      exact ⟨_, .add T large F' (disjoint_union_right.mpr ⟨dis,ah⟩)⟩

end LargeTransversals.Upper.TreeCut

end

section

/-!
# Enlarging a terminal forest

Use a forest with maximum support. A connected set avoiding its forks and
used terminals cannot run into the forest if it contains a terminal. If the
set contains three terminals, it instead gives a new disjoint tree.
-/

namespace LargeTransversals.Upper.TreeCut

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B C E Z : Finset V} {x : V}

/-- The part of a path strictly after its last visit to A, as a tree.
This also records the vertex of A where one can graft the tree. -/
theorem sprout (conn : ConnectedOn G C) (hit : ¬ Disjoint A C)
    (hx : x ∈ C) (he : x ∈ E) (fresh : x ∉ A) :
    ∃ v ∈ A ∩ C, ∃ w H, G.Adj v w ∧ Tree G E w H ∅ ∧ x ∈ H ∧ H ⊆ C ∧ Disjoint A H := by
  obtain ⟨r,ra,rc⟩ := not_disjoint_iff.mp hit
  obtain ⟨p,pc⟩ := conn r rc x hx
  obtain ⟨⟨v,y,va,hy,q,hq,first,_⟩,qc⟩ := inner_link ra (mem_singleton_self x) p pc
  change q.support.toFinset ⊆ C at qc
  have yx := mem_singleton.mp hy
  subst y
  cases q with
  | nil => exact (fresh va).elim
  | @cons v w x e q =>
    rw [Walk.support_cons, List.toFinset_cons] at qc
    obtain ⟨vc,sub⟩ := insert_subset_iff.mp qc
    obtain ⟨path,nv⟩ := (Walk.cons_isPath_iff e q).mp hq
    refine ⟨v,mem_inter.mpr ⟨va,vc⟩,w,_,e,Tree.of_path path he,
      List.mem_toFinset.mpr q.end_mem_support,sub,disjoint_left.mpr ?_⟩
    intro z za zq
    have mem := List.mem_toFinset.mp zq
    have eq := first z za (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ mem)
    exact nv (eq ▸ mem)

/-- Three terminals in a connected set always span a binary tree in that set.
Start with a path between the first two, and graft the third if it lies off the path. -/
theorem three_tree (conn : ConnectedOn G C) (many : 3 ≤ (C ∩ E).card) :
    ∃ x A B, A ⊆ C ∧ Tree G E x A B ∧ 3 ≤ (A ∩ E).card := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  obtain ⟨aC,aE⟩ := mem_inter.mp ha
  obtain ⟨bC,bE⟩ := mem_inter.mp hb
  obtain ⟨cC,cE⟩ := mem_inter.mp hc
  obtain ⟨p,hp,pc⟩ := conn.path aC bC
  have ap := List.mem_toFinset.mpr p.start_mem_support
  have bp := List.mem_toFinset.mpr p.end_mem_support
  have T := Tree.of_path hp bE
  by_cases cp : c ∈ p.support.toFinset
  · exact ⟨_,_,_,pc,T,two_lt_card_iff.mpr ⟨a,b,c,mem_inter.mpr ⟨ap,aE⟩,
      mem_inter.mpr ⟨bp,bE⟩,mem_inter.mpr ⟨cp,cE⟩,ab,ac,bc⟩⟩
  · obtain ⟨v,hv,w,H,edge,U,ch,sub,sep⟩ :=
      sprout conn (not_disjoint_iff.mpr ⟨a,ap,aC⟩) cC cE cp
    obtain ⟨B,T'⟩ := T.graft (mem_inter.mp hv).1 (notMem_empty _) U sep edge
    exact ⟨_,_,B,union_subset pc sub,T',two_lt_card_iff.mpr ⟨a,b,c,
      mem_inter.mpr ⟨mem_union_left _ ap,aE⟩,mem_inter.mpr ⟨mem_union_left _ bp,bE⟩,
      mem_inter.mpr ⟨mem_union_right _ ch,cE⟩,ab,ac,bc⟩⟩

/-- A connected triple avoiding the proposed deletion set forces strictly
larger forest support. -/
theorem Forest.enlarge (F : Forest G E A B) (conn : ConnectedOn G C)
    (many : 3 ≤ (C ∩ E).card) (clean : Disjoint C (B ∪ (A ∩ E))) :
    ∃ A' B', A' ⊆ A ∪ C ∧ A.card < A'.card ∧ Forest G E A' B' := by
  by_cases hit : Disjoint A C
  · obtain ⟨x,H,K,sub,T,m⟩ := three_tree conn many
    have sep := Disjoint.mono_left sub hit.symm
    refine ⟨_,_,union_subset (sub.trans subset_union_right) subset_union_left,?_,
      .add T m F sep⟩
    rw [card_union_of_disjoint sep]
    have pos : 0 < H.card := card_pos.mpr ⟨x,T.root⟩
    omega
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C ∩ E).card by omega)
    obtain ⟨xc,xe⟩ := mem_inter.mp hx
    have fresh : x ∉ A := fun xa =>
      disjoint_left.mp clean xc (mem_union_right _ (mem_inter.mpr ⟨xa,xe⟩))
    obtain ⟨v,hv,w,H,edge,U,xh,sub,sep⟩ := sprout conn hit xc xe fresh
    obtain ⟨va,vc⟩ := mem_inter.mp hv
    have free : v ∉ B := fun vb => disjoint_left.mp clean vc (mem_union_left _ vb)
    obtain ⟨K,F'⟩ := F.graft va free U sep edge
    refine ⟨_,K,union_subset_union (Subset.refl _) sub,?_,F'⟩
    exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
      ⟨x,mem_union_right _ xh,fresh⟩)

/-- The fork vertices and covered terminals of a maximum forest separate
all remaining terminals into groups of size at most two. -/
theorem maximal_forest [Fintype V] (G : SimpleGraph V) (Z E : Finset V) :
    ∃ A B, A ⊆ Z ∧ Forest G E A B ∧
      ∀ C : Finset V, C ⊆ Z \ (B ∪ (A ∩ E)) → ConnectedOn G C → (C ∩ E).card < 3 := by
  classical
  let pool := (univ : Finset (Finset V)).filter fun A => A ⊆ Z ∧ ∃ B, Forest G E A B
  have live : ∅ ∈ pool :=
    mem_filter.mpr ⟨mem_univ _,empty_subset _,∅,.empty⟩
  obtain ⟨A,hA,best⟩ := exists_max_image pool card ⟨∅,live⟩
  obtain ⟨_,sub,B,F⟩ := mem_filter.mp hA
  refine ⟨A,B,sub,F,fun C hC conn => ?_⟩
  by_contra! many
  have clean : Disjoint C (B ∪ (A ∩ E)) := disjoint_left.mpr fun _ hc => (mem_sdiff.mp (hC hc)).2
  obtain ⟨A',B',inAC,larger,F'⟩ := F.enlarge conn many clean
  exact larger.not_ge (best _ (mem_filter.mpr ⟨mem_univ _,
    inAC.trans (union_subset sub (hC.trans sdiff_subset)),B',F'⟩))

end LargeTransversals.Upper.TreeCut

end

section

/-!
# Extracting disjoint connected triples

Cut from the leaves upwards. A subtree passes a connected root remainder
having at most two terminals to its parent. When two remainders meet at a
new root, their union with this root has at most five terminals. If it has
at least three we can use it as a new piece and pass up the empty set.
-/

namespace LargeTransversals.Upper.TreeCut

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- Vertex-disjoint connected sets inside A, each containing three terminals. -/
def Packs (G : SimpleGraph V) (E A : Finset V) (n : ℕ) : Prop :=
  ∃ C : Fin n → Finset V,
    (∀ i, C i ⊆ A ∧ ConnectedOn G (C i) ∧ 3 ≤ (C i ∩ E).card) ∧
      Pairwise (fun i j => Disjoint (C i) (C j))

/-- The number of terminals is at most c times the packing size. -/
def Covered (G : SimpleGraph V) (E A : Finset V) (c : ℕ) : Prop :=
  ∃ n, Packs G E A n ∧ (A ∩ E).card ≤ c*n

/-- B has already been accounted for. R can still join the parent. -/
def Split (G : SimpleGraph V) (E : Finset V) (x : V) (A : Finset V) : Prop :=
  ∃ R B, R ∪ B = A ∧ Disjoint R B ∧ Covered G E B 5 ∧
    ConnectedOn G R ∧ (R = ∅ ∨ x ∈ R) ∧ (R ∩ E).card ≤ 2

variable {G : SimpleGraph V} {E A B C D R S : Finset V} {x y z : V} {c m n : ℕ}

theorem Packs.add (p : Packs G E A m) (q : Packs G E C n) (sep : Disjoint A C) :
    Packs G E (A ∪ C) (m+n) := by
  obtain ⟨a,ha,da⟩ := p
  obtain ⟨b,hb,db⟩ := q
  refine ⟨Fin.append a b,?_,?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact ⟨(ha j).1.trans subset_union_left,(ha j).2⟩
    · rw [Fin.append_right]
      exact ⟨(hb j).1.trans subset_union_right,(hb j).2⟩
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro ne
    · exact da (fun eq => ne (congrArg _ eq))
    · exact Disjoint.mono (ha _).1 (hb _).1 sep
    · exact Disjoint.mono (hb _).1 (ha _).1 sep.symm
    · exact db (fun eq => ne (congrArg _ eq))

theorem Packs.trim (p : Packs G E A n) (sub : A ⊆ B) (le : m ≤ n) :
    Packs G E B m := by
  obtain ⟨f,hf,dis⟩ := p
  exact ⟨fun i => f (Fin.castLE le i),
    fun i => ⟨(hf _).1.trans sub,(hf _).2⟩,
    fun _ _ ne => dis ((Fin.castLE_injective le).ne ne)⟩

theorem Covered.empty (G : SimpleGraph V) (E : Finset V) (c : ℕ) : Covered G E ∅ c := by
  exact ⟨0,⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩,by simp⟩

theorem Covered.one (conn : ConnectedOn G A) (lo : 3 ≤ (A ∩ E).card)
    (hi : (A ∩ E).card ≤ c) : Covered G E A c := by
  refine ⟨1,⟨fun _ => A,fun _ => ⟨Subset.refl _,conn,lo⟩,?_⟩,by simpa⟩
  exact fun i j ne => (ne (Subsingleton.elim _ _)).elim

theorem Covered.add (p : Covered G E A c) (q : Covered G E C c) (sep : Disjoint A C) :
    Covered G E (A ∪ C) c := by
  obtain ⟨m,a,ha⟩ := p
  obtain ⟨n,b,hb⟩ := q
  refine ⟨m+n,a.add b sep,?_⟩
  rw [terminals_union E sep,Nat.mul_add]
  exact Nat.add_le_add ha hb

/-- If this root piece is large enough, use it now. Otherwise retain it. -/
theorem split_at (eq : R ∪ B = A) (dis : Disjoint R B) (done : Covered G E B 5)
    (conn : ConnectedOn G R) (root : x ∈ R) (size : (R ∩ E).card ≤ 5) :
    Split G E x A := by
  by_cases large : 3 ≤ (R ∩ E).card
  · have all := (Covered.one conn large size).add done dis
    rw [eq] at all
    exact ⟨∅,A,empty_union _,disjoint_empty_left _,all,
      fun _ hv => (notMem_empty _ hv).elim,Or.inl rfl,by simp⟩
  · exact ⟨R,B,eq,dis,done,conn,Or.inr root,by omega⟩

theorem join_root (conn : ConnectedOn G A) (mem : x ∈ A)
    (e : G.Adj x y) (child : ConnectedOn G R) (root : R = ∅ ∨ y ∈ R) :
    ConnectedOn G (A ∪ R) := by
  rcases root with rfl | yr
  · rwa [union_empty]
  · exact conn.adj child mem yr e

theorem insert_bound (E A : Finset V) (x : V) :
    ((insert x A) ∩ E).card ≤ 1 + (A ∩ E).card := by
  rw [← singleton_union, union_inter_distrib_right]
  refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (card_le_card inter_subset_left).trans (card_singleton _).le

theorem Split.single (G : SimpleGraph V) (E : Finset V) (x : V) :
    Split G E x {x} := by
  refine split_at (union_empty _) (disjoint_empty_right _) (.empty _ _ _)
    (.single G x) (mem_singleton_self _) ?_
  exact (card_le_card inter_subset_left).trans ((card_singleton _).le.trans (by decide))

theorem Split.line (p : Split G E y A) (e : G.Adj x y) (fresh : x ∉ A) :
    Split G E x (insert x A) := by
  obtain ⟨R,B,rfl,sep,done,conn,root,small⟩ := p
  have hb : x ∉ B := fun h => fresh (mem_union_right _ h)
  have join := join_root (.single G x) (mem_singleton_self _) e conn root
  rw [singleton_union] at join
  refine split_at (insert_union x R B) (disjoint_insert_left.mpr ⟨hb,sep⟩)
    done join (mem_insert_self _ _) ?_
  have := insert_bound E R x
  omega

theorem Split.fork (p : Split G E y A) (q : Split G E z C) (e : G.Adj x y)
    (f : G.Adj x z) (fresh : x ∉ A ∪ C) (sep : Disjoint A C) :
    Split G E x (insert x (A ∪ C)) := by
  obtain ⟨R,B,rfl,rb,done,conn,root,small⟩ := p
  obtain ⟨S,D,rfl,sd,done',conn',root',small'⟩ := q
  obtain ⟨r,b⟩ := disjoint_union_left.mp sep
  obtain ⟨rs,rd⟩ := disjoint_union_right.mp r
  obtain ⟨bs,bd⟩ := disjoint_union_right.mp b
  have joined := join_root (.single G x) (mem_singleton_self _) e conn root
  rw [singleton_union] at joined
  have both := join_root joined (mem_insert_self _ _) f conn' root'
  rw [insert_union] at both
  have out : x ∉ B ∪ D := fun h => fresh (union_subset_union subset_union_right subset_union_right h)
  refine split_at (R := insert x (R ∪ S)) (B := B ∪ D) ?_ ?_ (done.add done' bd)
    both (mem_insert_self _ _) ?_
  · rw [insert_union,union_assoc,union_assoc,union_left_comm S B D]
  · exact disjoint_insert_left.mpr ⟨out,disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨rb,rd⟩,disjoint_union_right.mpr ⟨bs.symm,sd⟩⟩⟩
  · have := insert_bound E (R ∪ S) x
    rw [terminals_union E rs] at this
    omega

theorem Tree.split (T : Tree G E x A B) : Split G E x A := by
  induction T with
  | leaf => exact .single _ _ _
  | line e fresh _ ih => exact ih.line e fresh
  | fork e f fresh sep _ _ ih jh => exact ih.fork jh e f fresh sep

theorem Tree.covered (T : Tree G E x A B) (large : 3 ≤ (A ∩ E).card) :
    Covered G E A 7 := by
  obtain ⟨R,D,rfl,dis,⟨n,p,bound⟩,_,_,left⟩ := T.split
  refine ⟨n,p.trim subset_union_right le_rfl,?_⟩
  rw [terminals_union E dis] at large ⊢
  omega

theorem Forest.covered (F : Forest G E A B) : Covered G E A 7 := by
  induction F with
  | empty => exact .empty _ _ _
  | add T large _ sep ih => exact (T.covered large).add ih sep

end LargeTransversals.Upper.TreeCut

end

section

/-!
# Packing or separating terminal triples

Within an arbitrary vertex set Z, pack disjoint connected triples of
terminals or delete a small set meeting every such triple.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If t connected triples cannot be packed, at most 14(t−1) vertices
suffice to separate the terminals into parts of size at most two. -/
theorem forest_alternative_sharp (G : SimpleGraph V) (Z E : Finset V)
    (hE : E ⊆ Z) (t : ℕ) :
    (∃ C : Fin t → Finset V,
      (∀ i, C i ⊆ Z ∧ ConnectedOn G (C i) ∧ 3 ≤ (C i ∩ E).card) ∧
        Pairwise (fun i j => Disjoint (C i) (C j))) ∨
    (∃ S : Finset V, S ⊆ Z ∧ S.card ≤ 14 * (t - 1) ∧
      ∀ C : Finset V, C ⊆ Z \ S → ConnectedOn G C → (C ∩ E).card < 3) := by
  obtain ⟨A,B,sub,F,cut⟩ := TreeCut.maximal_forest G Z E
  obtain ⟨n,p,bound⟩ := F.covered
  by_cases enough : t ≤ n
  · exact Or.inl (p.trim sub enough)
  · refine Or.inr ⟨_,union_subset (F.forks.1.trans sub) (inter_subset_right.trans hE),?_,cut⟩
    have := F.forks.2
    have := card_union_le B (A ∩ E)
    omega

/-- The terminal forest alternative in the form used for the disjoint-link estimate. -/
theorem forest_alternative (G : SimpleGraph V) (Z E : Finset V) (hE : E ⊆ Z) (t : ℕ) :
    (∃ C : Fin t → Finset V,
      (∀ i, C i ⊆ Z ∧ ConnectedOn G (C i) ∧ 3 ≤ (C i ∩ E).card) ∧
        Pairwise (fun i j => Disjoint (C i) (C j))) ∨
    (∃ S : Finset V, S ⊆ Z ∧ S.card ≤ 36 * t ∧
      ∀ C : Finset V, C ⊆ Z \ S → ConnectedOn G C → (C ∩ E).card < 3) := by
  rcases forest_alternative_sharp G Z E hE t with pack | ⟨S,sub,size,cut⟩
  · exact Or.inl pack
  · exact Or.inr ⟨S,sub,by omega,cut⟩

end LargeTransversals.Upper

end

section

/-!
# A fresh three-leaf star by incidence counting

U i is the private reserved prefix of row i. Even after discarding all used
rows and all rows whose prefix contains an old centre, a common neighbour
of three remaining rows can be found outside their own prefixes.
-/

namespace LargeTransversals.Upper.TreeCut.Stars

open Finset

variable {V : Type*} [DecidableEq V] {p t : ℕ}

/-- A candidate to extend a family using hubs H and leaves L. The hub's
interaction with old leaf prefixes is checked separately. -/
structure Candidate (U N : Fin p → Finset V) (rich : Finset (Fin p)) (H : Finset V)
    (L : Finset (Fin p)) (x : V) (T : Finset (Fin p)) : Prop where
  fresh : x ∉ H
  triple : T.card = 3
  allowed : T ⊆ rich
  sees : ∀ i ∈ T, x ∈ N i
  spare : Disjoint T L
  away : ∀ i ∈ T, Disjoint (U i) H
  localOff : ∀ i ∈ T, x ∉ U i

variable {U N : Fin p → Finset V} {rich L : Finset (Fin p)} {H : Finset V}

/-- At most one row is excluded per old hub because the prefixes are disjoint. -/
theorem blocked (apart : Pairwise fun i j => Disjoint (U i) (U j)) (H : Finset V) :
    (univ.filter fun i => ¬ Disjoint (U i) H).card ≤ H.card := by
  let B := univ.filter fun i => ¬ Disjoint (U i) H
  have meet : ∀ i : B, ∃ v : H, v.val ∈ U i.val := by
    intro i
    obtain ⟨v,hv,vh⟩ := not_disjoint_iff.mp (mem_filter.mp i.property).2
    exact ⟨⟨v,vh⟩,hv⟩
  choose f hf using meet
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (apart ne) (hf i) (eq.symm ▸ hf j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- Count incidences by rows and by centres. -/
theorem common (Q : Finset (Fin p)) (W : Finset V) (M : Fin p → Finset V)
    (pos : 0 < p) (rows : p ≤ 5 * Q.card) (volume : W.card ≤ p*p)
    (inside : ∀ i ∈ Q, M i ⊆ W) (low : ∀ i ∈ Q, 20*p ≤ (M i).card) :
    ∃ x ∈ W, 3 ≤ (Q.filter fun i => x ∈ M i).card := by
  by_contra! tiny
  have upper : Q.card * (20*p) ≤ W.card * 2 := by
    calc
      _ = ∑ _i ∈ Q, 20*p := by simp
      _ ≤ ∑ i ∈ Q, (M i).card := sum_le_sum low
      _ = ∑ i ∈ Q, ∑ v ∈ W, if v ∈ M i then 1 else 0 := by
        apply sum_congr rfl
        intro i hi
        have eq : W.filter (fun v => v ∈ M i) = M i := by
          ext v
          exact mem_filter.trans ⟨And.right,fun h => ⟨inside i hi h,h⟩⟩
        rw [← sum_filter,eq]
        simp
      _ = ∑ v ∈ W, (Q.filter fun i => v ∈ M i).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        rw [← sum_filter]
        simp
      _ ≤ ∑ _v ∈ W, 2 := sum_le_sum (fun v hv => Nat.le_of_lt_succ (tiny v hv))
      _ = _ := by simp
  rw [Nat.mul_left_comm Q.card 20 p] at upper
  have bound := Nat.mul_le_mul_right p rows
  rw [Nat.mul_assoc] at bound
  have positive := Nat.mul_pos pos pos
  omega

theorem fresh_candidate (hp : 1 ≤ t) (small : 1000*t ≤ p)
    (many : p ≤ 4*rich.card) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (size : ∀ i, (U i).card ≤ p) (sub : ∀ i ∈ rich, N i ⊆ univ.biUnion U)
    (deg : ∀ i ∈ rich, 100*p ≤ (N i).card)
    (hubs : H.card ≤ 2*t) (leaves : L.card ≤ 6*t) :
    ∃ x T, Candidate U N rich H L x T := by
  let B := univ.filter fun i => ¬ Disjoint (U i) H
  let Q := rich \ (L ∪ B)
  let W := univ.biUnion U
  let M := fun i => N i \ (H ∪ U i)
  have rows : p ≤ 5 * Q.card := by
    have hb : B.card ≤ H.card := blocked apart H
    have a : rich.card ≤ Q.card + (L ∪ B).card := card_le_card_sdiff_add_card
    have b := card_union_le L B
    omega
  have vol : W.card ≤ p*p := by
    simpa only [card_univ,Fintype.card_fin] using
      card_biUnion_le_card_mul univ U p (fun i _ => size i)
  have inside : ∀ i ∈ Q, M i ⊆ W :=
    fun i hi => sdiff_subset.trans (sub i (mem_sdiff.mp hi).1)
  have low : ∀ i ∈ Q, 20*p ≤ (M i).card := by
    intro i hi
    have d := deg i (mem_sdiff.mp hi).1
    have b : (N i).card ≤ (M i).card + (H ∪ U i).card := card_le_card_sdiff_add_card
    have c := card_union_le H (U i)
    have e := size i
    omega
  obtain ⟨x,_,m⟩ := common Q W M (by omega) rows vol inside low
  obtain ⟨T,hT,card⟩ := le_card_iff_exists_subset_card.mp m
  have data : ∀ i ∈ T, (i ∈ rich ∧ i ∉ L ∪ B) ∧ (x ∈ N i ∧ x ∉ H ∪ U i) := by
    intro i hi
    obtain ⟨hq,hm⟩ := mem_filter.mp (hT hi)
    exact ⟨mem_sdiff.mp hq,mem_sdiff.mp hm⟩
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < T.card by omega)
  refine ⟨x,T,fun h => (data j hj).2.2 (mem_union_left _ h),card,
    fun i hi => (data i hi).1.1,fun i hi => (data i hi).2.1,?_,?_,?_⟩
  · exact disjoint_left.mpr fun i hi h => (data i hi).1.2 (mem_union_left _ h)
  · intro i hi
    by_contra hd
    exact (data i hi).1.2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hd⟩))
  · exact fun i hi h => (data i hi).2.2 (mem_union_right _ h)

end LargeTransversals.Upper.TreeCut.Stars

end

section

/-!
# Choosing disjoint three-leaf stars

Grow two collections simultaneously. Their leaf rows are globally disjoint.
A new centre is outside all used leaf prefixes in at least one collection,
since different prefixes are disjoint. Add its star to that collection.
-/

namespace LargeTransversals.Upper

open Finset

namespace TreeCut.Stars

variable {V : Type*} [DecidableEq V] {p t : ℕ}

abbrev Star (V : Type*) (p : ℕ) := V × Finset (Fin p)

def hubs (A : Finset (Star V p)) : Finset V := A.image Prod.fst

omit [DecidableEq V] in
def leaves (A : Finset (Star V p)) : Finset (Fin p) := A.biUnion Prod.snd

structure Valid (U N : Fin p → Finset V) (rich : Finset (Fin p))
    (A : Finset (Star V p)) : Prop where
  triple : ∀ a ∈ A, a.2.card = 3
  allowed : ∀ a ∈ A, a.2 ⊆ rich
  sees : ∀ a ∈ A, ∀ i ∈ a.2, a.1 ∈ N i
  separate : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≠ b.1 ∧ Disjoint a.2 b.2
  off : ∀ x ∈ hubs A, ∀ i ∈ leaves A, x ∉ U i

variable {U N : Fin p → Finset V} {rich T : Finset (Fin p)} {A B : Finset (Star V p)}
  {x : V}

theorem valid_empty (U N : Fin p → Finset V) (rich : Finset (Fin p)) :
    Valid U N rich ∅ := by
  constructor <;> simp [hubs]

theorem Valid.leaf_count (a : Valid U N rich A) : (leaves A).card ≤ A.card * 3 :=
  card_biUnion_le_card_mul A Prod.snd 3 (fun i hi => (a.triple i hi).le)

theorem room (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (sep : Disjoint (leaves A) (leaves B)) (x : V) :
    (∀ i ∈ leaves A, x ∉ U i) ∨ (∀ i ∈ leaves B, x ∉ U i) := by
  by_cases h : ∀ i ∈ leaves A, x ∉ U i
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi,hx⟩ := h
  refine Or.inr (fun j hj hx' => ?_)
  have ne : i ≠ j := fun eq => disjoint_left.mp sep hi (eq.symm ▸ hj)
  exact disjoint_left.mp (apart ne) hx hx'

theorem Valid.extend (a : Valid U N rich A) (sep : Disjoint (leaves A) (leaves B))
    (can : Candidate U N rich (hubs A ∪ hubs B) (leaves A ∪ leaves B) x T)
    (place : ∀ i ∈ leaves A, x ∉ U i) :
    ∃ C, Valid U N rich C ∧ Disjoint (leaves C) (leaves B) ∧ C.card = A.card + 1 := by
  let s : Star V p := (x,T)
  have new : x ∉ hubs A := fun h => can.fresh (mem_union_left _ h)
  have fresh : s ∉ A := fun h => new (mem_image_of_mem Prod.fst h)
  have hH : hubs (insert s A) = insert x (hubs A) := by rw [hubs,hubs,image_insert]
  have hL : leaves (insert s A) = T ∪ leaves A := by rw [leaves,leaves,biUnion_insert]
  obtain ⟨ta,tb⟩ := disjoint_union_right.mp can.spare
  have gap : ∀ b ∈ A, x ≠ b.1 ∧ Disjoint T b.2 := by
    intro b hb
    refine ⟨fun e => new (mem_image.mpr ⟨b,hb,e.symm⟩),?_⟩
    exact ta.mono_right (fun i hi => mem_biUnion.mpr ⟨b,hb,hi⟩)
  refine ⟨insert s A,?_,by rw [hL]; exact disjoint_union_left.mpr ⟨tb,sep⟩,
    card_insert_of_notMem fresh⟩
  constructor
  · intro b hb
    rcases mem_insert.mp hb with rfl | h
    · exact can.triple
    · exact a.triple _ h
  · intro b hb
    rcases mem_insert.mp hb with rfl | h
    · exact can.allowed
    · exact a.allowed _ h
  · intro b hb
    rcases mem_insert.mp hb with rfl | h
    · exact can.sees
    · exact a.sees _ h
  · intro b hb c hc ne
    rcases mem_insert.mp hb with rfl | bh <;> rcases mem_insert.mp hc with rfl | ch
    · exact (ne rfl).elim
    · exact gap _ ch
    · exact ⟨(gap _ bh).1.symm,(gap _ bh).2.symm⟩
    · exact a.separate _ bh _ ch ne
  · rw [hH,hL]
    intro y hy i hi
    rcases mem_insert.mp hy with rfl | yh <;> rcases mem_union.mp hi with it | ia
    · exact can.localOff i it
    · exact place i ia
    · exact fun h => disjoint_left.mp (can.away i it) h (mem_union_left _ yh)
    · exact a.off _ yh _ ia

theorem grow (hp : 1 ≤ t) (small : 1000*t ≤ p)
    (many : p ≤ 4*rich.card) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (size : ∀ i, (U i).card ≤ p) (sub : ∀ i ∈ rich, N i ⊆ univ.biUnion U)
    (deg : ∀ i ∈ rich, 100*p ≤ (N i).card) (n : ℕ) (bound : n ≤ 2*t) :
    ∃ A B, Valid U N rich A ∧ Valid U N rich B ∧ Disjoint (leaves A) (leaves B) ∧
      A.card + B.card = n := by
  induction n with
  | zero => exact ⟨∅,∅,valid_empty _ _ _,valid_empty _ _ _,by simp [leaves],by simp⟩
  | succ n ih =>
    obtain ⟨A,B,a,b,sep,total⟩ := ih (by omega)
    have hH : (hubs A ∪ hubs B).card ≤ 2*t := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add (show (hubs A).card ≤ A.card from card_image_le)
        (show (hubs B).card ≤ B.card from card_image_le)).trans (by omega)
    have hL : (leaves A ∪ leaves B).card ≤ 6*t := by
      apply (card_union_le _ _).trans
      exact (Nat.add_le_add a.leaf_count b.leaf_count).trans (by omega)
    obtain ⟨v,R,can⟩ := fresh_candidate hp small many apart size sub deg hH hL
    rcases room apart sep v with ha | hb
    · obtain ⟨C,c,cb,num⟩ := a.extend sep can ha
      exact ⟨C,B,c,b,cb,by omega⟩
    · rw [union_comm (hubs A), union_comm (leaves A)] at can
      obtain ⟨C,c,ca,num⟩ := b.extend sep.symm can hb
      exact ⟨A,C,a,c,ca.symm,by omega⟩

private theorem index_set {α : Type*} {F : Finset α} {n : ℕ} (many : n ≤ F.card) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ F := by
  let f := F.equivFin.symm
  refine ⟨fun i => (f (Fin.castLE many i)).val,?_,fun _ => (f _).property⟩
  intro i j eq
  exact Fin.castLE_injective many (f.injective (Subtype.ext eq))

theorem Valid.select (a : Valid U N rich A) (many : t ≤ A.card) :
    ∃ (hub : Fin t → V) (leaf : Fin t → Fin 3 → Fin p),
      Function.Injective hub ∧ Function.Injective (fun z : Fin t × Fin 3 => leaf z.1 z.2) ∧
      (∀ i j, leaf i j ∈ rich) ∧ (∀ i j, hub i ∈ N (leaf i j)) ∧
      (∀ i j k, hub k ∉ U (leaf i j)) := by
  obtain ⟨s,inj,hs⟩ := index_set many
  choose leaf hl ml using fun i => index_set (a.triple _ (hs i)).ge
  refine ⟨fun i => (s i).1,leaf,?_,?_,
    fun i j => a.allowed _ (hs i) (ml i j),fun i j => a.sees _ (hs i) _ (ml i j),?_⟩
  · intro i j eq
    by_contra ne
    exact (a.separate _ (hs i) _ (hs j) (inj.ne ne)).1 eq
  · rintro ⟨i,j⟩ ⟨k,l⟩ eq
    change leaf i j = leaf k l at eq
    by_cases same : i = k
    · subst k
      exact Prod.ext rfl (hl i eq)
    · exact (disjoint_left.mp (a.separate _ (hs i) _ (hs k) (inj.ne same)).2
        (ml i j) (eq.symm ▸ ml k l)).elim
  · intro i j k
    exact a.off _ (mem_image_of_mem Prod.fst (hs k)) _
      (mem_biUnion.mpr ⟨s i,hs i,ml i j⟩)

end TreeCut.Stars

/-- Sufficiently many high-degree rows give disjoint three-leaf stars
whose centres avoid the reserved prefixes of all selected rows. -/
theorem three_stars {V : Type*} [DecidableEq V] [Fintype V] {p t : ℕ}
    (hp : 1 ≤ t) (small : 1000*t ≤ p) (rich : Finset (Fin p)) (many : p ≤ 4*rich.card)
    (U : Fin p → Finset V) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (size : ∀ i, (U i).card ≤ p) (N : Fin p → Finset V)
    (sub : ∀ i ∈ rich, N i ⊆ univ.biUnion U) (deg : ∀ i ∈ rich, 100*p ≤ (N i).card) :
    ∃ (hub : Fin t → V) (leaf : Fin t → Fin 3 → Fin p),
      Function.Injective hub ∧ Function.Injective (fun z : Fin t × Fin 3 => leaf z.1 z.2) ∧
      (∀ i a, leaf i a ∈ rich) ∧ (∀ i a, hub i ∈ N (leaf i a)) ∧
      (∀ i a j, hub j ∉ U (leaf i a)) := by
  obtain ⟨A,B,a,b,_,total⟩ :=
    TreeCut.Stars.grow hp small many apart size sub deg (2*t) le_rfl
  by_cases chooseA : t ≤ A.card
  · exact a.select chooseA
  · exact b.select (by omega)

end LargeTransversals.Upper

end
