module

public import LPTLCT.Lower.Foundation

@[expose] public section

section

/-! # A sparse system of transitions

A permutation orders the blocks of the two rails cyclically.  A transition is
named by its initial block.  Identifying blocks in the same piece gives an
Eulerian directed multigraph.  The selected transitions are required to be
balanced and connected on their incident pieces.
-/

namespace LargeTransversals.Upper.Rail

open Finset

variable {V I U : Type} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- A nonempty connected, balanced system with many covered blocks and
few terminal neighbours per block. -/
structure Selected (σ : Equiv.Perm V) (piece : V → I) (nb : U → Finset V)
    (J t : ℕ) (E : Finset V) : Prop where
  nonempty : E.Nonempty
  balanced : ∀ i : I, (E.filter fun v => piece v = i).card =
    (E.filter fun v => piece (σ v) = i).card
  connected : ∀ P : I → Prop, (∀ v ∈ E, P (piece v) ↔ P (piece (σ v))) →
    ∀ v ∈ E, ∀ w ∈ E, P (piece v) ↔ P (piece w)
  covered : Fintype.card V ≤ 2 * t ^ (8 * J) *
    (univ.filter fun v => ∃ w ∈ E, piece w = piece v).card
  sparse : ∀ u, ((nb u).filter fun w => w ∈ E ∨ σ.symm w ∈ E).card ≤ t ^ (2 * J) / t ^ 4

end LargeTransversals.Upper.Rail

end

section

/-! # Simple directed cycles in a balanced transition system

Edges have arbitrary labels, and a directed loop is allowed. A minimal nonempty
edge family in which each arrival can be followed by a departure is already a
simple cycle. Removing it preserves balance. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {V I : Type} [DecidableEq I]
  {a b : V → I} {E F C : Finset V}

/-- Equality of incoming and outgoing multiplicities. -/
def Even (a b : V → I) (E : Finset V) : Prop :=
  ∀ i, (E.filter fun v => a v = i).card = (E.filter fun v => b v = i).card

/-- Connectedness on the pieces incident with an edge. -/
def United (a b : V → I) (E : Finset V) : Prop :=
  ∀ P : I → Prop, (∀ v ∈ E, P (a v) ↔ P (b v)) →
    ∀ v ∈ E, ∀ w ∈ E, P (a v) ↔ P (a w)

/-- A simple directed cycle, specified by its transition labels. -/
structure Circuit (a b : V → I) (C : Finset V) : Prop where
  ne : C.Nonempty
  out_unique : Set.InjOn a ↑C
  in_unique : Set.InjOn b ↑C
  even : Even a b C
  united : United a b C

theorem Even.next (h : Even a b E) (v : V) (hv : v ∈ E) :
    ∃ w ∈ E, a w = b v := by
  have pos : 0 < (E.filter fun w => b w = b v).card :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  rw [← h] at pos
  obtain ⟨w,hw⟩ := card_pos.mp pos
  exact ⟨w,mem_filter.mp hw⟩

theorem Even.follow (h : Even a b E) : E.image b ⊆ E.image a := by
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr (h.next v hv)

private theorem one_per_piece (ha : Set.InjOn a ↑E) (i : I) :
    (E.filter fun v => a v = i).card = if i ∈ E.image a then 1 else 0 := by
  split
  next h =>
    obtain ⟨v,hv,eq⟩ := mem_image.mp h
    have hpos := card_pos.mpr (show (E.filter fun w => a w = i).Nonempty from
      ⟨v,mem_filter.mpr ⟨hv,eq⟩⟩)
    refine le_antisymm (card_le_one.mpr ?_) hpos
    intro x hx y hy
    obtain ⟨h₁,e₁⟩ := mem_filter.mp hx
    obtain ⟨h₂,e₂⟩ := mem_filter.mp hy
    exact ha h₁ h₂ (e₁.trans e₂.symm)
  next h =>
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun v hv => h (mem_image.mpr ⟨v,mem_filter.mp hv⟩)

variable [DecidableEq V]

theorem Even.exists_circuit (h : Even a b E) (ne : E.Nonempty) :
    ∃ C ⊆ E, Circuit a b C := by
  classical
  let pool := E.powerset.filter fun C => C.Nonempty ∧ C.image b ⊆ C.image a
  have hp : E ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl E),ne,h.follow⟩
  obtain ⟨D,hD,low⟩ := exists_min_image pool card ⟨E,hp⟩
  obtain ⟨hDE,nD,cover⟩ := mem_filter.mp hD
  have sub : D ⊆ E := mem_powerset.mp hDE
  have minimal : ∀ L ⊆ D, L.Nonempty → L.image b ⊆ L.image a → L = D :=
    fun L le neL cov => eq_of_subset_of_card_le le (low L
      (mem_filter.mpr ⟨mem_powerset.mpr (le.trans sub),neL,cov⟩))
  -- Keep just one departure per arrival piece. Minimality forces all edges
  -- to survive, proving that both endpoint maps are injective on D.
  have rep : ∀ i ∈ D.image b, ∃ v ∈ D, a v = i := fun _ hi => mem_image.mp (cover hi)
  let : Nonempty V := ⟨nD.choose⟩
  choose! f hf af using rep
  let L := (D.image b).image f
  have lsub : L ⊆ D := image_subset_iff.mpr hf
  have hit : D.image b ⊆ L.image a := fun i hi =>
    mem_image.mpr ⟨f i,mem_image.mpr ⟨i,hi,rfl⟩,af i hi⟩
  have eq : L = D := minimal L lsub ((nD.image b).image f)
    ((image_mono b lsub).trans hit)
  have num : D.card ≤ (D.image b).card := (congrArg card eq).symm.le.trans (show L.card ≤ (D.image b).card from card_image_le)
  have same : D.image b = D.image a :=
    eq_of_subset_of_card_le cover (card_image_le.trans num)
  have ia : Set.InjOn a ↑D := injOn_of_card_image_eq
    (le_antisymm card_image_le (by rw [← same]; exact num))
  have ib : Set.InjOn b ↑D := injOn_of_card_image_eq (le_antisymm card_image_le num)
  refine ⟨D,sub,nD,ia,ib,?_,?_⟩
  · intro i
    rw [one_per_piece ia,one_per_piece ib,same]
  · intro P step u hu v hv
    have force : ∀ x ∈ D, ∀ y ∈ D, P (a x) → P (a y) := by
      intro x hx y hy px
      let H := D.filter (fun z => P (a z))
      have cov : H.image b ⊆ H.image a := by
        intro i hi
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
        obtain ⟨zd,pz⟩ := mem_filter.mp hz
        obtain ⟨w,wd,aw⟩ := mem_image.mp (cover (mem_image.mpr ⟨z,zd,rfl⟩))
        exact mem_image.mpr ⟨w,mem_filter.mpr ⟨wd,aw.symm ▸ (step z zd).mp pz⟩,aw⟩
      have hd : H = D := minimal H (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,px⟩⟩ cov
      exact (mem_filter.mp (show y ∈ H from hd.symm ▸ hy)).2
    exact ⟨force u hu v hv,force v hv u hu⟩

private theorem filter_diff_card (F E : Finset V) (sub : F ⊆ E) (p : V → Prop)
    [DecidablePred p] :
    ((E \ F).filter p).card + (F.filter p).card = (E.filter p).card := by
  rw [show (E \ F).filter p = E.filter p \ F.filter p by
    ext v
    simp only [mem_sdiff,mem_filter]
    tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ sub)

theorem Even.remove (h : Even a b E) (f : Even a b F) (sub : F ⊆ E) :
    Even a b (E \ F) := by
  intro i
  have x := filter_diff_card F E sub (fun v => a v = i)
  rw [f i, h i] at x
  exact Nat.add_right_cancel (x.trans (filter_diff_card F E sub (fun v => b v = i)).symm)

/-- A partition of labelled edges into simple directed cycles. -/
structure Decomposition (a b : V → I) (E : Finset V) (A : Finset (Finset V)) : Prop where
  cycle : ∀ C ∈ A, Circuit a b C
  separate : (↑A : Set (Finset V)).PairwiseDisjoint id
  total : A.biUnion id = E

theorem Even.decompose (h : Even a b E) : ∃ A, Decomposition a b E A := by
  induction E using strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅,by constructor <;> simp⟩
    obtain ⟨C,sub,cy⟩ := h.exists_circuit ne
    obtain ⟨A,ha⟩ := ih (E \ C) (sdiff_ssubset sub cy.ne) (h.remove cy.even sub)
    have dis : ∀ D ∈ A, Disjoint C D := by
      intro D hD
      apply disjoint_left.mpr
      intro v vc vd
      have hmem : v ∈ A.biUnion id := mem_biUnion.mpr ⟨D,hD,vd⟩
      rw [ha.total] at hmem
      exact (mem_sdiff.mp hmem).2 vc
    refine ⟨insert C A,?_,?_,?_⟩
    · intro D hd
      rcases mem_insert.mp hd with rfl | hd
      · exact cy
      exact ha.cycle D hd
    · intro D hD F hF ne
      rcases mem_insert.mp hD with rfl | dA
      · rcases mem_insert.mp hF with rfl | fA
        · exact (ne rfl).elim
        exact dis _ fA
      rcases mem_insert.mp hF with rfl | fA
      · exact (dis _ dA).symm
      exact ha.separate dA fA ne
    · rw [biUnion_insert,ha.total]
      exact union_sdiff_of_subset sub

variable {A B : Finset (Finset V)}

theorem Decomposition.card_le (h : Decomposition a b E A) :
    A.card ≤ E.card := by
  rw [← h.total,card_biUnion h.separate]
  simpa using sum_le_sum (s := A) (f := fun _ => 1) (g := fun C => C.card)
    (fun C hc => card_pos.mpr (h.cycle C hc).ne)

private theorem filter_union_count (h : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (p : V → Prop) [DecidablePred p] :
    ((B.biUnion id).filter p).card = ∑ C ∈ B, (C.filter p).card := by
  rw [filter_biUnion]
  exact card_biUnion (fun _ hx _ hy ne =>
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) (h hx hy ne))

theorem Decomposition.even (h : Decomposition a b E A) (sub : B ⊆ A) :
    Even a b (B.biUnion id) := by
  have dis := h.separate.subset
    (show (↑B : Set (Finset V)) ⊆ ↑A from fun _ hx => sub hx)
  intro i
  rw [filter_union_count dis,filter_union_count dis]
  exact sum_congr rfl fun C hc => (h.cycle C (sub hc)).even i

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Finite components in the cycle intersection relation

The intersection relation may have loops. Connectivity here is expressed by
closed predicates, so that it also covers singletons and parallel transitions. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α : Type} {r : α → α → Prop}
  {A B Q : Finset α} {x y : α}

/-- Predicate that is unchanged along contacts inside `A`. -/
def Stable (r : α → α → Prop) (A : Finset α) (P : α → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r x y → (P x ↔ P y)

/-- Any two members agree on all stable predicates. -/
def Linked (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ P : α → Prop, Stable r A P → ∀ x ∈ A, ∀ y ∈ A, P x ↔ P y

theorem Stable.restrict {P : α → Prop} (h : Stable r A P) (sub : B ⊆ A) :
    Stable r B P :=
  fun a ha b hb => h a (sub ha) b (sub hb)

variable [DecidableEq α]

omit [DecidableEq α] in
theorem linked_singleton (r : α → α → Prop) (x : α) :
    Linked r {x} := by
  intro P _ a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]

theorem Linked.attach (h : Linked r A) (hy : y ∈ A) (xy : r x y) :
    Linked r (insert x A) := by
  intro P hp
  have step : ∀ z ∈ insert x A, P z ↔ P y := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hp _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) xy
    · exact h P (hp.restrict (subset_insert _ _)) _ hz _ hy
  exact fun _ ha _ hb => (step _ ha).trans (step _ hb).symm

open scoped Classical in
/-- The component of `x` in the set `A` of cycles. -/
noncomputable def comp (r : α → α → Prop) (A : Finset α) (x : α) : Finset α :=
  A.filter fun y => ∀ P, Stable r A P → (P x ↔ P y)

omit [DecidableEq α] in
theorem mem_comp :
    y ∈ comp r A x ↔ y ∈ A ∧ ∀ P, Stable r A P → (P x ↔ P y) := by
  classical
  exact mem_filter

omit [DecidableEq α] in
theorem comp_subset : comp r A x ⊆ A := fun _ h => (mem_comp.mp h).1

omit [DecidableEq α] in
theorem self_comp (hx : x ∈ A) : x ∈ comp r A x :=
  mem_comp.mpr ⟨hx,fun _ _ => Iff.rfl⟩

omit [DecidableEq α] in
theorem Stable.on_comp {P : α → Prop} (h : Stable r A P)
    (hy : y ∈ comp r A x) : P x ↔ P y :=
  (mem_comp.mp hy).2 P h

omit [DecidableEq α] in
theorem comp_stable (r : α → α → Prop) (A : Finset α) (x : α) :
    Stable r A (· ∈ comp r A x) := by
  intro u hu v hv edge
  exact ⟨fun m => mem_comp.mpr ⟨hv,fun P hp =>
      (hp.on_comp m).trans (hp u hu v hv edge)⟩,
    fun m => mem_comp.mpr ⟨hu,fun P hp =>
      (hp.on_comp m).trans (hp u hu v hv edge).symm⟩⟩

omit [DecidableEq α] in
theorem comp_linked (r : α → α → Prop) (A : Finset α) (x : α) :
    Linked r (comp r A x) := by
  intro P hp a ha b hb
  let Q : α → Prop := fun z => z ∈ comp r A x ∧ P z
  have stable : Stable r A Q := by
    intro u hu v hv edge
    have eq := comp_stable r A x u hu v hv edge
    exact ⟨fun h => ⟨eq.mp h.1,(hp u h.1 v (eq.mp h.1) edge).mp h.2⟩,
      fun h => ⟨eq.mpr h.1,(hp u (eq.mpr h.1) v h.1 edge).mpr h.2⟩⟩
  have same : Q a ↔ Q b := (stable.on_comp ha).symm.trans (stable.on_comp hb)
  exact ⟨fun h => (same.mp ⟨ha,h⟩).2, fun h => (same.mpr ⟨hb,h⟩).2⟩

omit [DecidableEq α] in
theorem comp_eq {z : α} (h₁ : z ∈ comp r A x) (h₂ : z ∈ comp r A y) :
    comp r A x = comp r A y := by
  ext a
  have eq : ∀ P, Stable r A P → (P x ↔ P y) :=
    fun _ hp => (hp.on_comp h₁).trans (hp.on_comp h₂).symm
  exact ⟨fun h => mem_comp.mpr ⟨comp_subset h, fun P hp =>
      (eq P hp).symm.trans (hp.on_comp h)⟩,
    fun h => mem_comp.mpr ⟨comp_subset h, fun P hp =>
      (eq P hp).trans (hp.on_comp h)⟩⟩

omit [DecidableEq α] in
theorem Linked.into_comp (h : Linked r B) (sub : B ⊆ A)
    (hx : x ∈ B) : B ⊆ comp r A x := by
  intro y hy
  exact mem_comp.mpr ⟨sub hy,fun P hp => h P (hp.restrict sub) x hx y hy⟩

/-- Components formed after passing to a specified set of cycles. -/
noncomputable def parts (r : α → α → Prop) (A : Finset α) : Finset (Finset α) :=
  A.image (comp r A)

theorem part_mem (hx : x ∈ A) : comp r A x ∈ parts r A :=
  mem_image.mpr ⟨x,hx,rfl⟩

theorem part_subset (h : Q ∈ parts r A) : Q ⊆ A := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact comp_subset

theorem part_nonempty (h : Q ∈ parts r A) : Q.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact ⟨x,self_comp hx⟩

theorem part_linked (h : Q ∈ parts r A) : Linked r Q := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact comp_linked _ _ _

theorem part_stable (h : Q ∈ parts r A) : Stable r A (· ∈ Q) := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact comp_stable _ _ _

theorem part_eq (h : Q ∈ parts r A) (hx : x ∈ Q) : Q = comp r A x := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact comp_eq hx (self_comp (comp_subset hx))

theorem parts_disjoint (r : α → α → Prop) (A : Finset α) :
    (↑(parts r A) : Set (Finset α)).PairwiseDisjoint id := by
  intro B hB Q hQ hne
  exact disjoint_left.mpr fun _ hb hq =>
    hne ((part_eq hB hb).trans (part_eq hQ hq).symm)

theorem Linked.adj_part (conn : Linked r A)
    (sym : ∀ ⦃x y⦄, r x y → r y x) (sub : B ⊆ A) (ne : B.Nonempty)
    (hQ : Q ∈ parts r (A \ B)) :
    ∃ x ∈ B, ∃ y ∈ Q, r x y := by
  by_contra avoid
  have enter : ∀ x ∈ A, ∀ y ∈ Q, r x y → x ∈ Q := by
    intro x hx y hy edge
    have xb : x ∉ B := fun hb => avoid ⟨x,hb,y,hy,edge⟩
    exact (part_stable hQ x (mem_sdiff.mpr ⟨hx,xb⟩) y
      (part_subset hQ hy) edge).mpr hy
  have stable : Stable r A (· ∈ Q) := fun x hx y hy edge =>
    ⟨fun h => enter y hy x h (sym edge), fun h => enter x hx y h edge⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := part_nonempty hQ
  have xq := (conn _ stable x (sub hx) y
    (mem_sdiff.mp (part_subset hQ hy)).1).mpr hy
  exact (mem_sdiff.mp (part_subset hQ xq)).2 hx

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Passing between cycles and their incident pieces

Connectivity is transferred in both directions using closed predicates.
A test set of blocks in one piece can only see a clique of cycles, and each
of those cycles contributes at most two terminals. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {a b : V → I} {E C D N : Finset V} {A B : Finset (Finset V)}

/-- Cycles meeting at a piece. -/
def Touch (a : V → I) (C D : Finset V) : Prop :=
  ∃ x ∈ C, ∃ y ∈ D, a x = a y

omit [DecidableEq I] [DecidableEq V] in
theorem touch_symm (a : V → I) ⦃C D : Finset V⦄
    (h : Touch a C D) : Touch a D C := by
  obtain ⟨x,hx,y,hy,eq⟩ := h
  exact ⟨y,hy,x,hx,eq.symm⟩

theorem Decomposition.linked (h : Decomposition a b E A)
    (conn : United a b E) : Linked (Touch a) A := by
  intro P step
  let Q : I → Prop := fun i => ∃ C ∈ A, ∃ x ∈ C, a x = i ∧ P C
  have lift : ∀ C ∈ A, ∀ x ∈ C, Q (a x) ↔ P C := by
    intro C hc x hx
    refine ⟨?_,fun p => ⟨C,hc,x,hx,rfl,p⟩⟩
    rintro ⟨D,hd,y,hy,eq,pd⟩
    exact (step D hd C hc ⟨y,hy,x,hx,eq⟩).mp pd
  have stable : ∀ x ∈ E, Q (a x) ↔ Q (b x) := by
    intro x hx
    rw [← h.total] at hx
    obtain ⟨C,hc,xc⟩ := mem_biUnion.mp hx
    obtain ⟨y,yc,eq⟩ := (h.cycle C hc).even.next x xc
    rw [← eq,lift C hc x xc,lift C hc y yc]
  intro C hc D hd
  obtain ⟨x,hx⟩ := (h.cycle C hc).ne
  obtain ⟨y,hy⟩ := (h.cycle D hd).ne
  rw [← lift C hc x hx, ← lift D hd y hy]
  apply conn Q stable
  · rw [← h.total]; exact mem_biUnion.mpr ⟨C,hc,hx⟩
  · rw [← h.total]; exact mem_biUnion.mpr ⟨D,hd,hy⟩

theorem Decomposition.united (h : Decomposition a b E A) (sub : B ⊆ A)
    (conn : Linked (Touch a) B) : United a b (B.biUnion id) := by
  intro P step
  let Q : Finset V → Prop := fun C => ∃ x ∈ C, P (a x)
  have lift : ∀ C ∈ B, ∀ x ∈ C, Q C ↔ P (a x) := by
    intro C hc x hx
    refine ⟨?_,fun p => ⟨x,hx,p⟩⟩
    rintro ⟨y,hy,py⟩
    exact ((h.cycle C (sub hc)).united P
      (fun z hz => step z (mem_biUnion.mpr ⟨C,hc,hz⟩)) y hy x hx).mp py
  have stable : Stable (Touch a) B Q := by
    intro C hc D hd edge
    obtain ⟨x,hx,y,hy,eq⟩ := edge
    rw [lift C hc x hx,lift D hd y hy,eq]
  intro x hx y hy
  obtain ⟨C,hc,xc⟩ := mem_biUnion.mp hx
  obtain ⟨D,hd,yd⟩ := mem_biUnion.mp hy
  rw [← lift C hc x xc, ← lift D hd y yd]
  exact conn Q stable C hc D hd

variable {σ : Equiv.Perm V}

/-- Cycles incident with at least one block of the test set. -/
def candidates (σ : Equiv.Perm V) (A : Finset (Finset V)) (N : Finset V) :
    Finset (Finset V) :=
  A.filter fun C => ∃ x ∈ N, x ∈ C ∨ σ.symm x ∈ C

theorem mem_candidates :
    C ∈ candidates σ A N ↔ C ∈ A ∧ ∃ x ∈ N, x ∈ C ∨ σ.symm x ∈ C :=
  mem_filter

theorem candidates_subset : candidates σ A N ⊆ A := filter_subset _ _

private theorem incidence_bound (h : (↑B : Set (Finset V)).PairwiseDisjoint id)
    (meet : ∀ C ∈ B, ∃ x ∈ C, x ∈ N) : B.card ≤ N.card := by
  have dis : (↑B : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ N) :=
    fun _ hx _ hy ne => Disjoint.mono inter_subset_left inter_subset_left (h hx hy ne)
  have pos : ∀ C ∈ B, 1 ≤ (C ∩ N).card := by
    intro C hc
    obtain ⟨x,hx,hN⟩ := meet C hc
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hN⟩⟩
  calc
    B.card = ∑ _ ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ C ∈ B, (C ∩ N).card := sum_le_sum pos
    _ = (B.biUnion fun C => C ∩ N).card := (card_biUnion dis).symm
    _ ≤ N.card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

theorem Decomposition.candidates_card (h : Decomposition a b E A)
    (σ : Equiv.Perm V) (N : Finset V) :
    (candidates σ A N).card ≤ 2 * N.card := by
  have dis := h.separate.subset (show (↑(candidates σ A N) : Set (Finset V)) ⊆ ↑A
    from fun _ hc => candidates_subset hc)
  have meet : ∀ C ∈ candidates σ A N, ∃ x ∈ C, x ∈ N ∪ N.image σ.symm := by
    intro C hc
    obtain ⟨_,x,hx,edge⟩ := mem_candidates.mp hc
    rcases edge with hx' | hx'
    · exact ⟨x,hx',mem_union_left _ hx⟩
    exact ⟨σ.symm x,hx',mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩)⟩
  exact (incidence_bound dis meet).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

theorem Decomposition.candidate_piece
    (h : Decomposition a (fun x => a (σ x)) E A)
    {i : I} (single : ∀ x ∈ N, a x = i)
    (hc : C ∈ candidates σ A N) : ∃ x ∈ C, a x = i := by
  obtain ⟨ca,x,hx,edge⟩ := mem_candidates.mp hc
  rcases edge with hx' | hx'
  · exact ⟨x,hx',single x hx⟩
  obtain ⟨y,hy,eq⟩ := (h.cycle C ca).even.next _ hx'
  rw [Equiv.apply_symm_apply] at eq
  exact ⟨y,hy,eq.trans (single x hx)⟩

theorem Decomposition.candidate_clique
    (h : Decomposition a (fun x => a (σ x)) E A)
    {i : I} (single : ∀ x ∈ N, a x = i)
    (C : Finset V) (hc : C ∈ candidates σ A N) (D : Finset V)
    (hd : D ∈ candidates σ A N) (_ : C ≠ D) : Touch a C D := by
  obtain ⟨x,hx,eq⟩ := h.candidate_piece single hc
  obtain ⟨y,hy,eq'⟩ := h.candidate_piece single hd
  exact ⟨x,hx,y,hy,eq.trans eq'.symm⟩

omit [DecidableEq I] in
private theorem two_ends (ha : Set.InjOn a ↑C) (hb : Set.InjOn (fun x => a (σ x)) ↑C)
    {i : I} (single : ∀ x ∈ N, a x = i) :
    (N.filter fun x => x ∈ C ∨ σ.symm x ∈ C).card ≤ 2 := by
  have fst : (N.filter fun x => x ∈ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xn,xc⟩ := mem_filter.mp hx
    obtain ⟨yn,yc⟩ := mem_filter.mp hy
    exact ha xc yc ((single x xn).trans (single y yn).symm)
  have snd : (N.filter fun x => σ.symm x ∈ C).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xn,xc⟩ := mem_filter.mp hx
    obtain ⟨yn,yc⟩ := mem_filter.mp hy
    apply σ.symm.injective
    exact hb xc yc (by simpa only [Equiv.apply_symm_apply] using
      (single x xn).trans (single y yn).symm)
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add fst snd)

theorem Decomposition.terminals
    (h : Decomposition a (fun x => a (σ x)) E A)
    {i : I} (single : ∀ x ∈ N, a x = i) (sub : B ⊆ A) :
    (N.filter fun x => x ∈ B.biUnion id ∨ σ.symm x ∈ B.biUnion id).card ≤
      2 * (candidates σ A N ∩ B).card := by
  let z := fun C : Finset V => N.filter fun x => x ∈ C ∨ σ.symm x ∈ C
  have small : ∀ C ∈ candidates σ A N ∩ B, (z C).card ≤ 2 := by
    intro C hc
    have cy := h.cycle C (sub (mem_inter.mp hc).2)
    exact two_ends cy.out_unique cy.in_unique single
  have inc : (N.filter fun x => x ∈ B.biUnion id ∨ σ.symm x ∈ B.biUnion id) ⊆
      (candidates σ A N ∩ B).biUnion z := by
    intro x hx
    obtain ⟨xn,edge⟩ := mem_filter.mp hx
    obtain ⟨C,hc,xc⟩ : ∃ C ∈ B, x ∈ C ∨ σ.symm x ∈ C := by
      rcases edge with hx | hx
      · obtain ⟨C,hc,h⟩ := mem_biUnion.mp hx
        exact ⟨C,hc,.inl h⟩
      obtain ⟨C,hc,h⟩ := mem_biUnion.mp hx
      exact ⟨C,hc,.inr h⟩
    exact mem_biUnion.mpr ⟨C,mem_inter.mpr
      ⟨mem_candidates.mpr ⟨sub hc,x,xn,xc⟩,hc⟩,mem_filter.mpr ⟨xn,xc⟩⟩
  exact (card_le_card inc).trans ((card_biUnion_le_card_mul _ _ _ small).trans
    (Nat.mul_comm _ _).le)

section Tour

variable [Fintype V]

omit [DecidableEq V] in
theorem tour_even (σ : Equiv.Perm V) (a : V → I) :
    Even a (fun x => a (σ x)) univ := by
  intro i
  symm
  refine card_bij (fun x _ => σ x) ?_ (fun _ _ _ _ eq => σ.injective eq) ?_
  · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  intro y hy
  exact ⟨σ.symm y,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩,
    σ.apply_symm_apply _⟩

omit [DecidableEq I] [DecidableEq V] in
theorem tour_united (a : V → I) (tour : ∀ x y : V, ∃ n : ℕ, (σ ^ n) x = y) :
    United a (fun x => a (σ x)) univ := by
  intro P step x _ y hy
  clear hy
  obtain ⟨n,rfl⟩ := tour x y
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (step _ (mem_univ _))

end Tour

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Root sets in the sparse selection

After removing all roots, one representative is enough for each component
larger than a `1/K` fraction. Consequently, every component without a
selected neighbour can be handled with one less unit of omission budget. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α : Type} [DecidableEq α] {r : α → α → Prop}
  {A R S Q : Finset α} {K j : ℕ}

/-- A component has a neighbour in the specified set. -/
def Near (r : α → α → Prop) (S Q : Finset α) : Prop :=
  ∃ x ∈ S, ∃ y ∈ Q, r x y

/-- First-stage selection of some of the roots. -/
structure RootPlan (r : α → α → Prop) (A R : Finset α) (K : ℕ)
    (S : Finset α) : Prop where
  sub : S ⊆ R
  small : S.card ≤ K
  whole : R.card ≤ K → S = R
  hits : ∀ Q ∈ parts r (A \ R), A.card < K * Q.card → Near r S Q

private theorem large_parts (ne : A.Nonempty) (G : Finset (Finset α))
    (sub : G ⊆ parts r (A \ R)) (big : ∀ Q ∈ G, A.card < K * Q.card) :
    G.card ≤ K := by
  have dis := (parts_disjoint r (A \ R)).subset
    (show (↑G : Set (Finset α)) ⊆ ↑(parts r (A \ R)) from fun _ h => sub h)
  have tot : G.biUnion id ⊆ A := biUnion_subset.mpr fun _ h =>
    (part_subset (sub h)).trans sdiff_subset
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  calc
    G.card * A.card = ∑ _ ∈ G, A.card := by simp
    _ ≤ ∑ Q ∈ G, K * Q.card := sum_le_sum fun Q h => (big Q h).le
    _ = K * (G.biUnion id).card := by rw [← mul_sum,card_biUnion dis]; rfl
    _ ≤ K * A.card := Nat.mul_le_mul_left _ (card_le_card tot)

theorem Linked.rootPlan (conn : Linked r A) (sym : ∀ ⦃x y⦄, r x y → r y x)
    (sub : R ⊆ A) (ne : R.Nonempty) (K : ℕ) :
    ∃ S, RootPlan r A R K S := by
  classical
  by_cases small : R.card ≤ K
  · exact ⟨R,Subset.refl _,small,fun _ => rfl,fun _ h _ => conn.adj_part sym sub ne h⟩
  let G := (parts r (A \ R)).filter fun Q => A.card < K * Q.card
  have gsub : G ⊆ parts r (A \ R) := filter_subset _ _
  have bound : G.card ≤ K :=
    large_parts (ne.mono sub) G gsub (fun _ h => (mem_filter.mp h).2)
  have get : ∀ Q ∈ G, ∃ x ∈ R, ∃ y ∈ Q, r x y :=
    fun _ h => conn.adj_part sym sub ne (gsub h)
  let : Nonempty α := ⟨ne.choose⟩
  choose! f hf hex using get
  refine ⟨G.image f,image_subset_iff.mpr hf,card_image_le.trans bound,
    fun h => (small h).elim,?_⟩
  intro Q hQ hbig
  have h : Q ∈ G := mem_filter.mpr ⟨hQ,hbig⟩
  exact ⟨f Q,mem_image.mpr ⟨Q,h,rfl⟩,hex Q h⟩

open scoped Classical in
/-- Components with a selected neighbour can use the old budget. -/
noncomputable def budget (r : α → α → Prop) (S Q : Finset α) (j : ℕ) : ℕ :=
  if Near r S Q then j else j - 1

open scoped Classical in
/-- Prefer selected roots.  If they are too far away, use any adjacent root. -/
noncomputable def gateway (r : α → α → Prop) (R S Q : Finset α) : Finset α :=
  Q.filter fun y => ∃ x ∈ R, r x y ∧ (Near r S Q → x ∈ S)

theorem mem_gateway {y : α} :
    y ∈ gateway r R S Q ↔ y ∈ Q ∧ ∃ x ∈ R, r x y ∧ (Near r S Q → x ∈ S) := by
  classical
  exact mem_filter

theorem gateway_subset : gateway r R S Q ⊆ Q := fun _ h => (mem_gateway.mp h).1

theorem RootPlan.gate_ne (h : RootPlan r A R K S)
    (conn : Linked r A) (sym : ∀ ⦃x y⦄, r x y → r y x) (sub : R ⊆ A)
    (ne : R.Nonempty) (hQ : Q ∈ parts r (A \ R)) :
    (gateway r R S Q).Nonempty := by
  by_cases near : Near r S Q
  · obtain ⟨x,hx,y,hy,edge⟩ := near
    exact ⟨y,mem_gateway.mpr ⟨hy,x,h.sub hx,edge,fun _ => hx⟩⟩
  obtain ⟨x,hx,y,hy,edge⟩ := conn.adj_part sym sub ne hQ
  exact ⟨y,mem_gateway.mpr ⟨hy,x,hx,edge,fun a => (near a).elim⟩⟩

theorem RootPlan.can_skip (h : RootPlan r A R K S) (sub : R ⊆ A)
    (pos : 0 < K) (size : A.card ≤ K ^ j) (miss : S ≠ R) : 0 < j := by
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,pow_zero] at size
  exact miss (h.whole ((card_le_card sub).trans (size.trans pos)))

theorem RootPlan.part_size (h : RootPlan r A R K S)
    (conn : Linked r A) (sym : ∀ ⦃x y⦄, r x y → r y x) (sub : R ⊆ A)
    (ne : R.Nonempty) (pos : 0 < K) (size : A.card ≤ K ^ j)
    (hQ : Q ∈ parts r (A \ R)) :
    Q.card ≤ K ^ budget r S Q j := by
  classical
  by_cases near : Near r S Q
  · rw [budget,ite_eq_left near]
    exact (card_le_card ((part_subset hQ).trans sdiff_subset)).trans size
  have miss : S ≠ R := fun eq => near (eq.symm ▸
    (show Near r R Q from conn.adj_part sym sub ne hQ))
  have cost := h.can_skip sub pos size miss
  have le : K * Q.card ≤ A.card := le_of_not_gt fun gt => near (h.hits Q hQ gt)
  rw [budget,ite_eq_right near]
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← pow_succ',Nat.sub_add_cancel cost]
  exact le.trans size

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Deterministic selection in the intersection graph

At most `K` selected vertices lie in the root set, at most `2*K` in any
clique.  Each vertex is certified by a connected set meeting the roots with
at most `j` omitted vertices.  This is a path certificate without an
irrelevant choice of the order of its vertices. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α : Type} [DecidableEq α] {r : α → α → Prop}
  {A R S Q T : Finset α} {K j : ℕ}

/-- Connected certificates of small omission cost. -/
structure Pick (r : α → α → Prop) (A R : Finset α) (K j : ℕ) (T : Finset α) : Prop where
  sub : T ⊆ A
  roots : (R ∩ T).card ≤ K
  clique : ∀ W : Finset α, (∀ x ∈ W, ∀ y ∈ W, x ≠ y → r x y) →
    (W ∩ T).card ≤ 2 * K
  reach : ∀ v ∈ A, ∃ D ⊆ A, v ∈ D ∧ Linked r D ∧
    (∃ y ∈ R, y ∈ D) ∧ (D \ T).card ≤ j

/-- The selected part of one component cannot be supplemented by another
component in a clique. A selected root in the clique forces every member in
the component to lie in its recursive root set. -/
private theorem clique_merge (hp : RootPlan r A R K S) (f : Finset α → Finset α)
    (hf : ∀ C ∈ parts r (A \ R),
      Pick r C (gateway r R S C) K (budget r S C j) (f C))
    (W : Finset α) (cl : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → r x y) :
    (W ∩ (S ∪ (parts r (A \ R)).biUnion f)).card ≤ 2 * K := by
  let B := (parts r (A \ R)).biUnion f
  have brest : B ⊆ A \ R := biUnion_subset.mpr fun Q h =>
    (hf Q h).sub.trans (part_subset h)
  rcases (W ∩ B).eq_empty_or_nonempty with z | ⟨x,hx⟩
  · have small : W ∩ (S ∪ B) ⊆ S := by
      intro x hx
      obtain ⟨xw,xs⟩ := mem_inter.mp hx
      exact (mem_union.mp xs).resolve_right fun xb =>
        notMem_empty _ (z ▸ mem_inter.mpr ⟨xw,xb⟩)
    exact (card_le_card small).trans (by have := hp.small; omega)
  obtain ⟨xw,xb⟩ := mem_inter.mp hx
  let C := comp r (A \ R) x
  have hC : C ∈ parts r (A \ R) := part_mem (brest xb)
  have only : W ∩ B ⊆ f C := by
    intro y hy
    obtain ⟨yw,yb⟩ := mem_inter.mp hy
    have yc : y ∈ C := by
      by_cases eq : x = y
      · exact eq ▸ self_comp (brest xb)
      exact (comp_stable r (A \ R) x x (brest xb) y (brest yb) (cl _ xw _ yw eq)).mp
        (self_comp (brest xb))
    obtain ⟨Q,hq,yq⟩ := mem_biUnion.mp yb
    have eq := (part_eq hq ((hf Q hq).sub yq)).trans (part_eq hC yc).symm
    exact eq ▸ yq
  by_cases meet : ∃ z ∈ S, z ∈ W
  · obtain ⟨z,zs,zw⟩ := meet
    have incl : W ∩ (S ∪ B) ⊆ S ∪ (gateway r R S C ∩ f C) := by
      intro y hy
      obtain ⟨yw,ys⟩ := mem_inter.mp hy
      rcases mem_union.mp ys with ys | yb
      · exact mem_union_left _ ys
      have yf := only (mem_inter.mpr ⟨yw,yb⟩)
      have ne : z ≠ y := fun eq => (mem_sdiff.mp (brest yb)).2 (eq ▸ hp.sub zs)
      exact mem_union_right _ (mem_inter.mpr ⟨mem_gateway.mpr
        ⟨(hf C hC).sub yf,z,hp.sub zs,cl z zw y yw ne,fun _ => zs⟩,yf⟩)
    exact (card_le_card incl).trans ((card_union_le _ _).trans (by
      have := hp.small
      have := (hf C hC).roots
      omega))
  have incl : W ∩ (S ∪ B) ⊆ W ∩ f C := by
    intro y hy
    obtain ⟨yw,ys⟩ := mem_inter.mp hy
    have yb : y ∈ B := (mem_union.mp ys).resolve_left fun h => meet ⟨y,h,yw⟩
    exact mem_inter.mpr ⟨yw,only (mem_inter.mpr ⟨yw,yb⟩)⟩
  exact (card_le_card incl).trans ((hf C hC).clique W cl)

private theorem Pick.extend (hp : RootPlan r A R K S)
    (sub : R ⊆ A) (pos : 0 < K) (size : A.card ≤ K ^ j)
    (piece : Q ∈ parts r (A \ R))
    (pick : Pick r Q (gateway r R S Q) K (budget r S Q j) T)
    {B : Finset α} (sB : S ⊆ B) (tB : T ⊆ B) {v : α} (hv : v ∈ Q) :
    ∃ D ⊆ A, v ∈ D ∧ Linked r D ∧ (∃ y ∈ R, y ∈ D) ∧ (D \ B).card ≤ j := by
  classical
  obtain ⟨D,dq,vd,conn,⟨y,yg,yd⟩,cost⟩ := pick.reach v hv
  obtain ⟨_,x,xr,xy,sel⟩ := mem_gateway.mp yg
  have qa := (part_subset piece).trans sdiff_subset
  refine ⟨insert x D,insert_subset (sub xr) (dq.trans qa),mem_insert_of_mem vd,
    conn.attach yd xy,⟨x,xr,mem_insert_self _ _⟩,?_⟩
  by_cases near : Near r S Q
  · rw [budget,ite_eq_left near] at cost
    refine (card_le_card ?_).trans cost
    intro z hz
    obtain ⟨zi,zb⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨(mem_insert.mp zi).resolve_left ?_,fun h => zb (tB h)⟩
    intro eq
    exact zb (eq.symm ▸ sB (sel near))
  have miss : S ≠ R := by
    intro eq
    exact near ⟨x,eq.symm ▸ xr,y,mem_gateway.mp yg |>.1,xy⟩
  have posj := hp.can_skip sub pos size miss
  have incl : insert x D \ B ⊆ insert x (D \ T) := by
    intro z hz
    obtain ⟨zi,zb⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp zi with rfl | zd
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨zd,fun h => zb (tB h)⟩)
  rw [budget,ite_eq_right near] at cost
  exact (card_le_card incl).trans ((card_insert_le _ _).trans (by omega))

theorem Linked.pick (conn : Linked r A) (sym : ∀ ⦃x y⦄, r x y → r y x)
    (sub : R ⊆ A) (ne : R.Nonempty) (pos : 0 < K) (size : A.card ≤ K ^ j) :
    ∃ T, Pick r A R K j T := by
  classical
  induction A using strongInductionOn generalizing R j with
  | _ A ih =>
    obtain ⟨S,hp⟩ := conn.rootPlan sym sub ne K
    have children : ∀ C ∈ parts r (A \ R),
        ∃ T, Pick r C (gateway r R S C) K (budget r S C j) T := by
      intro C hc
      have smaller : C ⊂ A :=
        lt_of_le_of_lt (part_subset hc) (sdiff_ssubset sub ne)
      exact ih C smaller (part_linked hc) gateway_subset
        (hp.gate_ne conn sym sub ne hc) (hp.part_size conn sym sub ne pos size hc)
    choose! f hf using children
    let B := (parts r (A \ R)).biUnion f
    have brest : B ⊆ A \ R := biUnion_subset.mpr fun Q h =>
      (hf Q h).sub.trans (part_subset h)
    refine ⟨S ∪ B,union_subset (hp.sub.trans sub) (brest.trans sdiff_subset),?_,
      clique_merge hp f hf,?_⟩
    · refine (card_le_card ?_).trans hp.small
      intro x hx
      obtain ⟨xr,xs⟩ := mem_inter.mp hx
      exact (mem_union.mp xs).resolve_right fun xb => (mem_sdiff.mp (brest xb)).2 xr
    intro v hv
    by_cases vr : v ∈ R
    · refine ⟨{v},singleton_subset_iff.mpr hv,mem_singleton_self _,
        linked_singleton _ _,⟨v,vr,mem_singleton_self _⟩,?_⟩
      by_cases vs : v ∈ S
      · have h : ({v} : Finset α) ⊆ S ∪ B :=
          singleton_subset_iff.mpr (mem_union_left _ vs)
        rw [sdiff_eq_empty_iff_subset.mpr h,card_empty]
        exact Nat.zero_le _
      have miss : S ≠ R := fun eq => vs (eq.symm ▸ vr)
      exact (card_le_card sdiff_subset).trans (by rw [card_singleton]; exact hp.can_skip sub pos size miss)
    have hx := mem_sdiff.mpr ⟨hv,vr⟩
    have hC := part_mem (r := r) hx
    exact (hf _ hC).extend hp sub pos size hC subset_union_left
      (fun _ hw => mem_union_right _ (mem_biUnion.mpr ⟨_,hC,hw⟩)) (self_comp hx)

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Integer counting for independent sampling

A sample in which each item has probability `1/b` is obtained by marking one
of `b` equally likely colours.  We work with the number of colourings, so no
normalisation or measure-theoretic conventions are needed. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α β : Type} [DecidableEq α] {A D C : Finset α} {b j : ℕ}

open scoped Classical

/-- Number of colourings of `A` whose marked subset is exactly `X`. -/
def weight (b : ℕ) (A X : Finset α) : ℕ := (b - 1) ^ (A \ X).card

/-- Unnormalised probability of an event. -/
noncomputable def mass (b : ℕ) (A : Finset α) (P : Finset α → Prop) : ℕ :=
  ∑ X ∈ A.powerset.filter P, weight b A X

theorem mass_eq (b : ℕ) (A : Finset α) (P : Finset α → Prop) [d : DecidablePred P] :
    mass b A P = ∑ X ∈ A.powerset.filter P, weight b A X := by
  unfold mass
  rw [show (fun X => Classical.propDecidable (P X)) = d by exact Subsingleton.elim _ _]

theorem weight_sum (bpos : 0 < b) (A : Finset α) :
    ∑ X ∈ A.powerset, weight b A X = b ^ A.card := by
  have base : 1 + (b - 1) = b := by omega
  simpa [weight,base] using
    (prod_add (fun _ : α => (1 : ℕ)) (fun _ => b - 1) A).symm

theorem mass_mono {P Q : Finset α → Prop}
    (h : ∀ X ⊆ A, P X → Q X) : mass b A P ≤ mass b A Q := by
  apply sum_le_sum_of_subset
  intro X hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨m,h X (mem_powerset.mp m) e⟩

theorem mass_le_total (bpos : 0 < b) (P : Finset α → Prop) : mass b A P ≤ b ^ A.card := by
  rw [← weight_sum bpos]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem mass_forced (bpos : 0 < b) (sub : D ⊆ A) :
    mass b A (fun X => D ⊆ X) * b ^ D.card = b ^ A.card := by
  have value : mass b A (fun X => D ⊆ X) = ∑ Y ∈ (A \ D).powerset, weight b (A \ D) Y := by
    rw [mass_eq]
    symm
    refine sum_bij' (fun Y _ => D ∪ Y) (fun X _ => X \ D) ?_ ?_ ?_ ?_ ?_
    · intro Y hy
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub
        ((mem_powerset.mp hy).trans sdiff_subset)),subset_union_left⟩
    · intro X hx
      exact mem_powerset.mpr fun _ h =>
        mem_sdiff.mpr ⟨mem_powerset.mp (mem_filter.mp hx).1 (mem_sdiff.mp h).1,
          (mem_sdiff.mp h).2⟩
    · intro Y hy
      ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨.inr h,(mem_sdiff.mp (mem_powerset.mp hy h)).2⟩⟩
    · exact fun _ hx => union_sdiff_of_subset (mem_filter.mp hx).2
    · intro Y _
      have diff : (A \ D) \ Y = A \ (D ∪ Y) := by
        ext x
        simp only [mem_sdiff,mem_union]
        tauto
      rw [weight,weight,diff]
  rw [value,weight_sum bpos,← pow_add,card_sdiff_add_card_eq_card sub]

theorem mass_sum (b : ℕ) (A : Finset α) (F : Finset β)
    (P : β → Finset α → Prop) [∀ X, DecidablePred fun i => P i X] :
    ∑ i ∈ F, mass b A (P i) =
      ∑ X ∈ A.powerset, weight b A X * (F.filter fun i => P i X).card := by
  unfold mass
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  calc
    _ = ∑ _i ∈ F.filter (fun i => P i X), weight b A X := by
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : P i X <;> simp [h]
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem mass_union (b : ℕ) (A : Finset α) (F : Finset β)
    (P : β → Finset α → Prop) :
    mass b A (fun X => ∃ i ∈ F, P i X) ≤ ∑ i ∈ F, mass b A (P i) := by
  rw [mass_sum]
  unfold mass
  rw [sum_filter]
  refine sum_le_sum fun X _ => ?_
  split
  next h =>
    obtain ⟨i,hi,ok⟩ := h
    exact Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ok⟩⟩)
  next => exact Nat.zero_le _

/-- Exact factorial moment of the number of sampled items from a test set. -/
theorem mass_choose (bpos : 0 < b) (sub : C ⊆ A) (j : ℕ) :
    (∑ X ∈ A.powerset, weight b A X * (C ∩ X).card.choose j) * b ^ j =
      C.card.choose j * b ^ A.card := by
  let F := powersetCard j C
  let P : Finset α → Finset α → Prop := fun D X => D ⊆ X
  have filt : ∀ X : Finset α,
      (F.filter fun D => P D X) = powersetCard j (C ∩ X) := by
    intro X
    ext D
    simp only [F,P,mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  have eq := mass_sum b A F P
  simp only [filt,card_powersetCard] at eq
  rw [← eq,sum_mul]
  have hF : F.card = C.card.choose j := card_powersetCard _ _
  rw [← hF]
  refine sum_const_nat fun D hd => ?_
  obtain ⟨dc,dj⟩ := mem_powersetCard.mp hd
  exact dj ▸ mass_forced bpos (dc.trans sub)

/-- A counting tail bound, with the ratio comparison supplied separately. -/
theorem mass_tail {H L : ℕ} (bpos : 0 < b) (sub : C ⊆ A)
    (hj : j ≤ H) (ratio : C.card.choose j * L ≤ H.choose j * b ^ j) :
    mass b A (fun X => H ≤ (C ∩ X).card) * L ≤ b ^ A.card := by
  let F := A.powerset.filter (fun X => H ≤ (C ∩ X).card)
  have mk : mass b A (fun X => H ≤ (C ∩ X).card) * H.choose j ≤
      ∑ X ∈ A.powerset, weight b A X * (C ∩ X).card.choose j := by
    rw [mass_eq]
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset (f := fun X =>
      weight b A X * (C ∩ X).card.choose j) (show F ⊆ A.powerset from filter_subset _ _))
    exact sum_le_sum fun X hx => Nat.mul_le_mul_left _ (Nat.choose_le_choose j (mem_filter.mp hx).2)
  let M := mass b A (fun X => H ≤ (C ∩ X).card)
  have pos : 0 < H.choose j * b ^ j :=
    Nat.mul_pos (Nat.choose_pos hj) (pow_pos bpos _)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    M * L * (H.choose j * b ^ j) = (M * H.choose j * b ^ j) * L := by ring
    _ ≤ ((∑ X ∈ A.powerset, weight b A X * (C ∩ X).card.choose j) * b ^ j) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mk)
    _ = b ^ A.card * (C.card.choose j * L) := by rw [mass_choose bpos sub]; ring
    _ ≤ b ^ A.card * (H.choose j * b ^ j) := Nat.mul_le_mul_left _ ratio

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Simultaneous coverage with no overloaded test

Assign zero credit to all samples violating a test. Each block still has at
least half its guaranteed mean contribution. Maximising the resulting credit
gives the desired simultaneous conclusion. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α β : Type} [DecidableEq α] {A D : Finset α} {b j L : ℕ}

open scoped Classical

theorem forced_lower (bpos : 0 < b) {P : Finset α → Prop} (sub : D ⊆ A)
    (size : D.card ≤ j) (sure : ∀ X ⊆ A, D ⊆ X → P X) :
    b ^ A.card ≤ b ^ j * mass b A P := by
  calc
    b ^ A.card = b ^ D.card * mass b A (fun X => D ⊆ X) := by
      rw [mul_comm,mass_forced bpos sub]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right bpos size) (mass_mono sure)

theorem combine_rare {U : Type} [Fintype U] (T : U → Finset α → Prop)
    (hL : 0 < L) (small : ∀ u, mass b A (T u) * L ≤ b ^ A.card)
    (budget : 2 * b ^ j * Fintype.card U ≤ L) :
    (2 * b ^ j) * mass b A (fun X => ∃ u, T u X) ≤ b ^ A.card := by
  have ub : mass b A (fun X => ∃ u, T u X) ≤ ∑ u, mass b A (T u) := by
    simpa using mass_union b A univ T
  apply Nat.le_of_mul_le_mul_right _ hL
  calc
    _ ≤ 2 * b ^ j * (∑ u, mass b A (T u)) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ub)
    _ = 2 * b ^ j * ∑ u, mass b A (T u) * L := by rw [mul_assoc,sum_mul]
    _ ≤ 2 * b ^ j * ∑ _ : U, b ^ A.card := Nat.mul_le_mul_left _ (sum_le_sum fun u _ => small u)
    _ = (2 * b ^ j * Fintype.card U) * b ^ A.card := by
      rw [sum_const,smul_eq_mul,card_univ,← mul_assoc]
    _ ≤ b ^ A.card * L := by
      rw [mul_comm (b ^ A.card)]
      exact Nat.mul_le_mul_right _ budget

private theorem discard_rare {P Bad : Finset α → Prop}
    (good : b ^ A.card ≤ b ^ j * mass b A P)
    (rare : 2 * b ^ j * mass b A Bad ≤ b ^ A.card) :
    b ^ A.card ≤ 2 * b ^ j * mass b A (fun X => P X ∧ ¬Bad X) := by
  have split : mass b A P ≤ mass b A (fun X => P X ∧ ¬Bad X) + mass b A Bad := by
    unfold mass
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    by_cases p : P X <;> by_cases q : Bad X <;> simp [p,q]
  have twice : 2 * b ^ A.card ≤ 2 * b ^ j *
      (mass b A (fun X => P X ∧ ¬Bad X) + mass b A Bad) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (good.trans (Nat.mul_le_mul_left _ split))
  rw [mul_add] at twice
  omega

variable [Fintype β] [DecidableEq β]

private theorem mass_max (bpos : 0 < b) (credit : Finset α → Finset β)
    {k : ℕ} (bound : ∀ i, b ^ A.card ≤ k * mass b A (fun X => i ∈ credit X)) :
    ∃ X ⊆ A, Fintype.card β ≤ k * (credit X).card := by
  obtain ⟨X,hx,best⟩ := exists_max_image A.powerset (fun Y => (credit Y).card)
    ⟨A,mem_powerset.mpr (Subset.refl _)⟩
  refine ⟨X,mem_powerset.mp hx,?_⟩
  have eq : ∑ i, mass b A (fun Y => i ∈ credit Y) =
      ∑ Y ∈ A.powerset, weight b A Y * (credit Y).card := by
    rw [mass_sum b A univ (fun i Y => i ∈ credit Y)]
    exact sum_congr rfl fun Y _ => by rw [show (univ.filter fun i => i ∈ credit Y) =
      credit Y by ext i; simp]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos bpos A.card)
  calc
    Fintype.card β * b ^ A.card = ∑ _ : β, b ^ A.card := by simp
    _ ≤ ∑ i, k * mass b A (fun Y => i ∈ credit Y) := sum_le_sum fun i _ => bound i
    _ = k * ∑ Y ∈ A.powerset, weight b A Y * (credit Y).card := by rw [← mul_sum,eq]
    _ ≤ k * ∑ Y ∈ A.powerset, weight b A Y * (credit X).card := by
      exact Nat.mul_le_mul_left _ (sum_le_sum fun Y hy => Nat.mul_le_mul_left _ (best Y hy))
    _ = k * (credit X).card * b ^ A.card := by rw [← sum_mul,weight_sum bpos]; ring

theorem mass_clean_cover (bpos : 0 < b) (positive : 0 < Fintype.card β)
    (covered : Finset α → Finset β) (Bad : Finset α → Prop)
    (hit : ∀ v, b ^ A.card ≤ b ^ j * mass b A (fun X => v ∈ covered X))
    (rare : 2 * b ^ j * mass b A Bad ≤ b ^ A.card) :
    ∃ X ⊆ A, ¬Bad X ∧ Fintype.card β ≤ 2 * b ^ j * (covered X).card := by
  let credit : Finset α → Finset β := fun X => if Bad X then ∅ else covered X
  have enough : ∀ i, b ^ A.card ≤ 2 * b ^ j * mass b A (fun X => i ∈ credit X) := by
    intro i
    refine (discard_rare (hit i) rare).trans (Nat.mul_le_mul_left _ (mass_mono ?_))
    intro Y _ h
    rw [show credit Y = covered Y from ite_eq_right h.2]
    exact h.1
  obtain ⟨X,hx,top⟩ := mass_max bpos credit enough
  have ok : ¬Bad X := by
    intro h
    rw [show credit X = ∅ from ite_eq_left h,card_empty,mul_zero] at top
    exact Nat.not_le.mpr positive top
  rw [show credit X = covered X from ite_eq_right ok] at top
  exact ⟨X,hx,ok,top⟩

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Numerical bounds for the sampling step

Retain each unforced cycle with probability `1/t^8`. The factorial moment
of order `J^2` gives a tail bound of `1/t^(3*J^2)`. All inequalities hold
already at the displayed finite threshold. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α : Type} [DecidableEq α] {A C : Finset α} {J t : ℕ}

/-- This many extra cycles is within the terminal budget. -/
def quota (J t : ℕ) : ℕ := t ^ (2 * J) / t ^ 4 / 4

private theorem layer (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) :
    8 * t ^ J ≤ t ^ (2 * J) / t ^ 4 := by
  have pos : 0 < t := by omega
  apply (Nat.le_div_iff_mul_le (pow_pos pos 4)).mpr
  calc
    8 * t ^ J * t ^ 4 ≤ t * t ^ J * t ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = t ^ (J+1+4) := by rw [pow_add,pow_succ' t J]
    _ ≤ t ^ (2 * J) := Nat.pow_le_pow_right pos (by omega)

theorem terminal_budget (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) :
    2 * (2 * t ^ J + quota J t) ≤ t ^ (2 * J) / t ^ 4 := by
  have := layer hJ ht
  unfold quota
  omega

private theorem room (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) :
    J ^ 2 ≤ quota J t ∧
    8 * (quota J t + 1 - J ^ 2) ≥ t ^ (2 * J) / t ^ 4 := by
  have pos : 0 < t := by omega
  have low : J ^ 2 ≤ t ^ J := calc
    J ^ 2 ≤ t ^ 1 := by rw [pow_one]; omega
    _ ≤ t ^ J := Nat.pow_le_pow_right pos (by omega)
  have := layer hJ ht
  unfold quota
  omega

private theorem scale_bound (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) :
    2 * t ^ (2 * J) * t ^ 3 ≤ (quota J t + 1 - J ^ 2) * t ^ 8 := by
  have pos : 0 < t := by omega
  have large : 2 * (t ^ (2 * J) / t ^ 4) ≤ (quota J t + 1 - J ^ 2) * t := by
    have := (room hJ ht).2
    calc
      _ ≤ (quota J t + 1 - J ^ 2) * 16 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have eq : (t ^ (2 * J) / t ^ 4) * t ^ 4 = t ^ (2 * J) :=
    Nat.div_mul_cancel (pow_dvd_pow t (by omega))
  calc
    _ = 2 * (t ^ (2 * J) / t ^ 4) * t ^ 7 := by
      rw [show t ^ 7 = t ^ 4 * t ^ 3 from pow_add _ 4 3]
      rw [← mul_assoc,mul_assoc 2 (t ^ (2 * J) / t ^ 4) (t ^ 4),eq]
    _ ≤ (quota J t + 1 - J ^ 2) * t * t ^ 7 := Nat.mul_le_mul_right _ large
    _ = _ := by rw [mul_assoc,← pow_succ']

private theorem binomial_ratio {N H j x y : ℕ}
    (base : N * x ≤ (H + 1 - j) * y) :
    N.choose j * x ^ j ≤ H.choose j * y ^ j := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos j)
  rw [← mul_assoc,← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    N.descFactorial j * x ^ j ≤ N ^ j * x ^ j :=
      Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N j)
    _ = (N * x) ^ j := (mul_pow N x j).symm
    _ ≤ ((H + 1 - j) * y) ^ j := Nat.pow_le_pow_left base _
    _ = (H + 1 - j) ^ j * y ^ j := mul_pow _ _ _
    _ ≤ H.descFactorial j * y ^ j := Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial H j)

theorem sampled_tail (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) (sub : C ⊆ A)
    (size : C.card ≤ 2 * t ^ (2 * J)) :
    mass (t ^ 8) A (fun X => quota J t ≤ (C ∩ X).card) * t ^ (3 * J ^ 2) ≤
      (t ^ 8) ^ A.card := by
  have pos : 0 < t := by omega
  apply mass_tail (pow_pos pos _) sub (room hJ ht).1
  rw [pow_mul]
  exact binomial_ratio ((Nat.mul_le_mul_right _ size).trans (scale_bound hJ ht))

theorem union_scale (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t)
    {n : ℕ} (size : n ≤ t ^ (J ^ 2)) :
    2 * (t ^ 8) ^ J * n ≤ t ^ (3 * J ^ 2) := by
  have pos : 0 < t := by omega
  have small : 8 * J ≤ J ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have jp : 0 < J ^ 2 := pow_pos (by omega) _
  calc
    _ ≤ t * (t ^ 8) ^ J * t ^ (J ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) size
    _ = t ^ (8 * J + 1 + J ^ 2) := by
      rw [pow_add,pow_succ' t (8 * J),pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)

end LargeTransversals.Upper.Rail.Choice

end
