module

public import LPTLCT.Upper.Intersection
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

section

/-!
# Transversal costs

The ground set is finite. A family containing the empty set has no transversal.
We record its cost as the number of available vertices plus one. This convention
makes monotonicity valid for arbitrary families and never occurs for the cost of
members meeting a specified set.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

/-- The two members may coincide, so each member is nonempty. -/
def Intersecting (F : Set (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

/-- Restrict to members avoiding a vertex set. -/
def avoiding (F : Set (Finset V)) (S : Finset V) : Set (Finset V) :=
  {A | A ∈ F ∧ Disjoint A S}

/-- Restrict to members meeting a vertex set. -/
def touching (F : Set (Finset V)) (Y : Finset V) : Set (Finset V) :=
  {A | A ∈ F ∧ ¬ Disjoint A Y}

variable {F F' : Set (Finset V)} {S T X Y Z A : Finset V}

@[simp] theorem mem_avoiding : A ∈ avoiding F S ↔ A ∈ F ∧ Disjoint A S := Iff.rfl
@[simp] theorem mem_touching : A ∈ touching F Y ↔ A ∈ F ∧ ¬ Disjoint A Y := Iff.rfl

@[simp] theorem avoiding_empty (F : Set (Finset V)) : avoiding F ∅ = F := by
  ext
  simp

@[simp] theorem touching_empty (F : Set (Finset V)) : touching F ∅ = ∅ := by
  ext
  simp

@[simp] theorem empty_notMem_touching (F : Set (Finset V)) (Y : Finset V) :
    ∅ ∉ touching F Y := by simp

theorem avoiding_subset (F : Set (Finset V)) (S : Finset V) : avoiding F S ⊆ F :=
  fun _ h => h.1

theorem touching_subset (F : Set (Finset V)) (Y : Finset V) : touching F Y ⊆ F :=
  fun _ h => h.1

theorem Intersecting.mono (i : Intersecting F) (s : F' ⊆ F) : Intersecting F' :=
  fun A hA B hB => i A (s hA) B (s hB)

theorem Intersecting.avoiding (i : Intersecting F) (S : Finset V) :
    Intersecting (avoiding F S) := i.mono (avoiding_subset _ _)

theorem Intersecting.nonempty (i : Intersecting F) (a : A ∈ F) : A.Nonempty := by
  obtain ⟨v,hv,_⟩ := not_disjoint_iff.mp (i A a A a)
  exact ⟨v,hv⟩

theorem Intersecting.empty_notMem (i : Intersecting F) : ∅ ∉ F := by
  intro h
  exact not_nonempty_empty (i.nonempty h)

variable [DecidableEq V]

/-- Connectedness of a set viewed in an ambient graph. -/
def ConnectedOn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ p : G.Walk x y, p.support.toFinset ⊆ A

theorem ConnectedOn.path {G : SimpleGraph V} (c : ConnectedOn G A) {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset ⊆ A := by
  obtain ⟨p,hp⟩ := c x hx y hy
  refine ⟨p.bypass,p.bypass_isPath,?_⟩
  exact fun _ hv => hp (List.mem_toFinset.mpr (p.support_bypass_subset_support (List.mem_toFinset.mp hv)))

theorem hits_iff : Hits 1 F X ↔ ∀ A ∈ F, ¬ Disjoint A X := by
  constructor
  · intro hh A hA h
    have := hh A hA
    rw [disjoint_iff_inter_eq_empty.mp h.symm, card_empty] at this
    omega
  · intro hh A hA
    obtain ⟨v,ha,hx⟩ := not_disjoint_iff.mp (hh A hA)
    exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hx,ha⟩⟩

theorem Intersecting.hits (i : Intersecting F) (hA : A ∈ F) : Hits 1 F A :=
  hits_iff.mpr (fun B hB => i B hB A hA)

theorem touching_eq_of_hits (hit : Hits 1 F X) : touching F X = F :=
  Set.Subset.antisymm (touching_subset _ _) fun A ha => ⟨ha,hits_iff.mp hit A ha⟩

theorem avoiding_avoiding (F : Set (Finset V)) (S T : Finset V) :
    avoiding (avoiding F S) T = avoiding F (S ∪ T) := by
  ext
  simp only [mem_avoiding,disjoint_union_right,and_assoc]

section
variable [Fintype V]

theorem τ_bound_exists (F : Set (Finset V)) :
    ∃ n : ℕ, n = Fintype.card V + 1 ∨ ∃ X, Hits 1 F X ∧ X.card = n :=
  ⟨_,Or.inl rfl⟩

open scoped Classical in
/-- The transversal number, with the impossible value represented by a sentinel. -/
noncomputable def τ (F : Set (Finset V)) : ℕ := Nat.find (τ_bound_exists F)

theorem τ_spec (F : Set (Finset V)) :
    τ F = Fintype.card V + 1 ∨ ∃ X, Hits 1 F X ∧ X.card = τ F := by
  classical
  exact Nat.find_spec (τ_bound_exists F)

theorem τ_le_sentinel (F : Set (Finset V)) : τ F ≤ Fintype.card V + 1 := by
  classical
  exact Nat.find_min' (τ_bound_exists F) (Or.inl rfl)

theorem τ_le (hit : Hits 1 F X) : τ F ≤ X.card := by
  classical
  exact Nat.find_min' (τ_bound_exists F) (Or.inr ⟨_,hit,rfl⟩)

theorem τ_mono (s : F ⊆ F') : τ F ≤ τ F' := by
  rcases τ_spec F' with e | ⟨X,hX,h⟩
  · exact e.symm ▸ τ_le_sentinel F
  · rw [← h]
    exact τ_le (fun Q hQ => hX Q (s hQ))

theorem τ_le_univ (hne : ∅ ∉ F) : τ F ≤ Fintype.card V := by
  have hit : Hits 1 F univ := by
    apply hits_iff.mpr
    intro A hA
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show A ≠ ∅ by rintro rfl; exact hne hA)
    exact not_disjoint_iff.mpr ⟨v,hv,mem_univ _⟩
  simpa using τ_le hit

theorem τ_minimum (hne : ∅ ∉ F) : ∃ X, Minimum 1 (τ F) F X := by
  rcases τ_spec F with e | ⟨X,hX,h⟩
  · have := τ_le_univ hne
    omega
  · exact ⟨X,hX,h,fun _ hit => τ_le hit⟩

theorem τ_eq_of_empty_mem (he : ∅ ∈ F) : τ F = Fintype.card V + 1 := by
  rcases τ_spec F with e | ⟨X,hX,_⟩
  · exact e
  · exact False.elim (hits_iff.mp hX ∅ he (by simp))

@[simp] theorem τ_empty : τ (∅ : Set (Finset V)) = 0 := by
  have hi : Hits 1 (∅ : Set (Finset V)) ∅ := fun _ h => False.elim h
  exact Nat.eq_zero_of_le_zero (τ_le hi)

theorem τ_union_le (F F' : Set (Finset V)) : τ (F ∪ F') ≤ τ F + τ F' := by
  rcases τ_spec F with e | ⟨X,hX,ex⟩
  · have := τ_le_sentinel (F ∪ F')
    omega
  rcases τ_spec F' with e | ⟨Y,hY,ey⟩
  · have := τ_le_sentinel (F ∪ F')
    omega
  have hit : Hits 1 (F ∪ F') (X ∪ Y) := by
    apply hits_iff.mpr
    intro A hA hd
    exact hA.elim (fun h => hits_iff.mp hX A h (disjoint_union_right.mp hd).1)
      (fun h => hits_iff.mp hY A h (disjoint_union_right.mp hd).2)
  rw [← ex, ← ey]
  exact (τ_le hit).trans (card_union_le X Y)

/-- A set smaller than the transversal number misses a member. -/
theorem exists_missed (small : X.card < τ F) : ∃ A ∈ F, Disjoint A X := by
  by_contra! no
  exact small.not_ge (τ_le (hits_iff.mpr no))

/-- The local cost of the members meeting Y after removing members hitting S. -/
noncomputable def h (F : Set (Finset V)) (S Y : Finset V) : ℕ :=
  τ (touching (avoiding F S) Y)

theorem h_mono (F : Set (Finset V)) (S : Finset V) (sub : Y ⊆ Z) : h F S Y ≤ h F S Z :=
  τ_mono fun _ ha => ⟨ha.1,fun hd => ha.2 (Disjoint.mono_right sub hd)⟩

theorem h_anti (F : Set (Finset V)) (Y : Finset V) (sub : S ⊆ T) : h F T Y ≤ h F S Y :=
  τ_mono fun _ ha => ⟨⟨ha.1.1,Disjoint.mono_right sub ha.1.2⟩,ha.2⟩

theorem h_mono_family (sub : F ⊆ F') (S Y : Finset V) : h F S Y ≤ h F' S Y :=
  τ_mono fun _ ha => ⟨⟨sub ha.1.1,ha.1.2⟩,ha.2⟩

theorem h_le_card (F : Set (Finset V)) (S Y : Finset V) : h F S Y ≤ Y.card :=
  τ_le (hits_iff.mpr (fun _ ha => ha.2))

theorem h_le_τ_avoiding (F : Set (Finset V)) (S Y : Finset V) :
    h F S Y ≤ τ (avoiding F S) := τ_mono (touching_subset _ _)

theorem h_le_τ (F : Set (Finset V)) (S Y : Finset V) : h F S Y ≤ τ F :=
  (h_le_τ_avoiding F S Y).trans (τ_mono (avoiding_subset _ _))

@[simp] theorem h_empty (F : Set (Finset V)) (S : Finset V) : h F S ∅ = 0 := by
  simp [h]

theorem h_avoiding (F : Set (Finset V)) (S T Y : Finset V) :
    h (avoiding F S) T Y = h F (S ∪ T) Y := by rw [h,h,avoiding_avoiding]

theorem h_of_hits (hit : Hits 1 F X) (S : Finset V) :
    h F S X = τ (avoiding F S) := by
  exact congrArg τ (touching_eq_of_hits (F := avoiding F S) (fun _ h => hit _ h.1))

theorem Intersecting.h_eq (i : Intersecting F) (hA : A ∈ F) : h F ∅ A = τ F := by
  rw [h_of_hits (i.hits hA),avoiding_empty]

theorem h_split (F : Set (Finset V)) (S X Y : Finset V) :
    h F S (X ∪ Y) ≤ h F S X + h F (S ∪ X) Y := by
  refine le_trans (τ_mono ?_) (τ_union_le _ _)
  intro A ha
  by_cases hx : Disjoint A X
  · exact Or.inr ⟨⟨ha.1.1,disjoint_union_right.mpr ⟨ha.1.2,hx⟩⟩,
      fun hy => ha.2 (disjoint_union_right.mpr ⟨hx,hy⟩)⟩
  · exact Or.inl ⟨ha.1,hx⟩

theorem h_union_le (F : Set (Finset V)) (S X Y : Finset V) :
    h F S (X ∪ Y) ≤ h F S X + h F S Y :=
  (h_split F S X Y).trans (Nat.add_le_add_left (h_anti F Y subset_union_left) _)

theorem h_delete (F : Set (Finset V)) (S X Y : Finset V) :
    h F S Y ≤ h F S X + h F (S ∪ X) Y :=
  (h_mono F S subset_union_right).trans (h_split F S X Y)

theorem τ_split (F : Set (Finset V)) (S X : Finset V) :
    τ (avoiding F S) ≤ h F S X + τ (avoiding F (S ∪ X)) := by
  refine le_trans (τ_mono ?_) (τ_union_le _ _)
  intro A ha
  by_cases hx : Disjoint A X
  · exact Or.inr ⟨ha.1,disjoint_union_right.mpr ⟨ha.2,hx⟩⟩
  · exact Or.inl ⟨ha,hx⟩

theorem τ_le_h_add (F : Set (Finset V)) (S : Finset V) :
    τ F ≤ h F ∅ S + τ (avoiding F S) := by
  simpa only [avoiding_empty,empty_union] using τ_split F ∅ S

theorem τ_avoiding_ge (F : Set (Finset V)) (S : Finset V) :
    τ F - h F ∅ S ≤ τ (avoiding F S) := Nat.sub_le_iff_le_add'.mpr (τ_le_h_add F S)

theorem h_insert_le (F : Set (Finset V)) (S X : Finset V) (v : V) :
    h F S (insert v X) ≤ h F S X + 1 := by
  have hi := h_le_card F S {v}
  rw [card_singleton] at hi
  rw [← union_singleton]
  exact (h_union_le F S X {v}).trans (Nat.add_le_add_left hi _)

theorem exists_missed_of_h_lt (small : h F ∅ X < τ F) :
    ∃ A ∈ F, Disjoint A X := by
  by_contra! no
  rw [h_of_hits (hits_iff.mpr no),avoiding_empty] at small
  exact Nat.lt_irrefl _ small

theorem exists_touching_of_lt (small : X.card < h F S Y) :
    ∃ A ∈ F, Disjoint A S ∧ ¬ Disjoint A Y ∧ Disjoint A X := by
  obtain ⟨A,⟨⟨hf,hs⟩,hy⟩,hx⟩ := exists_missed small
  exact ⟨A,hf,hs,hy,hx⟩

theorem exists_touching_of_pos (pos : 0 < h F S Y) :
    ∃ A ∈ F, Disjoint A S ∧ ¬ Disjoint A Y := by
  obtain ⟨A,hf,hs,hy,_⟩ := exists_touching_of_lt (X := ∅) pos
  exact ⟨A,hf,hs,hy⟩

end
end LargeTransversals.Upper

end

section

/-!
# Connected supports, marks and separation

A mark is recorded through the minimum size of a separator to a fixed set.
This formulation allows the underlying subgraph to change while keeping the
paths certifying the surviving marks.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable {G : SimpleGraph V} {x y z : V} {F : Set (Finset V)}
  {A B T S X Y Z : Finset V} {k m σ : ℕ}

section Connected
variable [DecidableEq V]

theorem ConnectedOn.of_root (x : V) (c : ∀ y ∈ A, ∃ p : G.Walk x y, p.support.toFinset ⊆ A) :
    ConnectedOn G A := by
  intro u hu v hv
  obtain ⟨p,hp⟩ := c u hu
  obtain ⟨q,hq⟩ := c v hv
  refine ⟨p.reverse.append q,?_⟩
  rw [vertices_append,vertices_reverse]
  exact union_subset hp hq

theorem walk_connectedOn (p : G.Walk x y) : ConnectedOn G p.support.toFinset := by
  apply ConnectedOn.of_root x
  intro v hv
  refine ⟨p.takeUntil v (List.mem_toFinset.mp hv),fun u hu => ?_⟩
  exact List.mem_toFinset.mpr
    (p.support_takeUntil_subset_support (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hu))

theorem Deficit.connectedOn (d : Deficit G A σ) : ConnectedOn G A := by
  obtain ⟨_,_,p,_,rfl⟩ := d.openPath
  exact walk_connectedOn p

theorem ConnectedOn.single (G : SimpleGraph V) (x : V) : ConnectedOn G {x} := by
  simpa using walk_connectedOn (G := G) (Walk.nil : G.Walk x x)

theorem ConnectedOn.join (ca : ConnectedOn G A) (cb : ConnectedOn G B)
    (ha : x ∈ A) (hb : y ∈ B) (p : G.Walk x y) (hp : p.support.toFinset ⊆ A ∪ B) :
    ConnectedOn G (A ∪ B) := by
  apply ConnectedOn.of_root x
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨q,hq⟩ := ca x ha v h
    exact ⟨q,hq.trans subset_union_left⟩
  · obtain ⟨q,hq⟩ := cb y hb v h
    refine ⟨p.append q,?_⟩
    rw [vertices_append]
    exact union_subset hp (hq.trans subset_union_right)

theorem ConnectedOn.union (ca : ConnectedOn G A) (cb : ConnectedOn G B)
    (touch : ¬ Disjoint A B) : ConnectedOn G (A ∪ B) := by
  obtain ⟨v,ha,hb⟩ := not_disjoint_iff.mp touch
  exact ca.join cb ha hb .nil (by simp [ha])

theorem ConnectedOn.adj (ca : ConnectedOn G A) (cb : ConnectedOn G B)
    (ha : x ∈ A) (hb : y ∈ B) (e : G.Adj x y) : ConnectedOn G (A ∪ B) :=
  ca.join cb ha hb (.cons e .nil) (by
    simp only [Walk.support_cons,Walk.support_nil,List.toFinset_cons,List.toFinset_nil]
    exact insert_subset (mem_union_left _ ha)
      (insert_subset (mem_union_right _ hb) (empty_subset _)))

end Connected

section Separators
variable [DecidableEq V] [Fintype V]

/-- A separator smaller than both costs misses an intersecting pair, whose
connected union yields a walk bypassing the separator. -/
theorem Intersecting.separator_avoiding (i : Intersecting F)
    (c : ∀ A ∈ F, ConnectedOn G A)
    (sep : Separator G Y Z (S ∪ T)) : min (h F S Y) (h F S Z) ≤ T.card := by
  by_contra! lt
  obtain ⟨A,fa,sa,ya,ta⟩ := exists_touching_of_lt (lt_min_iff.mp lt).1
  obtain ⟨B,fb,sb,zb,tb⟩ := exists_touching_of_lt (lt_min_iff.mp lt).2
  obtain ⟨u,ua,uy⟩ := not_disjoint_iff.mp ya
  obtain ⟨v,vb,vz⟩ := not_disjoint_iff.mp zb
  have conn := (c A fa).union (c B fb) (i A fa B fb)
  obtain ⟨p,hp⟩ := conn u (mem_union_left _ ua) v (mem_union_right _ vb)
  obtain ⟨w,hw,hwp⟩ := sep uy vz p
  have dis : Disjoint (A ∪ B) (S ∪ T) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨sa,ta⟩,disjoint_union_right.mpr ⟨sb,tb⟩⟩
  exact disjoint_left.mp dis (hp (List.mem_toFinset.mpr hwp)) hw

theorem Intersecting.separator (i : Intersecting F)
    (c : ∀ A ∈ F, ConnectedOn G A)
    (sep : Separator G Y Z T) : min (h F ∅ Y) (h F ∅ Z) ≤ T.card :=
  i.separator_avoiding c (by simpa only [empty_union] using sep)

omit [Fintype V] in
/-- Every member reaches the union of the surviving members. -/
theorem Intersecting.join_survivors (i : Intersecting F)
    (c : ∀ A ∈ F, ConnectedOn G A) (fa : A ∈ F) (fb : B ∈ F)
    (sa : Disjoint A S) (sb : Disjoint B S)
    (hx : x ∈ A) (hy : y ∈ B) :
    ∃ p : G.Walk x y, Disjoint p.support.toFinset S := by
  have conn := (c _ fa).union (c _ fb) (i _ fa _ fb)
  obtain ⟨p,hp⟩ := conn x (mem_union_left _ hx) y (mem_union_right _ hy)
  exact ⟨p,Disjoint.mono_left hp (disjoint_union_left.mpr ⟨sa,sb⟩)⟩

end Separators

/-- At least m marks on H with target set X. -/
def Marked (G : SimpleGraph V) (H X : Finset V) (m : ℕ) : Prop :=
  ∀ T, Separator G H X T → m ≤ T.card

theorem Marked.weaken (a : Marked G Y X m) (sm : k ≤ m) :
    Marked G Y X k := fun T sep => sm.trans (a T sep)

theorem Marked.mono (a : Marked G Y X m) (sub : Y ⊆ Z) : Marked G Z X m :=
  fun T sep => a T (fun _ _ hu hv => sep (sub hu) hv)

variable [DecidableEq V]

theorem Linkage.marked (l : Linkage G Y X m) : Marked G Y X m :=
  fun _ s => l.le_separator s

theorem Marked.transfer (a : Marked G Y X m) (sub : Y ⊆ Z ∪ T) :
    Marked G Z X (m - T.card) := by
  intro U sep
  have bound : m ≤ (U ∪ T).card := by
    apply a
    intro x y hx hy p
    rcases mem_union.mp (sub hx) with hz | ht
    · obtain ⟨v,hv,hvp⟩ := sep hz hy p
      exact ⟨v,mem_union_left _ hv,hvp⟩
    · exact ⟨x,mem_union_right _ ht,p.start_mem_support⟩
  exact Nat.sub_le_iff_le_add.mpr (bound.trans (card_union_le _ _))

theorem Marked.erase (a : Marked G Y X m) (T : Finset V) :
    Marked G (Y \ T) X (m - T.card) := by
  apply a.transfer
  intro v hv
  by_cases ht : v ∈ T
  · exact mem_union_right _ ht
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,ht⟩)

variable [Fintype V]

theorem Intersecting.marked (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (hit : Hits 1 F X) (Y : Finset V) : Marked G Y X (h F ∅ Y) := by
  intro T sep
  have := i.separator c sep
  rw [h_of_hits hit,avoiding_empty,min_eq_left (h_le_τ _ _ _)] at this
  exact this

open scoped Classical in
/-- A minimum transversal has few vertices outside the surviving component. -/
theorem minimum_outside (mX : Minimum 1 (τ F) F X) (S : Finset V) :
    (X.filter fun v => ¬ ∃ A ∈ F, Disjoint A S ∧ v ∈ A).card ≤ S.card := by
  classical
  let W := X.filter fun v => ∃ A ∈ F, Disjoint A S ∧ v ∈ A
  have hit : Hits 1 F (S ∪ W) := by
    apply hits_iff.mpr
    intro A ha dis
    obtain ⟨v,hv,hx⟩ := not_disjoint_iff.mp (hits_iff.mp mX.1 A ha)
    have hw : v ∈ W := mem_filter.mpr ⟨hx,A,ha,(disjoint_union_right.mp dis).1,hv⟩
    exact disjoint_left.mp dis hv (mem_union_right _ hw)
  have bound := (τ_le hit).trans (card_union_le S W)
  have count := card_filter_add_card_filter_not (s := X)
    (fun v => ∃ A ∈ F, Disjoint A S ∧ v ∈ A)
  change W.card + _ = _ at count
  have eq := mX.2.1
  omega

/-- Every separator from a marked set to a member has order at least half
the number of marks. -/
theorem Marked.member_separator (a : Marked G Y X m)
    (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (mX : Minimum 1 (τ F) F X) (fa : A ∈ F)
    (sep : Separator G Y A S) : m ≤ 2 * S.card := by
  classical
  let T := X.filter fun v => ¬ ∃ B ∈ F, Disjoint B S ∧ v ∈ B
  have small : T.card ≤ S.card := minimum_outside mX S
  have sx : Separator G Y X (S ∪ T) := by
    intro x y hx hy p
    by_cases h : ∃ B ∈ F, Disjoint B S ∧ y ∈ B
    · obtain ⟨B,fb,sb,hb⟩ := h
      obtain ⟨v,hv,va⟩ := not_disjoint_iff.mp (i B fb A fa)
      obtain ⟨q,hq⟩ := c B fb y hb v hv
      obtain ⟨w,hw,hwp⟩ := sep hx va (p.append q)
      refine ⟨w,mem_union_left _ hw,?_⟩
      exact (Walk.mem_support_append_iff p q).mp hwp |>.resolve_right
        (fun hwq => disjoint_left.mp sb (hq (List.mem_toFinset.mpr hwq)) hw)
    · exact ⟨y,mem_union_right _ (mem_filter.mpr ⟨hy,h⟩),p.end_mem_support⟩
  have := (a _ sx).trans (card_union_le _ _)
  omega

end LargeTransversals.Upper

end

section

/-!
# Closed coordinate intervals on a walk

The endpoints of a slice are indexed on the original walk. The definition
of the walk uses no bound on the upper index. Under the usual index bound
the slice has exactly the requested length and vertex set.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable {G : SimpleGraph V} {x y u v : V} {p : G.Walk x y}
    {l r i j a b : ℕ}

def walkSlice (p : G.Walk x y) (h : l ≤ r) : G.Walk (p.getVert l) (p.getVert r) :=
  ((p.drop l).take (r-l)).copy rfl (by rw [Walk.drop_getVert,Nat.add_sub_of_le h])

theorem walkSlice_path (hp : p.IsPath) (h : l ≤ r) : (walkSlice p h).IsPath := by
  rw [Walk.isPath_def,walkSlice,Walk.support_copy]
  exact ((hp.drop _).take _).support_nodup

theorem walkSlice_length (p : G.Walk x y) (h : l ≤ r) (hr : r ≤ p.length) :
    (walkSlice p h).length = r-l := by
  rw [walkSlice,Walk.length_copy,Walk.take_length,Walk.drop_length,
    min_eq_left (Nat.sub_le_sub_right hr l)]

theorem walkSlice_getVert (p : G.Walk x y) (h : l ≤ r) (hi : i ≤ r-l) :
    (walkSlice p h).getVert i = p.getVert (l+i) := by
  rw [walkSlice,Walk.getVert_copy,Walk.take_getVert,Walk.drop_getVert,min_eq_right hi]

variable [DecidableEq V]

def walkSpan (p : G.Walk x y) (l r : ℕ) : Finset V := (Icc l r).image p.getVert

theorem mem_walkSpan : v ∈ walkSpan p l r ↔ ∃ i, l ≤ i ∧ i ≤ r ∧ p.getVert i = v := by
  simp only [walkSpan,mem_image,mem_Icc,and_assoc]

theorem walkSpan_subset (p : G.Walk x y) (l r : ℕ) :
    walkSpan p l r ⊆ p.support.toFinset := by
  intro v hv
  obtain ⟨i,_,_,rfl⟩ := mem_walkSpan.mp hv
  exact List.mem_toFinset.mpr (p.getVert_mem_support _)

theorem walkSlice_verts (p : G.Walk x y) (h : l ≤ r) (hr : r ≤ p.length) :
    (walkSlice p h).support.toFinset = walkSpan p l r := by
  ext z
  rw [List.mem_toFinset,Walk.mem_support_iff_exists_getVert,mem_walkSpan]
  constructor
  · rintro ⟨i,hi,le⟩
    rw [walkSlice_length p h hr] at le
    exact ⟨l+i,by omega,by omega,(walkSlice_getVert p h le).symm.trans hi⟩
  · rintro ⟨i,lo,up,hi⟩
    refine ⟨i-l,?_,by rw [walkSlice_length p h hr]; omega⟩
    rw [walkSlice_getVert p h (by omega),Nat.add_sub_of_le lo,hi]

theorem path_idx_get (hp : p.IsPath) (hi : i ≤ p.length) :
    p.support.idxOf (p.getVert i) = i := by
  have m := p.getVert_mem_support i
  have le := List.idxOf_lt_length_of_mem m
  rw [Walk.length_support] at le
  exact hp.getVert_injOn (Nat.le_of_lt_succ le) hi (p.getVert_support_idxOf m)

theorem walkSpan_getVert (p : G.Walk x y) (hl : l ≤ i) (hr : i ≤ r) :
    p.getVert i ∈ walkSpan p l r := mem_walkSpan.mpr ⟨_,hl,hr,rfl⟩

theorem walkSpan_mono (p : G.Walk x y) (hl : a ≤ l) (hr : r ≤ b) :
    walkSpan p l r ⊆ walkSpan p a b := by
  intro v hv
  obtain ⟨i,lo,up,hi⟩ := mem_walkSpan.mp hv
  exact mem_walkSpan.mpr ⟨i,hl.trans lo,up.trans hr,hi⟩

theorem walkSpan_card (hp : p.IsPath) (l : ℕ) (hr : r ≤ p.length) :
    (walkSpan p l r).card = r+1-l := by
  refine (card_image_iff.mpr ?_).trans (Nat.card_Icc l r)
  intro i hi j hj eq
  exact hp.getVert_injOn ((mem_Icc.mp hi).2.trans hr) ((mem_Icc.mp hj).2.trans hr) eq

theorem walkSpan_disjoint (hp : p.IsPath) (l : ℕ) (h : r < a) (hb : b ≤ p.length) :
    Disjoint (walkSpan p l r) (walkSpan p a b) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i,_,hi,ei⟩ := mem_walkSpan.mp hz
  obtain ⟨j,hj,hj',ej⟩ := mem_walkSpan.mp hz'
  exact (show i < j by omega).ne (hp.getVert_injOn (by show i ≤ p.length; omega)
    (hj'.trans hb) (ei.trans ej.symm))

theorem walkSpan_conn (p : G.Walk x y) (h : l ≤ r) (hr : r ≤ p.length) :
    ConnectedOn G (walkSpan p l r) := by
  rw [← walkSlice_verts p h hr]
  exact walk_connectedOn _

theorem walkSpan_singleton (p : G.Walk x y) (i : ℕ) :
    walkSpan p i i = {p.getVert i} := by simp [walkSpan]

theorem walkSpan_split (p : G.Walk x y) (hl : l ≤ i) (hr : i ≤ r) :
    walkSpan p l r = walkSpan p l i ∪ walkSpan p (i+1) r := by
  ext v
  simp only [mem_union,mem_walkSpan]
  constructor
  · rintro ⟨j,lo,up,eq⟩
    by_cases le : j ≤ i
    · exact Or.inl ⟨j,lo,le,eq⟩
    · exact Or.inr ⟨j,by omega,up,eq⟩
  · rintro (⟨j,lo,up,eq⟩ | ⟨j,lo,up,eq⟩)
    · exact ⟨j,lo,up.trans hr,eq⟩
    · exact ⟨j,by omega,up,eq⟩

theorem walkSpan_step (p : G.Walk x y) (hl : l ≤ r) :
    walkSpan p l (r+1) = insert (p.getVert (r+1)) (walkSpan p l r) := by
  rw [walkSpan_split p hl (Nat.le_succ r),walkSpan_singleton,union_singleton]

end LargeTransversals.Upper

end

section

/-!
# Disjoint links from costs and marks
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {A B S X Y : Finset V} {k m : ℕ}

theorem Intersecting.links_avoiding (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (ha : k ≤ h F S A) (hb : k ≤ h F S B) :
    ∃ L : Linkage G A B k, ∀ j, Disjoint (L.link j).verts S :=
  linkage_avoiding (fun _ sep => (le_min ha hb).trans (i.separator_avoiding c sep))

theorem Intersecting.links (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (ha : k ≤ h F ∅ A) (hb : k ≤ h F ∅ B) : Nonempty (Linkage G A B k) :=
  linkage_of_separators (fun _ sep => (le_min ha hb).trans (i.separator c sep))

theorem Marked.linkage (a : Marked G Y X m) : Nonempty (Linkage G Y X m) :=
  linkage_of_separators a

theorem marked_iff_linkage : Marked G Y X m ↔ Nonempty (Linkage G Y X m) :=
  linkage_iff_separators.symm

theorem Marked.member_links (a : Marked G Y X m)
    (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (mX : Minimum 1 (τ F) F X) (fa : A ∈ F) :
    Nonempty (Linkage G Y A ((m+1)/2)) := by
  apply linkage_of_separators
  intro T sep
  have := a.member_separator i c mX fa sep
  omega

end LargeTransversals.Upper

end

section

/-!
# Balls measured by transversal cost

A ball is represented by connected witnesses. Taking a path in each witness
gives the equivalent description by paths. All witnesses avoid the deleted set.
The proof is local and requires only one walk between the two centres.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {x y z : V}
  {F : Set (Finset V)} {A B C S T X Y : Finset V} {r t w : ℕ}

/-- Propagate a property along a walk avoiding S. -/
theorem walk_propagate (p : G.Walk x y) {P : V → Prop}
    (step : ∀ u v, G.Adj u v → P u → v ∉ S → P v)
    (avoid : Disjoint p.support.toFinset S) (start : P x) : P y := by
  induction p with
  | nil => exact start
  | @cons x y z e p ih =>
    have d : Disjoint p.support.toFinset S := Disjoint.mono_left
      (by simp only [Walk.support_cons,List.toFinset_cons]; exact subset_insert _ _) avoid
    exact ih d (step _ _ e start (disjoint_left.mp d (List.mem_toFinset.mpr p.start_mem_support)))

/-- Negation of separation is witnessed by a walk outside S. -/
theorem not_separator_iff : ¬ Separator G X Y S ↔
    ∃ x ∈ X, ∃ y ∈ Y, ∃ p : G.Walk x y, Disjoint p.support.toFinset S := by
  constructor
  · intro bad
    by_contra! no
    apply bad
    intro x y hx hy p
    obtain ⟨v,hv,hs⟩ := not_disjoint_iff.mp (no x hx y hy p)
    exact ⟨v,hs,List.mem_toFinset.mp hv⟩
  · rintro ⟨x,hx,y,hy,p,dp⟩ sep
    obtain ⟨v,hs,hv⟩ := sep hx hy p
    exact disjoint_left.mp dp (List.mem_toFinset.mpr hv) hs

omit [DecidableEq V] in
theorem Separator.symm (sep : Separator G X Y S) : Separator G Y X S := by
  intro y x hy hx p
  obtain ⟨v,hs,hv⟩ := sep hx hy p.reverse
  exact ⟨v,hs,by simpa only [Walk.support_reverse,List.mem_reverse] using hv⟩

variable [Fintype V]

open scoped Classical in
/-- Vertices reachable from X in the complement of S at cost at most r. -/
noncomputable def costBall (G : SimpleGraph V) (F : Set (Finset V)) (S X : Finset V)
    (r : ℕ) : Finset V :=
  univ.filter fun v => ∃ C, ConnectedOn G C ∧ Disjoint C S ∧
    ¬ Disjoint C X ∧ v ∈ C ∧ h F S C ≤ r

theorem costBall_mem : z ∈ costBall G F S X r ↔
    ∃ C, ConnectedOn G C ∧ Disjoint C S ∧ ¬ Disjoint C X ∧ z ∈ C ∧ h F S C ≤ r := by
  classical
  simp only [costBall,mem_filter,mem_univ,true_and]

theorem subset_costBall (cc : ConnectedOn G C) (ds : Disjoint C S)
    (hit : ¬ Disjoint C X) (cost : h F S C ≤ r) : C ⊆ costBall G F S X r :=
  fun _ hv => costBall_mem.mpr ⟨C,cc,ds,hit,hv,cost⟩

theorem costBall_mono (le : r ≤ t) : costBall G F S X r ⊆ costBall G F S X t := by
  intro z hz
  obtain ⟨C,cc,ds,hit,hc,cost⟩ := costBall_mem.mp hz
  exact subset_costBall cc ds hit (cost.trans le) hc

theorem costBall_avoids (G : SimpleGraph V) (F : Set (Finset V))
    (S X : Finset V) (r : ℕ) : Disjoint (costBall G F S X r) S := by
  apply Finset.disjoint_left.mpr
  intro z hz
  obtain ⟨C,_,ds,_,hc,_⟩ := costBall_mem.mp hz
  exact disjoint_left.mp ds hc

theorem costBall_path (m : z ∈ costBall G F S X r) :
    ∃ x ∈ X, ∃ p : G.Walk x z, p.IsPath ∧ p.support.toFinset ⊆ costBall G F S X r ∧
      Disjoint p.support.toFinset S ∧ h F S p.support.toFinset ≤ r := by
  obtain ⟨C,cc,ds,hit,hc,cost⟩ := costBall_mem.mp m
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hit
  obtain ⟨p,hp,hsub⟩ := cc.path hx hc
  exact ⟨x,hx',p,hp,hsub.trans (subset_costBall cc ds hit cost),Disjoint.mono_left hsub ds,
    (h_mono _ _ hsub).trans cost⟩

theorem costBall_of_walk (p : G.Walk x y) (hx : x ∈ X)
    (dp : Disjoint p.support.toFinset S) (cost : h F S p.support.toFinset ≤ r) :
    y ∈ costBall G F S X r :=
  subset_costBall (walk_connectedOn p) dp
    (not_disjoint_iff.mpr ⟨x,List.mem_toFinset.mpr p.start_mem_support,hx⟩) cost
    (List.mem_toFinset.mpr p.end_mem_support)

theorem costBall_start (hx : x ∈ X) (hs : x ∉ S) (hr : 1 ≤ r) :
    x ∈ costBall G F S X r :=
  subset_costBall (ConnectedOn.single G x) (by simp [hs])
    (not_disjoint_iff.mpr ⟨x,mem_singleton_self _,hx⟩)
    ((h_le_card F S {x}).trans (by rwa [card_singleton])) (mem_singleton_self _)

/-- One edge increases cost by at most one. -/
theorem costBall_step (m : x ∈ costBall G F S X r) (e : G.Adj x y) (hs : y ∉ S) :
    y ∈ costBall G F S X (r+1) := by
  obtain ⟨C,cc,ds,hit,hx,cost⟩ := costBall_mem.mp m
  have conn := cc.adj (ConnectedOn.single _ y) hx (mem_singleton_self _) e
  refine costBall_mem.mpr ⟨_,conn,disjoint_union_left.mpr ⟨ds,by simp [hs]⟩,
    fun hd => hit (disjoint_union_left.mp hd).1,mem_union_right _ (mem_singleton_self _),?_⟩
  rw [union_singleton]
  exact (h_insert_le _ _ _ _).trans (Nat.add_le_add_right cost 1)

/-- Two witnesses may have been chosen after different deletions.
If the ball about y misses the private deletion at x, their union is a
valid witness from x to y after both deletion costs have been charged. -/
theorem costBall_bridge {D : Finset V}
    (overlap : ¬ Disjoint (costBall G F (D ∪ S) {x} r) (costBall G F (D ∪ T) {y} t))
    (away : Disjoint (costBall G F (D ∪ T) {y} t) S) :
    ∃ A, ConnectedOn G A ∧ Disjoint A (D ∪ S) ∧ x ∈ A ∧ y ∈ A ∧
      h F (D ∪ S ∪ T) A ≤ r+t := by
  obtain ⟨v,ha,hb⟩ := not_disjoint_iff.mp overlap
  obtain ⟨A,ca,sa,xa,va,pa⟩ := costBall_mem.mp ha
  obtain ⟨B,cb,sb,yb,vb,pb⟩ := costBall_mem.mp hb
  have off := away.mono_left (subset_costBall cb sb yb pb)
  have sub : D ∪ T ⊆ D ∪ S ∪ T := union_subset_union subset_union_left (Subset.refl _)
  refine ⟨A ∪ B,ca.union cb (not_disjoint_iff.mpr ⟨v,va,vb⟩),
    disjoint_union_left.mpr ⟨sa,disjoint_union_right.mpr ⟨(disjoint_union_right.mp sb).1,off⟩⟩,
    mem_union_left _ (by simpa using xa),mem_union_right _ (by simpa using yb),?_⟩
  exact (h_union_le ..).trans (Nat.add_le_add
    ((h_anti F A subset_union_left).trans pa) ((h_anti F B sub).trans pb))

theorem costBall_disjoint (far : Disjoint (costBall G F S X w) Y)
    (small : r + t ≤ w) : Disjoint (costBall G F S X r) (costBall G F S Y t) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨A,ca,sa,xa,va,ha⟩ := costBall_mem.mp hv
  obtain ⟨B,cb,sb,yb,vb,hb⟩ := costBall_mem.mp hv'
  have c := ca.union cb (not_disjoint_iff.mpr ⟨v,va,vb⟩)
  have low := (h_union_le F S A B).trans ((Nat.add_le_add ha hb).trans small)
  have sub := subset_costBall c (disjoint_union_left.mpr ⟨sa,sb⟩)
    (X := X) (fun h => xa (disjoint_union_left.mp h).1) low
  exact yb (Disjoint.mono_left (subset_union_right.trans sub) far)

theorem costBall_far_symm (far : Disjoint (costBall G F S X w) Y) :
    Disjoint (costBall G F S Y w) X := by
  apply Finset.disjoint_left.mpr
  intro v hv vx
  obtain ⟨A,ca,sa,ya,va,ha⟩ := costBall_mem.mp hv
  exact ya (Disjoint.mono_left (subset_costBall ca sa (not_disjoint_iff.mpr ⟨v,va,vx⟩) ha) far)

/-- If a ball had cost below its radius, it would contain every adjacent
vertex outside S. Reachability and an excluded target then give a contradiction. -/
theorem costBall_cost (joined : ¬ Separator G X Y S)
    (far : Disjoint (costBall G F S X r) Y) : r ≤ h F S (costBall G F S X r) := by
  by_contra! low
  obtain ⟨u,hu,v,hv,p,dp⟩ := not_separator_iff.mp joined
  have start : u ∈ costBall G F S X r := costBall_start hu
    (disjoint_left.mp dp (List.mem_toFinset.mpr p.start_mem_support)) (by omega)
  have step : ∀ a b, G.Adj a b → a ∈ costBall G F S X r → b ∉ S →
      b ∈ costBall G F S X r := by
    intro a b e ma ds
    obtain ⟨C,cc,sc,xc,ac,hc⟩ := costBall_mem.mp ma
    have sub := subset_costBall cc sc xc hc
    have small : h F S C ≤ h F S (costBall G F S X r) := h_mono _ _ sub
    have ma' := subset_costBall cc sc xc small ac
    exact costBall_mono low (costBall_step ma' e ds)
  exact disjoint_left.mp far (walk_propagate p (P := fun z => z ∈ costBall G F S X r)
    step dp start) hv

theorem costBall_separator (far : Disjoint (costBall G F S X (2*r)) Y) :
    Separator G (costBall G F S X r) (costBall G F S Y r)
      (S ∪ (costBall G F S X (r+1) \ costBall G F S X r)) := by
  by_contra hsep
  obtain ⟨u,hu,v,hv,p,dp⟩ := not_separator_iff.mp hsep
  let D := S ∪ (costBall G F S X (r+1) \ costBall G F S X r)
  have step : ∀ a b, G.Adj a b → a ∈ costBall G F S X r → b ∉ D →
      b ∈ costBall G F S X r := by
    intro a b e ma ds
    by_contra h
    have mb := costBall_step ma e (fun hb => ds (mem_union_left _ hb))
    exact ds (mem_union_right _ (mem_sdiff.mpr ⟨mb,h⟩))
  have mv := walk_propagate p (S := D) (P := fun z => z ∈ costBall G F S X r) step dp hu
  exact disjoint_left.mp (costBall_disjoint far (by omega : r + r ≤ 2*r)) mv hv

/-- Each level of a cost ball separates two smaller balls. -/
theorem costBall_layer (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (joined : ¬ Separator G X Y S) (far : Disjoint (costBall G F S X (2*r)) Y) :
    r ≤ (costBall G F S X (r+1) \ costBall G F S X r).card := by
  refine le_trans (le_min ?_ ?_) (i.separator_avoiding c (costBall_separator far))
  · exact costBall_cost joined (Disjoint.mono_left (costBall_mono (by omega)) far)
  · exact costBall_cost (fun h => joined h.symm)
      (Disjoint.mono_left (costBall_mono (by omega)) (costBall_far_symm far))

/-- The quadratic volume bound for a ball of radius w. -/
theorem costBall_card (i : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (joined : ¬ Separator G X Y S) (far : Disjoint (costBall G F S X (2*w)) Y) :
    w.choose 2 ≤ (costBall G F S X w).card := by
  induction w with
  | zero => simp
  | succ w ih =>
    have far' : Disjoint (costBall G F S X (2*w)) Y :=
      Disjoint.mono_left (costBall_mono (by omega)) far
    have layer := costBall_layer i c joined far'
    rw [card_sdiff_of_subset (costBall_mono (by omega : w ≤ w+1))] at layer
    have prev := ih far'
    have mono := card_le_card (costBall_mono (G := G) (F := F) (S := S) (X := X)
      (by omega : w ≤ w+1))
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    change w + w.choose 2 ≤ _
    omega

end LargeTransversals.Upper

end

section

/-! # An oriented member with a protected closing edge -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ} {v : V}
    {i j l r : ℕ}

/-- The closing edge of a cycle can be removed while retaining the deficit
bound for paths with the resulting pair of ends. -/
structure Track (G : SimpleGraph V) (P : Finset V) (σ : ℕ) where
  x : V
  y : V
  p : G.Walk x y
  hp : p.IsPath
  verts : p.support.toFinset = P
  best : ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length + σ

theorem Deficit.track (d : Deficit G P σ) : Nonempty (Track G P σ) := by
  rcases d with ⟨x,y,p,hp,e,best⟩ | ⟨x,p,hp,e,best⟩
  · exact ⟨⟨x,y,p,hp,e,best⟩⟩
  refine ⟨⟨_,x,p.tail,hp.isPath_tail,(cycle_open hp).trans e,?_⟩⟩
  intro q hq
  have three := hp.three_le_length
  rw [Walk.length_tail]
  by_cases short : q.length < 2
  · omega
  let f := p.adj_snd hp.not_nil
  have hc : (q.append (.cons f .nil)).IsCycle := by
    apply close_cycle hq (Walk.IsPath.of_adj f) (Or.inl (by omega))
    intro v _ hv
    rcases List.mem_cons.mp hv with h | h
    · exact Or.inr h
    · exact Or.inl (List.mem_singleton.mp h)
  have len := best _ _ hc
  rw [Walk.length_append,Walk.length_cons,Walk.length_nil] at len
  omega

namespace Track

variable (t : Track G P σ)

def reverse : Track G P σ where
  x := t.y
  y := t.x
  p := t.p.reverse
  hp := t.hp.reverse
  verts := (vertices_reverse t.p).trans t.verts
  best q hq := by
    simpa only [Walk.length_reverse] using t.best q.reverse hq.reverse

@[simp] theorem reverse_p : t.reverse.p = t.p.reverse := rfl

theorem line : DetourLine G P σ t.p := by
  refine ⟨t.hp,t.verts,?_⟩
  intro i j lt le q hq _
  obtain ⟨a,b,c,e,_,lb,_⟩ := cut_walk (p := t.p) lt.le le rfl rfl
  have hq' : Exterior t.p.support.toFinset q :=
    (congrArg (fun U => Exterior U q) t.verts).mpr hq
  have h := t.best _ (replace_path t.hp e hq')
  have len := congrArg Walk.length e
  simp only [Walk.length_append] at h len
  omega

theorem card : P.card = t.p.length + 1 := (congrArg Finset.card t.verts.symm).trans (path_card t.hp)

def idx (v : V) : ℕ := t.p.support.idxOf v

def span (l r : ℕ) : Finset V := walkSpan t.p l r

theorem mem (i : ℕ) : t.p.getVert i ∈ P :=
  t.verts.le (List.mem_toFinset.mpr (t.p.getVert_mem_support i))

theorem getVert_idx (hv : v ∈ P) : t.p.getVert (t.idx v) = v := by
  apply t.p.getVert_support_idxOf
  rwa [← List.mem_toFinset,t.verts]

theorem idx_getVert (hi : i ≤ t.p.length) : t.idx (t.p.getVert i) = i :=
  path_idx_get t.hp hi

theorem idx_le (hv : v ∈ P) : t.idx v ≤ t.p.length := by
  have h := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (t.verts.symm ▸ hv))
  rw [Walk.length_support] at h
  exact Nat.le_of_lt_succ h

theorem idx_inj {u v : V} (hu : u ∈ P) (hv : v ∈ P) (e : t.idx u = t.idx v) :
    u = v := by rw [← t.getVert_idx hu,← t.getVert_idx hv,e]

theorem reverse_idx (hv : v ∈ P) : t.reverse.idx v = t.p.length - t.idx v := by
  have eq := t.reverse.getVert_idx hv
  change t.p.reverse.getVert (t.reverse.idx v) = v at eq
  rw [Walk.getVert_reverse] at eq
  have he := t.hp.getVert_injOn (Nat.sub_le _ _) (t.idx_le hv)
    (eq.trans (t.getVert_idx hv).symm)
  have bound := t.reverse.idx_le hv
  change t.reverse.idx v ≤ t.p.reverse.length at bound
  rw [Walk.length_reverse] at bound
  omega

theorem mem_span : v ∈ t.span l r ↔ ∃ i, l ≤ i ∧ i ≤ r ∧ t.p.getVert i = v :=
  mem_walkSpan

theorem mem_span_iff (hr : r ≤ t.p.length) :
    v ∈ t.span l r ↔ v ∈ P ∧ l ≤ t.idx v ∧ t.idx v ≤ r := by
  constructor
  · intro hv
    obtain ⟨i,lo,hi,rfl⟩ := t.mem_span.mp hv
    rw [t.idx_getVert (hi.trans hr)]
    exact ⟨t.mem i,lo,hi⟩
  · rintro ⟨hv,lo,hi⟩
    exact t.mem_span.mpr ⟨_,lo,hi,t.getVert_idx hv⟩

theorem span_subset (l r : ℕ) : t.span l r ⊆ P :=
  (walkSpan_subset _ _ _).trans t.verts.le

theorem span_card (l : ℕ) (hr : r ≤ t.p.length) :
    (t.span l r).card = r+1-l := walkSpan_card t.hp l hr

theorem span_disjoint (l : ℕ) (h : r < i) (hj : j ≤ t.p.length) :
    Disjoint (t.span l r) (t.span i j) := walkSpan_disjoint t.hp l h hj

theorem span_conn (h : l ≤ r) (hr : r ≤ t.p.length) :
    ConnectedOn G (t.span l r) := walkSpan_conn _ h hr

theorem span_split (hl : l ≤ i) (hr : i ≤ r) :
    t.span l r = t.span l i ∪ t.span (i+1) r := walkSpan_split t.p hl hr

theorem slice (h : l ≤ r) (hr : r ≤ t.p.length)
    {u v : V} (hu : t.p.getVert l = u) (hv : t.p.getVert r = v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support.toFinset = t.span l r ∧ q.length = r-l := by
  subst u v
  exact ⟨_,walkSlice_path t.hp h,walkSlice_verts _ h hr,walkSlice_length _ h hr⟩

end Track

end LargeTransversals.Upper

end
