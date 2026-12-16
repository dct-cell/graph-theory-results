module

public import LPTLCT.Lower.Foundation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

section

/-! ## The directed representation of the auxiliary graph of pairs

The two visits to a pair in a single row are indexed by Bool.  In the
permutation for a row, an arrow starts at the first projection of its
domain and ends at the first projection of its image.  The permutations
will be chosen to have one orbit, so they also specify how to join each
arrival to the subsequent departure.
-/

namespace LargeTransversals.Aux
open Finset Switching

abbrev V (I : Type) := {e : Finset I // e.card = 2}
abbrev Vi {I : Type} (i : I) := {e : V I // i ∈ e.val}
abbrev Visit {I : Type} (i : I) := Vi i × Bool
abbrev Edge (I : Type) (r : ℕ) := Σ i : I, Option (Fin r) × Visit i
abbrev Raw (I : Type) (r : ℕ) :=
  (i : I) → Option (Fin r) → Equiv.Perm (Visit i)

variable {I : Type} {r len : ℕ}

/-- A row numbered none belongs to the tours. The other rows are
reserved for the connected spanning layers. -/
def network (P : Raw I r) : Network (Edge I r) (V I) where
  left a := a.2.2.1.val
  right a := (P a.1 a.2.1 a.2.2).1.val

def layer (P : Raw I r) (j : Fin r) : SimpleGraph (V I) where
  Adj x y := x ≠ y ∧ ∃ a : Edge I r, a.2.1 = some j ∧ (network P).step a x y
  symm := ⟨by
    rintro x y ⟨ne, a, ha, h⟩
    refine ⟨ne.symm, a, ha, ?_⟩
    exact h.symm.imp And.symm And.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [DecidableEq I]

def support (P : Raw I r) (x : V I) (l : List (Edge I r)) : Finset (V I) :=
  insert x ((l.toFinset.image (network P).left) ∪ (l.toFinset.image (network P).right))

/-- Each arc in L is represented by both orientations. -/
def arcs {i : I} (p : Equiv.Perm (Visit i)) (L : Finset (Visit i)) : Finset (Vi i × Vi i) :=
  (L.image (fun a => (a.1, (p a).1))) ∪ (L.image (fun a => ((p a).1, a.1)))

def deg {i : I} (p : Equiv.Perm (Visit i)) (L : Finset (Visit i)) (v : Vi i) : ℕ :=
  ∑ β : Bool, ((if (v, β) ∈ L then 1 else 0) + (if p.symm (v, β) ∈ L then 1 else 0))

variable [Fintype I]

def partials {i : I} (p : Equiv.Perm (Visit i)) (L : Finset (Visit i)) : ℕ :=
  (univ.filter fun v => 0 < deg p L v ∧ deg p L v < 4).card

/-- Graph of pairs, including explicit directed Euler tours.  In the
sparsity assertion we allow any edge-simple walk of the given length. -/
structure Good (P : Raw I r) (len : ℕ) : Prop where
  clear : (network P).Clear len
  sparse : ∀ x y l, (network P).Run x y l → l.Nodup → l.length ≤ len →
    ∀ Y : Finset I, ((support P x l).filter fun v => v.val ⊆ Y).card ≤ Y.card + 2
  regular : ∀ i j v, (Tours.outgoing (arcs (P i j) univ) v).card = 4
  expand : ∀ i j (S : Finset (Vi i)), 2 * S.card ≤ Fintype.card (Vi i) →
    S.card ≤ 100 * (Tours.leaving (arcs (P i j) univ) S).card
  euler : ∀ i j x y, ∃ n : ℕ, (P i j)^[n] x = y

  long : 2 ≤ len

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching
variable {I : Type} {r len : ℕ}

lemma step_flip {E B : Type} {g : Network E B} {a : E} {x y : B}
    (h : g.step a x y) : g.step a y x := h.symm.imp And.symm And.symm

lemma no_loop {E B : Type} {g : Network E B} (clear : g.Clear len)
    (long : 2 ≤ len) (a : E) : g.left a ≠ g.right a := by
  intro eq
  exact clear a ⟨_, [a], .cons (Or.inl ⟨rfl, eq.symm⟩) .nil, by simp, by simp, by simp; omega⟩

lemma unique_edge {E B : Type} {g : Network E B} (clear : g.Clear len)
    (long : 2 ≤ len) {a b : E} {x y : B}
    (ha : g.step a x y) (hb : g.step b x y) : a = b := by
  by_contra ne
  exact clear a ⟨x, [a, b], .cons ha (.cons (step_flip hb) .nil), by simp [ne], by simp, long⟩

variable [DecidableEq I]

def mkVi (i : I) (x : {j : I // j ≠ i}) : Vi i :=
  ⟨⟨{i,x.val}, card_eq_two.mpr ⟨_,_,x.property.symm,rfl⟩⟩, by simp⟩

lemma mkVi_bijective (i : I) : Function.Bijective (mkVi i) := by
  constructor
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    have e : ({i,a} : Finset I) = {i,b} := congrArg (fun v : Vi i => v.val.val) eq
    have : a ∈ ({i,b} : Finset I) := e ▸ (by simp : a ∈ ({i,a} : Finset I))
    exact Subtype.ext ((mem_singleton.mp ((mem_insert.mp this).resolve_left ha)))
  · rintro ⟨⟨e, he⟩,hi⟩
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp he
    change i ∈ ({a,b} : Finset I) at hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨⟨b,hab.symm⟩, rfl⟩
    · refine ⟨⟨a,hab⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact pair_comm i a

omit [DecidableEq I] in
/-- Each pair has a common row with every incident pair. -/
lemma edge_index (P : Raw I r) (a : Edge I r) :
    a.1 ∈ ((network P).left a).val ∧ a.1 ∈ ((network P).right a).val :=
  ⟨a.2.2.1.property, (P a.1 a.2.1 a.2.2).1.property⟩

variable [Fintype I]

@[simp] lemma card_Vi (i : I) : Fintype.card (Vi i) = Fintype.card I - 1 := by
  rw [← Fintype.card_congr (Equiv.ofBijective (mkVi i) (mkVi_bijective i))]
  change Fintype.card {j : I // ¬j = i} = _
  rw [Fintype.card_subtype_compl (fun j => j = i)]
  simp

@[simp] lemma card_Visit (i : I) : Fintype.card (Visit i) = (Fintype.card I - 1) * 2 := by
  rw [Fintype.card_prod, card_Vi, Fintype.card_bool]

omit [DecidableEq I] in
lemma card_V : Fintype.card (V I) = (Fintype.card I).choose 2 := by
  change Fintype.card {e : Finset I // e.card = 2} = _
  rw [Fintype.card_subtype]
  have h : (univ.filter (fun e : Finset I => e.card = 2)) = univ.powersetCard 2 := by
    ext
    simp
  rw [h, card_powersetCard, card_univ]

variable {P : Raw I r}

lemma Good.loopless (h : Good P len) (a : Edge I r) :
    (network P).left a ≠ (network P).right a := no_loop h.clear h.long a

lemma Good.unique (h : Good P len) {a b : Edge I r} {x y : V I}
    (ha : (network P).step a x y) (hb : (network P).step b x y) : a = b :=
  unique_edge h.clear h.long ha hb

lemma Good.layer_adj (h : Good P len) {j : Fin r} {x y : V I} :
    (layer P j).Adj x y ↔ ∃ a : Edge I r, a.2.1 = some j ∧ (network P).step a x y := by
  refine ⟨And.right, fun ⟨a,ha,hs⟩ => ⟨?_,a,ha,hs⟩⟩
  rintro rfl
  rcases hs with ⟨u,v⟩ | ⟨u,v⟩
  · exact h.loopless a (u.trans v.symm)
  · exact h.loopless a (v.trans u.symm)

lemma Good.row_reachable (h : Good P len) (i : I) (j : Fin r) (a b : Vi i) :
    (layer P j).Reachable a.val b.val := by
  have aux : ∀ (n : ℕ) (x : Visit i),
      (layer P j).Reachable x.1.val (((P i (some j))^[n] x).1.val) := by
    intro n
    induction n with
    | zero => exact fun x => .refl _
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply]
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih _)
      exact h.layer_adj.mpr ⟨⟨i, some j,x⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨n, hn⟩ := h.euler i (some j) (a,false) (b,false)
  simpa only [hn] using aux n (a,false)

theorem Good.connected (h : Good P len) (j : Fin r) : (layer P j).Preconnected := by
  intro x y
  obtain ⟨i, hi⟩ := card_pos.mp (by rw [x.property]; decide : 0 < x.val.card)
  obtain ⟨u, hu⟩ := card_pos.mp (by rw [y.property]; decide : 0 < y.val.card)
  by_cases eq : i = u
  · subst u
    exact h.row_reachable i j ⟨x,hi⟩ ⟨y,hu⟩
  let z : V I := ⟨{i,u},card_eq_two.mpr ⟨_,_,eq,rfl⟩⟩
  exact (h.row_reachable i j ⟨x,hi⟩ ⟨z,by simp [z]⟩).trans
    (h.row_reachable u j ⟨z,by simp [z]⟩ ⟨y,hu⟩)

omit [DecidableEq I] [Fintype I] in
/-- Directed and reversed arc maps give disjoint injections in a clear network. -/
lemma simple_arcs (clear : (network P).Clear len) (long : 2 ≤ len)
    (i : I) (j : Option (Fin r)) :
    let p := P i j
    Function.Injective (fun a : Visit i => (a.1, (p a).1)) ∧
    Function.Injective (fun a : Visit i => ((p a).1, a.1)) ∧
    ∀ a b : Visit i, (a.1, (p a).1) ≠ ((p b).1,b.1) := by
  let p := P i j
  let e : Visit i → Edge I r := fun a => ⟨i,j,a⟩
  have inj : Function.Injective e := by
    intro a b eq
    simpa [e] using eq
  have fwd (a : Visit i) : (network P).step (e a) a.1.val (p a).1.val :=
    Or.inl ⟨rfl,rfl⟩
  have fu : Function.Injective (fun a : Visit i => (a.1, (p a).1)) := by
    intro a b eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    apply inj
    exact unique_edge clear long (fwd a) (Or.inl ⟨congrArg Subtype.val u.symm,
      congrArg Subtype.val v.symm⟩)
  refine ⟨fu, fun a b eq => fu (congrArg Prod.swap eq), ?_⟩
  intro a b eq
  obtain ⟨u,v⟩ := Prod.mk.inj eq
  have swap : (network P).step (e b) a.1.val (p a).1.val :=
    Or.inr ⟨congrArg Subtype.val u.symm, congrArg Subtype.val v.symm⟩
  have ab : a = b := inj (unique_edge clear long (fwd a) swap)
  subst b
  exact no_loop clear long (e a) (congrArg Subtype.val u)

omit [Fintype I] in
lemma arcs_card (clear : (network P).Clear len) (long : 2 ≤ len)
    (i : I) (j : Option (Fin r)) (L : Finset (Visit i)) :
    (arcs (P i j) L).card = 2 * L.card := by
  obtain ⟨inj,rev,ne⟩ := simple_arcs clear long i j
  rw [arcs, card_union_of_disjoint _, card_image_of_injective _ inj,
    card_image_of_injective _ rev, two_mul]
  rw [disjoint_left]
  intro a ha hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,eq⟩ := mem_image.mp hb
  exact ne x y eq.symm

omit [Fintype I] in
lemma arcs_degree (clear : (network P).Clear len) (long : 2 ≤ len)
    (i : I) (j : Option (Fin r)) (L : Finset (Visit i)) (v : Vi i) :
    (Tours.outgoing (arcs (P i j) L) v).card = deg (P i j) L v := by
  let p := P i j
  obtain ⟨inj,rev,ne⟩ := simple_arcs clear long i j
  have out : (L.filter (fun a => a.1 = v)).card =
      ((univ : Finset Bool).filter (fun b => (v,b) ∈ L)).card := by
    symm
    apply card_bij (fun b _ => (v,b))
    · exact fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).2,rfl⟩
    · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
    · rintro ⟨u,b⟩ hb
      obtain ⟨hu, rfl⟩ := mem_filter.mp hb
      exact ⟨b, mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have into : (L.filter (fun a => (p a).1 = v)).card =
      ((univ : Finset Bool).filter (fun b => p.symm (v,b) ∈ L)).card := by
    symm
    apply card_bij (fun b _ => p.symm (v,b))
    · exact fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).2,by simp⟩
    · exact fun _ _ _ _ eq => (Prod.mk.inj (p.symm.injective eq)).2
    · intro x hx
      obtain ⟨hl, hh⟩ := mem_filter.mp hx
      have h : p.symm (v,(p x).2) = x := by rw [← hh]; simp
      exact ⟨(p x).2,mem_filter.mpr ⟨mem_univ _,by rw [h]; exact hl⟩,h⟩
  rw [Tours.outgoing, arcs, filter_union, filter_image, filter_image,card_union_of_disjoint _,
    card_image_of_injective _ inj,card_image_of_injective _ rev]
  · change (L.filter (fun a => a.1 = v)).card + (L.filter (fun a => (p a).1 = v)).card = _
    rw [out,into,card_filter,card_filter,deg,sum_add_distrib]
  · rw [disjoint_left]
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,eq⟩ := mem_image.mp hb
    exact ne x y eq.symm

lemma arcs_regular (clear : (network P).Clear len) (long : 2 ≤ len)
    (i : I) (j : Option (Fin r)) (v : Vi i) :
    (Tours.outgoing (arcs (P i j) univ) v).card = 4 := by
  rw [arcs_degree clear long i j univ v]
  simp [deg]

/-- Apply the edge-expansion bound to a minority of changed directed arcs. -/
def Good.change (h : Good P len) (i : I) (L : Finset (Visit i))
    (small : L.card ≤ Fintype.card I - 1) :
    Tours.Change (Vi i) L.card (partials (P i none) L) where
  A := arcs (P i none) univ
  L := arcs (P i none) L
  sub := union_subset_union (image_subset_image (subset_univ _)) (image_subset_image (subset_univ _))
  rev := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inr (mem_image.mpr ⟨x,hx,rfl⟩))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inl (mem_image.mpr ⟨x,hx,rfl⟩))
  regular := h.regular i none
  expand := h.expand i none
  minority := by rw [card_Vi]; exact small
  edges := arcs_card h.clear h.long i none L
  partials := by
    simp only [Tours.boundary,partials,arcs_degree h.clear h.long]

theorem Good.changes (h : Good P len) (i : I) (L : Finset (Visit i))
    (small : L.card ≤ Fintype.card I - 1) :
    L.card ≤ 1000 * partials (P i none) L :=
  (h.change i L small).bound

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## The lists for the graph of pairs

A row has two copies of each of the pairs containing its index. Both
lists have the same ordering before the targets are permuted.
-/

variable {I : Type} {r len : ℕ}

def row (a : Edge I r) : I × Option (Fin r) := (a.1,a.2.1)

def pos (a : Edge I r) : V I := a.2.2.1.val

def slot (i : I) (j : Option (Fin r)) (x : Visit i) : Edge I r :=
  ⟨i,j,x⟩

lemma slot_inj (i : I) (j : Option (Fin r)) : Function.Injective (slot i j) := by
  intro x y eq
  simpa [slot] using eq

lemma coord (a : Edge I r) : (row a).1 ∈ (pos a).val := a.2.2.1.property

lemma exists_slot {i : I} {j : Option (Fin r)} {a : Edge I r}
    (ha : row a = (i,j)) : ∃ x, a = slot i j x := by
  rcases a with ⟨i',j',x⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
  exact ⟨x,rfl⟩

variable [DecidableEq I] [Fintype I]

def group (a : Edge I r) : Finset (Edge I r) :=
  univ.filter (fun b => row b = row a)

@[simp] lemma mem_group {a b : Edge I r} : b ∈ group a ↔ row b = row a := by
  simp [group]

lemma slot_group (i : I) (j : Option (Fin r)) (x : Visit i) :
    group (slot i j x) = univ.image (slot i j) := by
  ext a
  rw [mem_group,mem_image]
  constructor
  · intro eq
    obtain ⟨y,rfl⟩ := exists_slot (i:=i) (j:=j) eq
    exact ⟨y, mem_univ _,rfl⟩
  · rintro ⟨y,_,rfl⟩
    rfl

lemma card_group (a : Edge I r) : (group a).card = (Fintype.card I - 1)*2 := by
  rcases a with ⟨i,j,x⟩
  rw [show (⟨i,j,x⟩ : Edge I r) = slot i j x from rfl,slot_group,
    card_image_of_injective _ (slot_inj _ _),card_univ,card_Visit]

def starts (r : ℕ) (x : V I) : Finset (Edge I r) :=
  univ.filter (fun a => pos a = x)

@[simp] lemma mem_starts {a : Edge I r} {x : V I} :
    a ∈ starts r x ↔ pos a = x := by simp [starts]

/-- Every vertex appears 4(r+1) times as a potential tail and just as
often as a potential head, independently of the permutations. -/
lemma card_starts (r : ℕ) (x : V I) : (starts r x).card ≤ 4 * (r+1) := by
  let f : x.val × Option (Fin r) × Bool → Edge I r :=
    fun b => slot b.1.val b.2.1 (⟨x,b.1.property⟩,b.2.2)
  have sub : starts r x ⊆ univ.image f := by
    rintro ⟨i,j,⟨z,hz⟩,β⟩ h
    have eq : z = x := mem_starts.mp h
    subst z
    exact mem_image.mpr ⟨(⟨i,hz⟩,j,β),mem_univ _,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [x.property]
  omega

/-- There are at most two target slots per old index. -/
lemma card_old (a : Edge I r) (U : Finset I) :
    ((group a).filter fun b => (pos b).val ⊆ U).card ≤ 2 * U.card := by
  rcases a with ⟨i,j,x⟩
  let candidates := U.erase i
  let f : candidates × Bool → Edge I r := fun z =>
    slot i j (mkVi i ⟨z.1.val, (mem_erase.mp z.1.property).1⟩,z.2)
  have sub : ((group (slot i j x)).filter fun b => (pos b).val ⊆ U) ⊆ univ.image f := by
    intro b hb
    obtain ⟨hg,hu⟩ := mem_filter.mp hb
    obtain ⟨⟨v,β⟩,rfl⟩ := exists_slot (i:=i) (j:=j) (mem_group.mp hg)
    obtain ⟨y,rfl⟩ := (mkVi_bijective i).surjective v
    have hy : y.val ∈ candidates := mem_erase.mpr ⟨y.property, hu (by simp [pos,slot,mkVi])⟩
    exact mem_image.mpr ⟨(⟨y.val,hy⟩,β),mem_univ _,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))

def Permutes (p : Equiv.Perm (Edge I r)) : Prop := ∀ a, row (p a) = row a

open scoped Classical

local instance instPermEdge : Fintype (Equiv.Perm (Edge I r)) := fintypePerm

noncomputable def lists (I : Type) [DecidableEq I] [Fintype I] (r : ℕ) : Lists (Edge I r) (V I) where
  ends := ⟨pos,pos⟩
  movable := univ
  pool := (univ : Finset (Equiv.Perm (Edge I r))).filter (fun p => Permutes p)
  nonempty := ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
  group := group
  closed := by
    intro p hp e _ f hf
    have per : Permutes p := (mem_filter.mp hp).2
    have key := mem_group.mp hf
    refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
    rw [Equiv.trans_apply,per,Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1,key]
    · rw [h2,key]
    · rfl

@[simp] lemma mem_pool {p : Equiv.Perm (Edge I r)} :
    p ∈ (lists I r).pool ↔ Permutes p := by simp [lists]

lemma all_movable (a : Edge I r) : a ∈ (lists I r).movable := mem_univ _

lemma fixed_clear (len : ℕ) : (lists I r).fixedClear len := by
  intro p _ x l _ _ pos _
  cases l with
  | nil => simp at pos
  | cons a l => exact ⟨a,all_movable _,by simp⟩

omit [DecidableEq I] [Fintype I] in
/-- Restrict a permutation preserving every row to one permutation
on the visit set of each row. -/
theorem split_perm {p : Equiv.Perm (Edge I r)} (hp : Permutes p) :
    ∃ P : Raw I r, ∀ i j x, p (slot i j x) = slot i j (P i j x) := by
  have aux : ∀ i j (x : Visit i), ∃ y, p (slot i j x) = slot i j y := fun i j x =>
    exists_slot (hp (slot i j x))
  choose f h using aux
  have bij (i : I) (j : Option (Fin r)) : Function.Bijective (f i j) := by
    constructor
    · intro x y eq
      apply slot_inj i j
      apply p.injective
      rw [h,h,eq]
    · intro y
      obtain ⟨a,ha⟩ := p.surjective (slot i j y)
      have k : row a = (i,j) := by rw [← hp,ha]; rfl
      obtain ⟨x,rfl⟩ := exists_slot k
      exact ⟨x,slot_inj i j ((h i j x).symm.trans ha)⟩
  exact ⟨fun i j => Equiv.ofBijective (f i j) (bij i j), h⟩

lemma network_split {p : Equiv.Perm (Edge I r)} {P : Raw I r}
    (split : ∀ i j x, p (slot i j x) = slot i j (P i j x)) :
    (lists I r).graph p = network P := by
  have right : pos ∘ p = (network P).right := by
    funext a
    rcases a with ⟨i,j,x⟩
    change pos (p (slot i j x)) = _
    rw [split]
    rfl
  change (⟨pos,pos ∘ p⟩ : Network (Edge I r) (V I)) = _
  rw [right]
  rfl

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## Bounds for the forbidden choices in a switching -/

open scoped Classical

section Metric

variable {E B : Type} [DecidableEq E] [Fintype E] [DecidableEq B] [Fintype B]

def incident (g : Network E B) (x : B) : Finset E :=
  univ.filter fun a => g.left a = x ∨ g.right a = x

noncomputable def ball (g : Network E B) (x : B) (s : ℕ) : Finset B :=
  univ.filter fun y => ∃ l, g.Run x y l ∧ l.length ≤ s

variable {g : Network E B} {x y : B} {s d : ℕ}

omit [DecidableEq E] [DecidableEq B] [Fintype E] in
lemma mem_ball : y ∈ ball g x s ↔ ∃ l, g.Run x y l ∧ l.length ≤ s := by
  simp [ball]

omit [DecidableEq E] in
lemma ball_card (degree : ∀ x, (incident g x).card ≤ d) (s : ℕ) (x : B) :
    (ball g x s).card ≤ (d+1)^s := by
  induction s generalizing x with
  | zero =>
    have sub : ball g x 0 ⊆ {x} := by
      intro y hy
      obtain ⟨l,w,le⟩ := mem_ball.mp hy
      have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      subst l
      cases w
      exact mem_singleton_self _
    simpa using (card_le_card sub)
  | succ s ih =>
    let next (e : E) := if g.left e = x then g.right e else g.left e
    let nb := (incident g x).image next
    have sub : ball g x (s+1) ⊆ insert x (nb.biUnion (fun z => ball g z s)) := by
      intro y hy
      obtain ⟨l,w,len⟩ := mem_ball.mp hy
      cases w with
      | nil => exact mem_insert_self _ _
      | @cons _ z _ a l h tail =>
        have reach : z ∈ nb := by
          refine mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h.imp And.left And.left⟩,?_⟩
          rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
          · simp only [next,h1,ite_true,h2]
          · unfold next
            split
            · exact h1.trans (by exact (by assumption : g.left a = x).symm.trans h2)
            · exact h2
        refine mem_insert_of_mem (mem_biUnion.mpr ⟨z, reach,mem_ball.mpr ⟨l,tail,?_⟩⟩)
        simpa using len
    have hnb : nb.card ≤ d := card_image_le.trans (degree x)
    have hb := card_biUnion_le_card_mul nb (fun z => ball g z s) ((d+1)^s) (fun z _ => ih z)
    have hpow : 1 ≤ (d+1)^s := Nat.one_le_pow _ _ (by omega)
    have hi := card_insert_le x (nb.biUnion fun z => ball g z s)
    rw [pow_succ',add_mul,one_mul]
    exact (card_le_card sub).trans (hi.trans
      (Nat.add_le_add (hb.trans (Nat.mul_le_mul_right _ hnb)) hpow))

/-- Counting edges hitting two radius-s balls suffices for the
strict distance requirement in the exchange lemma. -/
lemma forbidden_bound (L : Lists E B) (p : Equiv.Perm E)
    (degree : ∀ x, (incident (L.graph p) x).card ≤ d) (s : ℕ) (e : E) :
    (L.forbidden s p e).card ≤ 2 * (d+1)^s * d := by
  let g := L.graph p
  let W := ball g (g.left e) s ∪ ball g (g.right e) s
  have sub : L.forbidden s p e ⊆ W.biUnion (incident g) := by
    intro f hf
    have near : ¬g.Far s e f := (mem_filter.mp hf).2
    by_contra outside
    apply near
    intro x y l hx hy h
    by_contra! lt
    have inside : y ∈ W := by
      rcases hx with rfl | rfl
      · exact mem_union.mpr (.inl (mem_ball.mpr ⟨_,h,lt.le⟩))
      · exact mem_union.mpr (.inr (mem_ball.mpr ⟨_,h,lt.le⟩))
    exact outside (mem_biUnion.mpr ⟨y,inside,mem_filter.mpr ⟨mem_univ _,hy.imp Eq.symm Eq.symm⟩⟩)
  have few : W.card ≤ 2 * (d+1)^s := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ball_card degree s _) (ball_card degree s _))
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul W (incident g) d
    (fun x _ => degree x)).trans (Nat.mul_le_mul_right d few))

end Metric

variable {I : Type} [DecidableEq I] [Fintype I] {r s : ℕ}

def delta (r : ℕ) := 8 * (r + 1)
def radiusCost (r s : ℕ) := 2 * (delta r+1)^s * delta r

lemma degree_bound (p : Equiv.Perm (Edge I r)) (x : V I) :
    (incident ((lists I r).graph p) x).card ≤ delta r := by
  have sub : incident ((lists I r).graph p) x ⊆ starts r x ∪ (starts r x).image p.symm := by
    intro a ha
    rcases (mem_filter.mp ha).2 with h | h
    · exact mem_union.mpr (.inl (mem_starts.mpr h))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨p a,mem_starts.mpr h,p.symm_apply_apply a⟩))
  have n := card_starts r x
  have u := card_union_le (starts r x) ((starts r x).image p.symm)
  rw [card_image_of_injective _ p.symm.injective] at u
  apply (card_le_card sub).trans
  unfold delta
  omega

lemma ball_bound (s : ℕ) : (lists I r).ballBound s (radiusCost r s) :=
  fun p _ e _ => forbidden_bound _ _ (degree_bound p) _ e

omit [DecidableEq I] [Fintype I] in
def join_perm (P : Raw I r) : Equiv.Perm (Edge I r) where
  toFun a := slot a.1 a.2.1 (P a.1 a.2.1 a.2.2)
  invFun a := slot a.1 a.2.1 ((P a.1 a.2.1).symm a.2.2)
  left_inv := by rintro ⟨i,j,x⟩; simp [slot]; exact (P i j).symm_apply_apply _
  right_inv := by rintro ⟨i,j,x⟩; simp [slot]; exact (P i j).apply_symm_apply _

lemma network_degree (P : Raw I r) (x : V I) :
    (incident (network P) x).card ≤ delta r := degree_bound (join_perm P) x

lemma network_ball (P : Raw I r) (x : V I) (s : ℕ) :
    (ball (network P) x s).card ≤ (8 * (r+1)+1)^s := ball_card (network_degree P) s x

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## An explicit amount of room for the two union bounds -/

variable {m r s : ℕ}

def oldBound (s : ℕ) : ℕ := 2 * (s + 1)

def pathFactor (r s : ℕ) : ℕ := oldBound s ^ 3 * (4 * delta r) ^ s

/-- The single inequality m ≥ (100(r+1))^s will imply these estimates.
The last two are the budgets for the short-walk and expansion counts. -/
structure Room (m r s : ℕ) : Prop where
  long : 2 ≤ s
  large : 200 ^ 5 ≤ m
  cost : 20 * (radiusCost r s + 1) ≤ m
  steps : radiusCost r s + s + 2 ≤ m
  paths : 4 * (s+1) * pathFactor r s ≤ m
  rows : 4 * (r+1) ≤ m

lemma poly_exp {n : ℕ} (h : 64 ≤ n) : 1024*(n+1)^4 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have scaled := Nat.pow_le_pow_left
      (show 10 * (n+1+1) ≤ 11 * (n+1) by omega) 4
    rw [mul_pow,mul_pow] at scaled
    have step : (n+1+1)^4 ≤ 2 * (n+1)^4 := by omega
    rw [pow_succ]
    calc
      _ ≤ 1024*(2*(n+1)^4) := Nat.mul_le_mul_left _ step
      _ = 1024*(n+1)^4*2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem room (hs : 64 ≤ s) (hr : r ≤ s) (hm : (100 * (r+1))^s ≤ m) :
    Room m r s := by
  let Z := (32*(r+1))^s
  have big : 1024 * (s+1)^4 * Z ≤ m := by
    calc
      _ ≤ 2^s * Z := Nat.mul_le_mul_right _ (poly_exp hs)
      _ = (2*(32*(r+1)))^s := (mul_pow _ _ _).symm
      _ ≤ (100*(r+1))^s := Nat.pow_le_pow_left (by omega) _
      _ ≤ m := hm
  have sz : 1 ≤ Z := Nat.one_le_pow _ _ (by omega)
  have one : s+1 ≤ (s+1)^4 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < s+1 by omega) (by decide : 1 ≤ 4))
  have base : s+1 ≤ (s+1)^4 * Z :=
    one.trans (Nat.le_mul_of_pos_right _ sz)
  have cost : radiusCost r s ≤ 16 * ((s+1)^4 * Z) := by
    have pow : (delta r+1)^s ≤ Z := Nat.pow_le_pow_left (by unfold delta; omega) _
    calc
      _ ≤ 2 * Z * (8 * (s+1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ pow)
        (by unfold delta; omega)
      _ = 16 * ((s+1) * Z) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ one)
  rw [mul_assoc] at big
  refine ⟨by omega, ?_, by omega, by omega, ?_, by omega⟩
  · calc
      _ ≤ 100^6 := by norm_num
      _ ≤ 100^s := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (100*(r+1))^s := Nat.pow_le_pow_left (by omega) _
      _ ≤ m := hm
  · unfold pathFactor oldBound
    rw [show 4*delta r = 32*(r+1) by unfold delta; ring]
    calc
      _ = 32 * ((s+1)^4 * Z) := by unfold Z; ring
      _ ≤ _ := by omega

open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I]

/-- All realizations of girth strictly greater than s. -/
noncomputable def sample (I : Type) [DecidableEq I] [Fintype I] (r s : ℕ) :=
  (lists I r).pool.filter (fun p => ((lists I r).graph p).Clear s)

lemma mem_sample {p : Equiv.Perm (Edge I r)} :
    p ∈ sample I r s ↔ Permutes p ∧ ((lists I r).graph p).Clear s := by
  simp [sample]

lemma sample_nonempty (h : Room (Fintype.card I) r s) : (sample I r s).Nonempty := by
  have long (e : Edge I r) (_ : e ∈ (lists I r).movable) :
      radiusCost r s < ((lists I r).group e).card := by
    change radiusCost r s < (group e).card
    rw [card_group]
    have := h.steps
    omega
  obtain ⟨p,hp,good⟩ := (lists I r).exists_clear (fixed_clear s) (ball_bound s) long
  exact ⟨p,mem_filter.mpr ⟨hp,good⟩⟩

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## Finite conditional counts

The sample is never replaced by an independent product sample.
In particular every denominator below allows for the girth condition.
-/

open scoped Classical

/-- A union bound after clearing a common denominator. -/
lemma scaled_cover {α β : Type} (X : Finset α) (Y : Finset β) (U : β → Finset α)
    {d b : ℕ} (cover : ∀ x ∈ X, ∃ y ∈ Y, x ∈ U y)
    (each : ∀ y ∈ Y, (U y).card * d ≤ b) : X.card * d ≤ Y.card * b := by
  have sub : X ⊆ Y.biUnion U := fun x hx => mem_biUnion.mpr (cover x hx)
  calc
    _ ≤ (∑ y ∈ Y, (U y).card) * d :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ _ := by
      rw [sum_mul, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum each

variable {I : Type} [DecidableEq I] [Fintype I] {r s : ℕ}

abbrev Outcome (I : Type) (r : ℕ) := Equiv.Perm (Edge I r)

/-- Members of the sample agreeing with a given partial exposure. -/
noncomputable def posterior (s : ℕ) (A : Finset (Edge I r)) (τ : Edge I r → Edge I r) :=
  (lists I r).conditioned s A τ

lemma mem_post {p : Outcome I r} {A : Finset (Edge I r)} {τ : Edge I r → Edge I r} :
    p ∈ posterior s A τ ↔ p ∈ sample I r s ∧ ∀ e ∈ A, p e = τ e := by
  simp only [posterior,Lists.conditioned,mem_filter,sample,and_assoc]

lemma post_empty (τ : Edge I r → Edge I r) :
    posterior s ∅ τ = sample I r s := by
  ext
  simp [mem_post]

lemma post_insert (s : ℕ) {A : Finset (Edge I r)} (τ : Edge I r → Edge I r)
    {e : Edge I r} (y : Edge I r) (free : e ∉ A) :
    posterior s (insert e A) (Function.update τ e y) =
      (posterior s A τ).filter (fun p => p e = y) := by
  ext p
  rw [mem_post,mem_filter,mem_post]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨⟨hp,fun a ha => ?_⟩,?_⟩
    · have ne : a ≠ e := fun eq => free (eq ▸ ha)
      simpa [Function.update_of_ne ne] using h a (mem_insert_of_mem ha)
    · simpa using h e (mem_insert_self _ _)
  · rintro ⟨⟨hp,h⟩,hy⟩
    refine ⟨hp,fun a ha => ?_⟩
    by_cases eq : a = e
    · subst a; simpa using hy
    · rw [Function.update_of_ne eq]
      exact h a ((mem_insert.mp ha).resolve_left eq)

def available (m r s : ℕ) : ℕ := (m-1)*2 - radiusCost r s

/-- One requested partner, with at most |A| partners already prescribed. -/
lemma next_count (s : ℕ) {A : Finset (Edge I r)} (τ : Edge I r → Edge I r)
    {e : Edge I r} (y : Edge I r) (free : e ∉ A) :
    (posterior s (insert e A) (Function.update τ e y)).card *
      (available (Fintype.card I) r s - A.card) ≤ (posterior s A τ).card := by
  rw [post_insert s τ y free]
  have h := (lists I r).conditional_count (ball_bound s) A τ e y free (all_movable e)
  refine le_trans (Nat.mul_le_mul_left _ ?_) h
  change available (Fintype.card I) r s - A.card ≤
    (group e).card - (group e ∩ A).card - radiusCost r s
  rw [card_group,available]
  have := card_le_card (inter_subset_right (s₁:=group e) (s₂:=A))
  omega

lemma short_next (h : Room (Fintype.card I) r s) {A : Finset (Edge I r)}
    (short : A.card ≤ s) (τ : Edge I r → Edge I r) {e : Edge I r}
    (y : Edge I r) (free : e ∉ A) :
    (posterior s (insert e A) (Function.update τ e y)).card *
      Fintype.card I ≤ (posterior s A τ).card := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) (next_count s τ y free)
  unfold available
  have := h.steps
  omega

lemma desc_peel (m n : ℕ) : m.descFactorial (n+1) = m * (m-1).descFactorial n := by
  cases m with
  | zero => rw [Nat.zero_descFactorial_succ,zero_mul]
  | succ m => exact Nat.succ_descFactorial_succ m n

/-- Count injections from a prescribed set of sources to a prescribed
target set. Previous exposures are allowed and need not be feasible. -/
lemma count_into_falling (s : ℕ) (A F X : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (dis : Disjoint F A) :
    ((posterior s A τ).filter (fun p => ∀ e ∈ F, p e ∈ X)).card *
      (available (Fintype.card I) r s - A.card).descFactorial F.card ≤
      (posterior s A τ).card * X.card.descFactorial F.card := by
  induction F using Finset.induction_on generalizing A X τ with
  | empty => simp
  | @insert e F he ih =>
    have free : e ∉ A := disjoint_left.mp dis (mem_insert_self _ _)
    have next : Disjoint F (insert e A) := by
      apply disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp hb with rfl|h
      · exact he ha
      exact disjoint_left.mp dis (mem_insert_of_mem ha) h
    let U := fun y => (posterior s (insert e A) (Function.update τ e y)).filter
      (fun p => ∀ a ∈ F, p a ∈ X.erase y)
    rw [card_insert_of_notMem he, desc_peel,desc_peel X.card,
      mul_left_comm (posterior s A τ).card X.card]
    refine scaled_cover _ X U ?_ ?_
    · intro p hp
      obtain ⟨hpost,hX⟩ := mem_filter.mp hp
      refine ⟨p e,hX e (mem_insert_self _ _),mem_filter.mpr ⟨?_,fun a ha => ?_⟩⟩
      · rw [post_insert _ _ _ free]
        exact mem_filter.mpr ⟨hpost,rfl⟩
      · refine mem_erase.mpr ⟨fun eq => he (p.injective eq ▸ ha),hX a (mem_insert_of_mem ha)⟩
    · intro y hy
      have step := ih (insert e A) (X.erase y) (Function.update τ e y) next
      rw [card_insert_of_notMem free,card_erase_of_mem hy,← Nat.sub_sub] at step
      let m := available (Fintype.card I) r s - A.card
      change (U y).card * (m * (m-1).descFactorial F.card) ≤ _
      calc
        _ = (U y).card * (m-1).descFactorial F.card * m := by ring
        _ ≤ _ := (Nat.mul_le_mul_right m step).trans (by
          rw [mul_right_comm]
          exact Nat.mul_le_mul_right _ (next_count s τ y free))

lemma count_into (s : ℕ) (F X : Finset (Edge I r)) :
    ((sample I r s).filter (fun p => ∀ e ∈ F, p e ∈ X)).card *
      (available (Fintype.card I) r s).choose F.card ≤
      (sample I r s).card * X.card.choose F.card := by
  have h := count_into_falling s ∅ F X id (disjoint_empty_right _)
  rw [post_empty,card_empty,Nat.sub_zero,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc,← mul_assoc,
      mul_comm _ (F.card.factorial),mul_comm (sample I r s).card (F.card.factorial),
      mul_assoc,mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-!
## Integer estimates for the expansion probability

Only finite counts are used. We extract a fourth power of m from
each bad-set estimate. This suffices to sum over all sizes and rows.
-/

section Numerical

/-- A single term of Vandermonde's sum. -/
lemma choose_mixed (m n k l : ℕ) :
    m.choose k * n.choose l ≤ (m+n).choose (k+l) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right, one_mul,zero_add]
      exact Nat.choose_le_choose _ (by omega)
    | succ k =>
      rw [Nat.choose_succ_succ,add_mul,Nat.succ_add, Nat.succ_add,Nat.choose_succ_succ]
      exact Nat.add_le_add (ih k) (by simpa only [Nat.succ_add] using ih (Nat.succ k))

/-- Standard binomial lower bound in denominator-free form. -/
lemma pow_le_choose {m t : ℕ} (h : t ≤ m) :
    m^t ≤ t^t * m.choose t := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      have le : t ≤ m := by omega
      have pos : 0 < t^t := by cases t <;> simp
      have aux : ((m+1)*t)^t ≤ ((t+1)*m)^t :=
        Nat.pow_le_pow_left (by nlinarith) _
      rw [mul_pow,mul_pow] at aux
      apply Nat.le_of_mul_le_mul_right _ pos
      calc
        _ = (m+1) * ((m+1)^t * t^t) := by ring
        _ ≤ (m+1) * ((t+1)^t * (t^t * m.choose t)) :=
          Nat.mul_le_mul_left _ (aux.trans (Nat.mul_le_mul_left _ (ih le)))
        _ = (t+1)^t * ((m+1) * m.choose t) * t^t := by ring
        _ = _ := by rw [Nat.add_one_mul_choose_eq]; ring

/-- Raising a rational comparison to a fixed positive power permits a
change of exponent without introducing a real power or a logarithm. -/
lemma power_trade {a b c d u v t j : ℕ} (hu : 0 < u) (dc : d ≤ c)
    (scale : v*t ≤ u*j) (h : a^u * d^v ≤ b^u * c^v) :
    a^t * d^j ≤ b^t * c^j := by
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le scale
  apply (Nat.pow_le_pow_iff_left hu.ne').mp
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm t u,mul_comm j u,hw,pow_add,pow_add,← mul_assoc,← mul_assoc,
    pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h t) (Nat.pow_le_pow_left dc w)

/-- The weighted binomial theorem gives choose(2t,b) ≤ (7/6)^t
for b at most one percent of t. -/
lemma tiny_choose {b t : ℕ} (hb : 100*b ≤ t) : (2*t).choose b * 6^t ≤ 7^t := by
  have term : 32^(2*t-b) * (2*t).choose b ≤ 33^(2*t) := by
    rw [show 33 = (1+32:ℕ) by decide,add_pow]
    simpa only [one_pow,one_mul,Nat.cast_id] using
      (single_le_sum (f := fun j => (1:ℕ)^j * 32^(2*t-j) * (2*t).choose j)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : b < 2*t+1)))
  have comp : ((33^2)*6)^t * 32^b ≤ ((32^2)*7)^t := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 40*b ≤ t by omega)
    rw [hu,pow_add,pow_add, pow_mul,pow_mul]
    calc
      _ = (((33^2)*6)^40*32)^b * ((33^2)*6)^u := by rw [mul_pow (((33:ℕ)^2*6)^40) 32 b]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _)
        (Nat.pow_le_pow_left (by norm_num) _)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (32:ℕ)^(2*t))
  calc
    _ = (32^(2*t-b) * (2*t).choose b) * 6^t * 32^b := by
      conv_lhs => rw [show 2*t = (2*t-b)+b by omega, pow_add]
      rw [Nat.sub_add_cancel (by omega : b ≤ 2*t)]
      ring
    _ ≤ 33^(2*t) * 6^t * 32^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ term)
    _ ≤ _ := by rw [pow_mul,pow_mul,← mul_pow,← mul_pow]; exact comp

/-- Saving a fourth power while summing over the two sets of positions. -/
lemma polynomial_cost {t : ℕ} (ht : 100 ≤ t) : 16*t^4 * 3^t ≤ 4^t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have aux := Nat.pow_le_pow_left (show 100*(t+1) ≤ 101*t by omega) 4
    rw [mul_pow,mul_pow] at aux
    have step : (t+1)^4*3 ≤ t^4 * 4 := by omega
    rw [pow_succ,pow_succ]
    calc
      _ = 16 * ((t+1)^4*3) * 3^t := by ring
      _ ≤ 16 * (t^4*4) * 3^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ step)
      _ = 16 * t^4 * 3^t * 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma position_cost {t b : ℕ} (ht : 100 ≤ t) (hb : 100*b ≤ t) :
    16*t^4 * ((2*t).choose b)^2 * 10^(t-b-4) ≤ 19^(t-b-4) := by
  have trade : (4 * 7^2)^t * 10^(t-b-4) ≤ (3 * 6^2)^t * 19^(t-b-4) :=
    power_trade (u:=20) (v:=19) (by decide) (by decide) (by omega) (by norm_num)
  have hc := Nat.pow_le_pow_left (tiny_choose hb) 2
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm t 2, pow_mul,pow_mul] at hc
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 * (6:ℕ)^2)^t)
  calc
    _ = (16*t^4*3^t) * ((2*t).choose b ^ 2 * (6^2)^t) * 10^(t-b-4) := by
      rw [mul_pow]; ring
    _ ≤ 4^t * (7^2)^t * 10^(t-b-4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (polynomial_cost ht) hc)
    _ ≤ _ := by rw [← mul_pow]; exact trade

end Numerical
end LargeTransversals.Aux

namespace LargeTransversals.Aux

lemma choose_margin {m M t b : ℕ} (large : 200^5 ≤ m) (space : 19*m ≤ 20*M)
    (small : 2*t ≤ m) (ht : 5 ≤ t) (hb : 100*b ≤ t) :
    m^4 * ((2*t).choose b)^2 ≤ M.choose (t-b) := by
  have q : t-b ≤ M := by omega
  have tq : M^(t-b) ≤ t^(t-b) * M.choose (t-b) :=
    (pow_le_choose q).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  have hm : m ≤ 2*M := by omega
  have tpos : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^(t-b))
  refine le_trans ?_ tq
  by_cases long : 100 ≤ t
  · let z := t-b-4
    have eq : t-b = 4+z := by unfold z; omega
    have comp : 19*t ≤ 10*M := by omega
    have hc : 16*t^4 * ((2*t).choose b)^2 * 10^z ≤ 19^z := position_cost long hb
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 16*10^z)
    calc
      _ = (16*t^4 * ((2*t).choose b)^2 * 10^z) * t^z * m^4 := by
        rw [eq,pow_add]; ring
      _ ≤ 19^z * t^z * m^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = (19*t)^z * m^4 := by rw [mul_pow]
      _ ≤ (10*M)^z * (2*M)^4 := Nat.mul_le_mul
        (Nat.pow_le_pow_left comp _) (Nat.pow_le_pow_left hm _)
      _ = _ := by rw [eq,pow_add,mul_pow,mul_pow]; ring
  · have bz : b = 0 := by omega
    rw [bz,Nat.sub_zero,Nat.choose_zero_right,one_pow,mul_one]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^t)
    calc
      _ = (2*t)^t * m^4 := by rw [mul_pow]; ring
      _ ≤ 200^t * m^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (200^5)^(t-4) * m^4 := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ m^(t-4) * m^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large _)
      _ = m^t := by rw [← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ t)]
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hm _

/-- Union bound over the vertex set and over the prescribed positions
needed to witness a failed cut. -/
theorem expansion_estimate {m K t b : ℕ} (large : 200^5 ≤ m)
    (space : 20*(K+1) ≤ m) (small : 2*t ≤ m-1) (ht : 5 ≤ t) (hb : 100*b ≤ t) :
    m^4 * ((m-1).choose t * ((2*t).choose b)^2) ≤ ((m-1)*2-K).choose (2*t-b) := by
  have bound : m^4 * ((2*t).choose b)^2 ≤ (m-1-K).choose (t-b) :=
    choose_margin large (by omega) (by omega) ht hb
  calc
    _ = (m-1).choose t * (m^4 * ((2*t).choose b)^2) := by ring
    _ ≤ (m-1).choose t * (m-1-K).choose (t-b) := Nat.mul_le_mul_left _ bound
    _ ≤ ((m-1)+(m-1-K)).choose (t+(t-b)) := choose_mixed _ _ _ _
    _ = _ := by rw [show m-1+(m-1-K) = (m-1)*2-K by omega,
      show t+(t-b) = 2*t-b by omega]

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## Expansion, first part: count all certificates of failed cuts -/

open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I] {r s t : ℕ}

/-- Left-hand positions belonging to a given vertex set in a row.
The right-hand positions are indexed by the same set. -/
def positions (i : I) (j : Option (Fin r)) (S : Finset (Vi i)) : Finset (Edge I r) :=
  (S ×ˢ univ).image (slot i j)

omit [Fintype I] in
lemma positions_card (i : I) (j : Option (Fin r)) (S : Finset (Vi i)) :
    (positions i j S).card = 2 * S.card := by
  rw [positions, card_image_of_injective _ (slot_inj i j), card_product,
    card_univ,Fintype.card_bool,mul_comm]

/-- Number of sources whose partners are required to be in the set. -/
def need (t : ℕ) := 2*t - t/100

noncomputable def failuresFor (s : ℕ) (i : I) (j : Option (Fin r)) (S : Finset (Vi i)) :=
  let X := positions i j S
  (X.powersetCard (need S.card)).biUnion fun F =>
    (sample I r s).filter fun p => ∀ e ∈ F, p e ∈ X

lemma for_count (s : ℕ) (i : I) (j : Option (Fin r)) (S : Finset (Vi i)) :
    (failuresFor s i j S).card * (available (Fintype.card I) r s).choose (need S.card) ≤
      (2*S.card).choose (S.card/100) *
        ((sample I r s).card * (2*S.card).choose (S.card/100)) := by
  let X := positions i j S
  let T := X.powersetCard (need S.card)
  let U (F : Finset (Edge I r)) :=
    (sample I r s).filter fun p => ∀ e ∈ F, p e ∈ X
  have m : X.card.choose (need S.card) = (2*S.card).choose (S.card/100) := by
    rw [positions_card, need, Nat.choose_symm (by omega : S.card/100 ≤ 2*S.card)]
  have size : T.card = (2*S.card).choose (S.card/100) := by
    rw [card_powersetCard]; exact m
  calc
    _ ≤ T.card * ((sample I r s).card * (2*S.card).choose (S.card/100)) := by
      apply scaled_cover _ T U (fun _ h => mem_biUnion.mp h)
      intro F hF
      have h := count_into s F X
      rw [(mem_powersetCard.mp hF).2,m] at h
      exact h
    _ = _ := by rw [size]

noncomputable def failuresAt (s : ℕ) (i : I) (j : Option (Fin r)) (t : ℕ) :=
  (univ.powersetCard t).biUnion (failuresFor s i j)

/-- At each fixed size in one row the bad fraction is at most m⁻⁴. -/
lemma at_count (room : Room (Fintype.card I) r s) (i : I) (j : Option (Fin r))
    (min : 5 ≤ t) (max : 2*t ≤ Fintype.card I - 1) :
    (failuresAt s i j t).card * Fintype.card I ^ 4 ≤ (sample I r s).card := by
  let T := (univ : Finset (Vi i)).powersetCard t
  let C := (2*t).choose (t/100)
  let q := (available (Fintype.card I) r s).choose (need t)
  have bound : (failuresAt s i j t).card * q ≤
      (Fintype.card I - 1).choose t * (C * ((sample I r s).card * C)) := by
    have sz : T.card = (Fintype.card I - 1).choose t := by
      rw [card_powersetCard,card_univ,card_Vi]
    rw [← sz]
    apply scaled_cover _ T (failuresFor s i j) (fun _ h => mem_biUnion.mp h)
    intro S hS
    have h := for_count s i j S
    rw [(mem_powersetCard.mp hS).2] at h
    exact h
  have margin : (Fintype.card I)^4 * ((Fintype.card I - 1).choose t * C^2) ≤ q :=
    expansion_estimate room.large room.cost max min (by omega)
  have pos : 0 < q := by
    apply Nat.choose_pos
    unfold need available
    have := room.cost
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (failuresAt s i j t).card * q * (Fintype.card I)^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ bound).trans (by
      calc
        _ = (sample I r s).card *
            ((Fintype.card I)^4 * ((Fintype.card I - 1).choose t * C^2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ margin)

def checks (I : Type) [Fintype I] (r : ℕ) : Finset (I × Option (Fin r) × ℕ) :=
  univ ×ˢ univ ×ˢ ((range (Fintype.card I)).filter fun t => 5 ≤ t ∧ 2*t ≤ Fintype.card I - 1)

noncomputable def cutFailures (I : Type) [DecidableEq I] [Fintype I] (r s : ℕ) :=
  (checks I r).biUnion fun z => failuresAt s z.1 z.2.1 z.2.2

/-- Expansion failures use at most a quarter of the sample. -/
theorem cut_count (room : Room (Fintype.card I) r s) :
    (cutFailures I r s).card * 4 ≤ (sample I r s).card := by
  have fail : (cutFailures I r s).card * (Fintype.card I)^4 ≤
      (checks I r).card * (sample I r s).card := by
    apply scaled_cover _ (checks I r) (fun z => failuresAt s z.1 z.2.1 z.2.2)
      (fun _ h => mem_biUnion.mp h)
    rintro ⟨i,j,t⟩ hz
    have mask := (mem_filter.mp (mem_product.mp (mem_product.mp hz).2).2).2
    exact at_count room i j mask.1 mask.2
  have size : (checks I r).card * 4 ≤ (Fintype.card I)^4 := by
    rw [checks,card_product,card_product,card_univ,card_univ,Fintype.card_option,Fintype.card_fin]
    have cap := card_filter_le (range (Fintype.card I))
      (fun t => 5 ≤ t ∧ 2*t ≤ Fintype.card I - 1)
    rw [card_range] at cap
    calc
      _ ≤ Fintype.card I * ((r+1) * Fintype.card I) * 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap))
      _ = (Fintype.card I)^2 * (4*(r+1)) := by ring
      _ ≤ (Fintype.card I)^2 * (Fintype.card I) := Nat.mul_le_mul_left _ room.rows
      _ = (Fintype.card I)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by have := room.rows; omega) (by decide)
  have pos : 0 < Fintype.card I := by have := room.rows; omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (Fintype.card I)^4)
  calc
    _ = (cutFailures I r s).card * (Fintype.card I)^4 * 4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right 4 fail).trans (by
      rw [mul_comm (checks I r).card, mul_assoc]
      exact Nat.mul_le_mul_left _ size)

end LargeTransversals.Aux

end
