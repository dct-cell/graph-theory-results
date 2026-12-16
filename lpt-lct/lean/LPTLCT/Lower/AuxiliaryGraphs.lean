module

public import LPTLCT.Lower.Expansion
public import Mathlib.Data.Fintype.Perm

@[expose] public section

section

namespace LargeTransversals.Aux
open Finset Switching

/-!
We first construct a permutation whose projected arrows have the required
geometric properties. Reconnecting incoming stubs at the same vertex,
while leaving their projected arrows unchanged, produces the Euler tour.
-/

open scoped Classical

section Orbit

variable {α : Type} [Fintype α]

/-- Forward orbit under a finite permutation. -/
noncomputable def orbit (p : Equiv.Perm α) (x : α) : Finset α :=
  univ.filter (fun y => ∃ n : ℕ, p^[n] x = y)

variable {p : Equiv.Perm α} {x y z : α}

lemma mem_orbit : y ∈ orbit p x ↔ ∃ n : ℕ, p^[n] x = y :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma in_orbit (p : Equiv.Perm α) (x : α) : x ∈ orbit p x :=
  mem_orbit.mpr ⟨0,rfl⟩

lemma orbit_trans (h : y ∈ orbit p x) (h' : z ∈ orbit p y) : z ∈ orbit p x := by
  obtain ⟨n,rfl⟩ := mem_orbit.mp h
  obtain ⟨m,rfl⟩ := mem_orbit.mp h'
  exact mem_orbit.mpr ⟨m+n,Function.iterate_add_apply _ _ _ _⟩

lemma step_orbit (h : y ∈ orbit p x) : p y ∈ orbit p x :=
  orbit_trans h (mem_orbit.mpr ⟨1,rfl⟩)

variable [DecidableEq α]

lemma orbit_closed (p : Equiv.Perm α) (x : α) : (orbit p x).image p = orbit p x :=
  eq_of_subset_of_card_le (image_subset_iff.mpr fun _ h => step_orbit h)
    (card_image_of_injective _ p.injective).ge

lemma orbit_rev (h : y ∈ orbit p x) : x ∈ orbit p y := by
  obtain ⟨n,hn⟩ := mem_orbit.mp h
  suffices ∀ m : ℕ, p^[m] x ∈ orbit p y → x ∈ orbit p y from
    this n (hn.symm ▸ in_orbit p y)
  intro m
  induction m with
  | zero => exact id
  | succ m ih =>
    intro hm
    rw [Function.iterate_succ_apply', ← orbit_closed p y] at hm
    obtain ⟨z,hz,eq⟩ := mem_image.mp hm
    exact ih (p.injective eq ▸ hz)

/-- Exchanging the two arrival labels from different orbits strictly
increases the first orbit. -/
lemma merge_orbits (ha : y ∈ orbit p x) (hb : z ∉ orbit p x) :
    (orbit p x).card < (orbit (p.trans (Equiv.swap y z)) x).card := by
  let q := p.trans (Equiv.swap y z)
  have old : orbit p x ⊆ orbit q y := by
    intro w hw
    obtain ⟨n,rfl⟩ := mem_orbit.mp (orbit_trans (orbit_rev ha) hw)
    clear hw
    induction n with
    | zero => exact in_orbit _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : p (p^[n] y) = y
      · rw [h]; exact in_orbit _ _
      have hz : p (p^[n] y) ≠ z := by
        intro eq
        exact hb (eq ▸ step_orbit (orbit_trans ha (mem_orbit.mpr ⟨n,rfl⟩)))
      simpa only [q,Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h hz]
        using step_orbit ih
  have sub : orbit q y ⊆ orbit q x := fun _ h =>
    orbit_trans (orbit_rev (old (in_orbit p x))) h
  have hy : y ∈ (orbit p x).image p := by rw [orbit_closed]; exact ha
  obtain ⟨w,hw,eq⟩ := mem_image.mp hy
  have hz : z ∈ orbit q x := sub (by
    simpa only [q,Equiv.trans_apply,eq,Equiv.swap_apply_left] using step_orbit (old hw))
  exact card_lt_card ⟨fun _ h => sub (old h), fun rev => hb (rev hz)⟩

end Orbit

section Euler

variable {I : Type} [DecidableEq I] [Fintype I] {i : I}
variable {p : Equiv.Perm (Visit i)}

def Expands (p : Equiv.Perm (Visit i)) : Prop :=
  ∀ S : Finset (Vi i), 2 * S.card ≤ Fintype.card (Vi i) →
    S.card ≤ 100 * (Tours.leaving (arcs p univ) S).card

lemma no_closed_cut (expand : Expands p) (S : Finset (Vi i))
    (closed : ∀ a : Visit i, a.1 ∈ S ↔ (p a).1 ∈ S) : S = ∅ ∨ S = univ := by
  have aux : ∀ U : Finset (Vi i), 2 * U.card ≤ Fintype.card (Vi i) →
      (∀ a : Visit i, a.1 ∈ U ↔ (p a).1 ∈ U) → U = ∅ := by
    intro U half hu
    have le := expand U half
    have eq : Tours.leaving (arcs p univ) U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨edge,src,dst⟩ := mem_filter.mp he
      rcases mem_union.mp edge with h | h
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h
        exact dst ((hu a).mp src)
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h
        exact dst ((hu a).mpr src)
    rw [eq,card_empty,Nat.mul_zero] at le
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero le)
  by_cases small : 2 * S.card ≤ Fintype.card (Vi i)
  · exact .inl (aux S small closed)
  have eq := aux Sᶜ (by rw [Finset.card_compl]; omega)
    (fun a => by simp only [mem_compl,closed a])
  right
  exact eq_univ_of_forall fun v => by
    by_contra no
    have : v ∈ Sᶜ := mem_compl.mpr no
    rw [eq] at this
    exact notMem_empty _ this

/-- Preserve all edge labels and projected endpoints while joining the orbits. -/
theorem euler_perm (p : Equiv.Perm (Visit i)) (expand : Expands p) :
    ∃ q : Equiv.Perm (Visit i), (∀ a, (q a).1 = (p a).1) ∧
      ∀ x y, ∃ n : ℕ, q^[n] x = y := by
  cases isEmpty_or_nonempty (Visit i) with
  | inl hempty => exact ⟨p,fun _ => rfl, fun x => isEmptyElim x⟩
  | inr hn =>
    obtain ⟨x⟩ := hn
    let pool := univ.filter (fun q : Equiv.Perm (Visit i) => ∀ a, (q a).1 = (p a).1)
    obtain ⟨q,hq,best⟩ := exists_max_image pool (fun q => (orbit q x).card)
      ⟨p,mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩⟩
    have keep := (mem_filter.mp hq).2
    have sat : ∀ a ∈ orbit q x, ∀ b : Visit i, a.1 = b.1 → b ∈ orbit q x := by
      intro a ha b eq
      by_contra hb
      have mem : q.trans (Equiv.swap a b) ∈ pool := by
        refine mem_filter.mpr ⟨mem_univ _,fun u => ?_⟩
        rw [← keep, Equiv.trans_apply,Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1, eq]
        · rw [h2, eq]
        · rfl
      exact (Nat.not_lt.mpr (best _ mem)) (merge_orbits ha hb)
    let S := (orbit q x).image Prod.fst
    have whole (a : Visit i) : a.1 ∈ S ↔ a ∈ orbit q x := by
      refine ⟨fun ha => ?_, fun ha => mem_image.mpr ⟨a,ha,rfl⟩⟩
      obtain ⟨b,hb,eq⟩ := mem_image.mp ha
      exact sat b hb a eq
    have inv (a : Visit i) : a.1 ∈ S ↔ (p a).1 ∈ S := by
      rw [← keep,whole,whole]
      refine ⟨step_orbit,fun h => ?_⟩
      rw [← orbit_closed] at h
      obtain ⟨b,hb,eq⟩ := mem_image.mp h
      exact q.injective eq ▸ hb
    have all : S = univ := (no_closed_cut expand S inv).resolve_left
      (nonempty_iff_ne_empty.mp ⟨_,(whole x).mpr (in_orbit _ _)⟩)
    have yes (a : Visit i) : a ∈ orbit q x := (whole a).mp (all.symm ▸ mem_univ _)
    exact ⟨q,keep, fun a b => mem_orbit.mp (orbit_trans (orbit_rev (yes a)) (yes b))⟩

end Euler

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## Expansion, second part: a failed cut supplies a counted certificate -/

open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I] {r s : ℕ} {P : Raw I r}

lemma arcs_ne (clear : (network P).Clear s) (long : 2 ≤ s)
    (i : I) (j : Option (Fin r)) {a : Vi i × Vi i}
    (ha : a ∈ arcs (P i j) univ) : a.1 ≠ a.2 := by
  rcases mem_union.mp ha with h|h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact fun eq => no_loop clear long (slot i j x) (congrArg Subtype.val eq)
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact fun eq => no_loop clear long (slot i j x) (congrArg Subtype.val eq.symm)

/-- No set of at most four vertices can violate the bound in a simple
four-regular row. -/
lemma failing_size (clear : (network P).Clear s) (long : 2 ≤ s)
    (i : I) (j : Option (Fin r)) (S : Finset (Vi i))
    (fail : 100 * (Tours.leaving (arcs (P i j) univ) S).card < S.card) :
    5 ≤ S.card := by
  by_contra! small
  let A := arcs (P i j) univ
  have empty : (Tours.leaving A S).card = 0 := by unfold A; omega
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
  have sub : (Tours.outgoing A v).card ≤ (S.erase v).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨edge,hsrc⟩ := mem_filter.mp ha
      have ne : a.2 ≠ v := hsrc ▸ (arcs_ne clear long i j edge).symm
      refine mem_erase.mpr ⟨ne,?_⟩
      by_contra out
      have bad : a ∈ Tours.leaving A S := mem_filter.mpr ⟨edge,hsrc.symm ▸ hv,out⟩
      exact (Nat.not_lt.mpr empty.le) (card_pos.mpr ⟨a,bad⟩)
    · intro a ha b hb eq
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq
  rw [arcs_regular clear long i j,card_erase_of_mem hv] at sub
  omega

/-- Count left slots staying in S, estimating the other left slots
by the undirected cut with both orientations present. -/
lemma enough_slots (clear : (network P).Clear s) (long : 2 ≤ s)
    (i : I) (j : Option (Fin r)) (S : Finset (Vi i))
    (fail : 100 * (Tours.leaving (arcs (P i j) univ) S).card < S.card) :
    need S.card ≤ (((S ×ˢ univ).filter (fun a : Visit i => (P i j a).1 ∈ S)).image
      (slot i j)).card := by
  let T : Finset (Visit i) := S ×ˢ univ
  have leak : (T.filter (fun a => (P i j a).1 ∉ S)).card ≤
      (Tours.leaving (arcs (P i j) univ) S).card := by
    apply card_le_card_of_injOn (fun a => (a.1, (P i j a).1))
    · intro a ha
      obtain ⟨src,dst⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image.mpr ⟨a,mem_univ _,rfl⟩)),
        (mem_product.mp src).1,dst⟩
    · exact (simple_arcs clear long i j).1.injOn
  have split := card_filter_add_card_filter_not (s:=T) (fun a => (P i j a).1 ∈ S)
  have n : T.card = 2 * S.card := by
    rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  rw [card_image_of_injective _ (slot_inj _ _)]
  change need S.card ≤ (T.filter (fun a => (P i j a).1 ∈ S)).card
  unfold need
  omega

theorem expands_of_not_failure (room : Room (Fintype.card I) r s)
    {p : Outcome I r} (hp : p ∈ sample I r s)
    (good : p ∉ cutFailures I r s)
    (split : ∀ i j x, p (slot i j x) = slot i j (P i j x))
    (i : I) (j : Option (Fin r)) : Expands (P i j) := by
  intro S half
  by_contra! fail
  apply good
  have clear := (mem_sample.mp hp).2
  rw [network_split split] at clear
  have min := failing_size clear room.long i j S fail
  rw [card_Vi] at half
  have check : (i,j,S.card) ∈ checks I r := by
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_filter.mpr ?_⟩⟩
    exact ⟨mem_range.mpr (by omega : S.card < Fintype.card I),min,half⟩
  refine mem_biUnion.mpr ⟨_,check,mem_biUnion.mpr ⟨S,mem_powersetCard.mpr
    ⟨subset_univ _,rfl⟩,?_⟩⟩
  obtain ⟨F,sub,sz⟩ := exists_subset_card_eq (enough_slots clear room.long i j S fail)
  have inside : F ⊆ positions i j S := sub.trans (image_subset_image (filter_subset _ _))
  refine mem_biUnion.mpr ⟨F,mem_powersetCard.mpr ⟨inside,sz⟩,mem_filter.mpr ⟨hp,?_⟩⟩
  intro e he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub he)
  rw [split]
  exact mem_image.mpr ⟨_,mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩,rfl⟩

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-!
## Exposing a trajectory in the conditioned finite sample

Every step sees at most one index not already present. A deficit d
means a loss of at least d compared with adding one new index per
step. Prefixes are recorded by a finite set of left positions and
their prescribed targets, even when some steps were taken backwards.
-/

open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I] {r s t d : ℕ}

def stock (p : Outcome I r) (l : List (Edge I r)) : Finset I :=
  l.toFinset.biUnion fun e => (pos e).val ∪ (pos (p e)).val

omit [Fintype I] in
lemma stock_cons (p : Outcome I r) (a : Edge I r) (l : List (Edge I r)) :
    stock p (a::l) = (pos a).val ∪ (pos (p a)).val ∪ stock p l := by
  rw [stock,List.toFinset_cons,biUnion_insert]; rfl

lemma stock_step {p : Outcome I r} {x y : V I} {e : Edge I r}
    (step : ((lists I r).graph p).step e x y) {U : Finset I} (hx : x.val ⊆ U)
    (l : List (Edge I r)) :
    U ∪ stock p (e::l) = U ∪ y.val ∪ stock p l := by
  have endpoints : (pos e).val ∪ (pos (p e)).val = x.val ∪ y.val := by
    change (pos e = x ∧ pos (p e) = y) ∨ (pos (p e) = x ∧ pos e = y) at step
    rcases step with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h']
    · rw [h,h',union_comm]
  rw [stock_cons,endpoints,← union_assoc,← union_assoc,union_eq_left.mpr hx]

/-- All continuations satisfying a stated deficit. No assumption is
made about the way in which the prescription A,τ was reached. -/
noncomputable def trails (s : ℕ) (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (x : V I) (U : Finset I) (t d : ℕ) : Finset (Outcome I r) :=
  (posterior s A τ).filter fun p => ∃ (z : V I) (l : List (Edge I r)),
    ((lists I r).graph p).Run x z l ∧ l.Nodup ∧ (∀ e ∈ l, e ∉ A) ∧ l.length = t ∧
    (U ∪ stock p l).card + d ≤ U.card + t

def nextLoss (U : Finset I) (y : V I) (d : ℕ) : ℕ :=
  if y.val ⊆ U then d else d+1

/-- A trajectory uses a still unexposed left position. -/
noncomputable def via (s : ℕ) (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (U : Finset I) (t d : ℕ) (y : V I) (e f : Edge I r) :=
  if e ∈ A then ∅ else
    trails s (insert e A) (Function.update τ e f) y (U ∪ y.val) t (nextLoss U y d)

/-- A first slot a can be used either on the left or on the right. -/
noncomputable def eitherWay (s : ℕ) (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (U : Finset I) (t d : ℕ) (a b : Edge I r) :=
  via s A τ U t d (pos b) a b ∪ via s A τ U t d (pos b) b a

noncomputable def choices (s : ℕ) (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (U : Finset I) (t d : ℕ) (a : Edge I r) :=
  (group a).biUnion (eitherWay s A τ U t d a)

lemma trail_cover {A : Finset (Edge I r)} {τ : Edge I r → Edge I r}
    {x : V I} {U : Finset I} (hx : x.val ⊆ U) :
    ∀ p ∈ trails s A τ x U (t+1) (d+1), ∃ a ∈ starts r x, p ∈ choices s A τ U t d a := by
  intro p hp
  obtain ⟨post,z,l,w,nd,free,len,loss⟩ := mem_filter.mp hp
  have rows := (mem_sample.mp (mem_post.mp post).1).1
  cases w with
  | nil => simp at len
  | @cons _ y _ e l step tail =>
    rw [List.nodup_cons] at nd
    rw [List.length_cons,Nat.succ.injEq] at len
    rw [stock_step step hx] at loss
    have exposed : e ∉ A := free e (by simp)
    have via_ok : p ∈ via s A τ U t d y e (p e) := by
      simp only [via,exposed,ite_false]
      refine mem_filter.mpr ⟨?_,z,l,tail,nd.2,?_,len,?_⟩
      · rw [post_insert _ _ _ exposed]
        exact mem_filter.mpr ⟨post,rfl⟩
      · intro b hb h
        rcases mem_insert.mp h with rfl|hA
        · exact nd.1 hb
        exact free b (List.mem_cons_of_mem _ hb) hA
      · unfold nextLoss
        split
        · have hu := card_le_card (subset_union_left (s₁:=U) (s₂:=y.val))
          omega
        · rename_i no
          have hu : U.card < (U ∪ y.val).card := by
            refine card_lt_card ⟨subset_union_left,fun rev => no ?_⟩
            exact subset_union_right.trans rev
          omega
    change (pos e = x ∧ pos (p e) = y) ∨ (pos (p e) = x ∧ pos e = y) at step
    rcases step with ⟨ha,hb⟩|⟨ha,hb⟩
    · refine ⟨e,mem_starts.mpr ha,mem_biUnion.mpr
        ⟨p e,mem_group.mpr (rows e),mem_union.mpr (.inl ?_)⟩⟩
      rw [hb]; exact via_ok
    · refine ⟨p e,mem_starts.mpr ha,mem_biUnion.mpr
        ⟨e,mem_group.mpr (rows e).symm,mem_union.mpr (.inr ?_)⟩⟩
      rw [hb]; exact via_ok

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-!
## Counting short trajectories with a prescribed loss of indices

There are O(m) ordinary partners and O(s) partners that introduce no
new index. Charging the two classes separately avoids a union bound
over the locations of the repeated indices.
-/

open scoped Classical

lemma two_class_bound {α β : Type} [DecidableEq α]
    (T : Finset β) (P : β → Prop) [DecidablePred P] (V : β → Finset α)
    {m B u C : ℕ} (pos : 0 < m) (size : T.card ≤ 2*m)
    (old : (T.filter P).card ≤ 2*B)
    (oldEach : ∀ b ∈ T, P b → (V b).card * u ≤ C)
    (freshEach : ∀ b ∈ T, ¬P b → (V b).card * u * m ≤ C*B) :
    (T.biUnion V).card * u ≤ 4 * C * B := by
  let A := T.filter P
  let D := T.filter (fun x => ¬P x)
  have oldSum : (A.biUnion V).card * u ≤ 2 * C * B := by
    have h : (A.biUnion V).card * u ≤ A.card * C :=
      scaled_cover _ A V (fun _ h => mem_biUnion.mp h)
        (fun b hb => oldEach b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
    exact h.trans ((Nat.mul_le_mul_right _ old).trans (by exact le_of_eq (by ring)))
  have freshSum : (D.biUnion V).card * u ≤ 2 * C * B := by
    have h : (D.biUnion V).card * (u*m) ≤ D.card * (C*B) :=
      scaled_cover _ D V (fun _ h => mem_biUnion.mp h)
        (fun b hb => by
          rw [← mul_assoc]
          exact freshEach b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
    have hD : D.card ≤ 2*m := (card_filter_le _ _).trans size
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [mul_assoc]
    exact h.trans ((Nat.mul_le_mul_right _ hD).trans (by exact le_of_eq (by ring)))
  have sub : T.biUnion V ⊆ A.biUnion V ∪ D.biUnion V := by
    intro a ha
    obtain ⟨b,hb,hit⟩ := mem_biUnion.mp ha
    by_cases yes : P b
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,yes⟩,hit⟩))
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,yes⟩,hit⟩))
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add oldSum freshSum).trans (le_of_eq (by ring))

variable {I : Type} [DecidableEq I] [Fintype I] {r s t : ℕ}

/-- Uniform estimate for the remaining t steps after any exposures. -/
def TrailBound (I : Type) [DecidableEq I] [Fintype I] (r s t : ℕ) : Prop :=
  ∀ (A : Finset (Edge I r)) (τ : Edge I r → Edge I r) (x : V I) (U : Finset I) (d : ℕ),
    A.card + t ≤ s → x.val ⊆ U → U.card + 2*t ≤ oldBound s →
    (trails s A τ x U t d).card * (Fintype.card I)^d ≤
      (posterior s A τ).card * (4*delta r)^t * oldBound s ^ d

lemma via_count (room : Room (Fintype.card I) r s) (ih : TrailBound I r s t)
    (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (U : Finset I) (d : ℕ) (y : V I) (e f : Edge I r)
    (steps : A.card + (t+1) ≤ s) (seen : U.card + 2*(t+1) ≤ oldBound s) :
    (via s A τ U t d y e f).card * Fintype.card I ^ (nextLoss U y d+1) ≤
      (posterior s A τ).card * (4*delta r)^t * oldBound s ^ nextLoss U y d := by
  unfold via
  split
  · simp
  · rename_i free
    have sz : (U ∪ y.val).card + 2*t ≤ oldBound s := by
      have le := card_union_le U y.val
      rw [y.property] at le
      omega
    have bound := ih (insert e A) (Function.update τ e f) y (U ∪ y.val) (nextLoss U y d)
      (by rw [card_insert_of_notMem free]; omega) subset_union_right sz
    have fewer := short_next room (by omega : A.card ≤ s) τ f free
    rw [pow_succ,← mul_assoc]
    refine (Nat.mul_le_mul_right _ bound).trans ?_
    calc
      _ = ((posterior s (insert e A) (Function.update τ e f)).card * Fintype.card I) *
          (4*delta r)^t * oldBound s ^ nextLoss U y d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ fewer)

lemma choice_count (room : Room (Fintype.card I) r s) (ih : TrailBound I r s t)
    (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (U : Finset I) (d : ℕ) (a : Edge I r)
    (steps : A.card + (t+1) ≤ s) (seen : U.card + 2*(t+1) ≤ oldBound s) :
    (choices s A τ U t d a).card * Fintype.card I ^ (d+1) ≤
      8 * ((posterior s A τ).card * (4*delta r)^t * oldBound s ^ (d+1)) := by
  let W := (posterior s A τ).card * (4*delta r)^t
  have both (b : Edge I r) :
      (eitherWay s A τ U t d a b).card * Fintype.card I ^ (nextLoss U (pos b) d+1) ≤
        2 * (W * oldBound s ^ nextLoss U (pos b) d) := by
    have le := card_union_le (via s A τ U t d (pos b) a b) (via s A τ U t d (pos b) b a)
    refine (Nat.mul_le_mul_right _ le).trans ?_
    rw [add_mul,two_mul]
    exact Nat.add_le_add (via_count room ih A τ U d _ a b steps seen)
      (via_count room ih A τ U d _ b a steps seen)
  have mp : 0 < Fintype.card I := by have := room.rows; omega
  calc
    _ ≤ 4 * (2 * (W * oldBound s ^ d)) * oldBound s := by
      apply two_class_bound (group a) (fun b => (pos b).val ⊆ U)
        (eitherWay s A τ U t d a) mp
      · rw [card_group]; omega
      · exact (card_old a U).trans (by omega)
      · intro b _ h
        simpa only [nextLoss,h,ite_true] using both b
      · intro b _ h
        have step := both b
        simp only [nextLoss,h,ite_false] at step
        rw [pow_succ (Fintype.card I) (d+1),← mul_assoc,pow_succ (oldBound s) d,
          ← mul_assoc W,← mul_assoc 2] at step
        exact step
    _ = _ := by unfold W; rw [pow_succ (oldBound s) d]; ring

lemma no_loss (A : Finset (Edge I r)) (τ : Edge I r → Edge I r)
    (x : V I) (U : Finset I) :
    (trails s A τ x U t 0).card * Fintype.card I ^ 0 ≤
      (posterior s A τ).card * (4*delta r)^t * oldBound s ^ 0 := by
  simp only [pow_zero,mul_one]
  exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_right _ (by unfold delta; positivity))

theorem trail_count (room : Room (Fintype.card I) r s) (t : ℕ) : TrailBound I r s t := by
  induction t with
  | zero =>
    intro A τ x U d _ _ _
    cases d with
    | zero => exact no_loss _ _ _ _
    | succ d =>
      have empty : trails s A τ x U 0 (d+1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_,_,l,_,_,_,len,loss⟩ := mem_filter.mp hp
        have : l = [] := List.length_eq_zero_iff.mp len
        subst l
        simp [stock] at loss
      rw [empty,card_empty,zero_mul]
      exact Nat.zero_le _
  | succ t ih =>
    intro A τ x U d steps hx seen
    cases d with
    | zero => exact no_loss _ _ _ _
    | succ d =>
      let C := (posterior s A τ).card * (4*delta r)^t * oldBound s ^ (d+1)
      have cost : (trails s A τ x U (t+1) (d+1)).card * Fintype.card I ^ (d+1) ≤
          (starts r x).card * (8*C) :=
        scaled_cover _ (starts r x) (choices s A τ U t d) (trail_cover hx)
          (fun a _ => choice_count room ih A τ U d a steps seen)
      refine cost.trans ((Nat.mul_le_mul_right _ (card_starts _ _)).trans ?_)
      exact le_of_eq (by unfold C delta; rw [pow_succ (4*(8*(r+1))) t]; ring)

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-! ## Few old indices on every short trail -/

open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I] {r s : ℕ}

noncomputable def startTests (I : Type) [Fintype I] (s : ℕ) :=
  (univ : Finset (V I)) ×ˢ range (s+1)

noncomputable def traceFailures (I : Type) [DecidableEq I] [Fintype I] (r s : ℕ) :=
  (startTests I s).biUnion fun z =>
    trails s (∅ : Finset (Edge I r)) id z.1 z.1.val z.2 3

lemma start_count (room : Room (Fintype.card I) r s) (x : V I) (t : ℕ) (ht : t ≤ s) :
    (trails s (∅ : Finset (Edge I r)) id x x.val t 3).card * (Fintype.card I)^3 ≤
      (sample I r s).card * pathFactor r s := by
  have h := trail_count room t ∅ id x x.val 3 (by simp [ht]) (subset_refl _)
    (by rw [x.property]; unfold oldBound; omega)
  rw [post_empty] at h
  refine h.trans ?_
  rw [pathFactor,mul_comm (oldBound s ^ 3),← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by unfold delta; positivity) ht))

omit [DecidableEq I] in
lemma card_V_le : Fintype.card (V I) ≤ Fintype.card I ^ 2 := by
  rw [card_V,Nat.choose_two_right,pow_two]
  exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- The union over every start vertex and every length up to s consumes
at most a quarter of the sample. -/
theorem trace_count (room : Room (Fintype.card I) r s) :
    (traceFailures I r s).card * 4 ≤ (sample I r s).card := by
  have bound : (traceFailures I r s).card * Fintype.card I ^ 3 ≤
      (startTests I s).card * ((sample I r s).card * pathFactor r s) := by
    apply scaled_cover _ (startTests I s)
      (fun z => trails s (∅ : Finset (Edge I r)) id z.1 z.1.val z.2 3)
      (fun _ h => mem_biUnion.mp h)
    intro z hz
    exact start_count room z.1 z.2 (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hz).2))
  rw [startTests,card_product,card_univ,card_range] at bound
  have mp : 0 < Fintype.card I := by have := room.rows; omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < Fintype.card I ^ 3)
  calc
    _ = (traceFailures I r s).card * Fintype.card I ^ 3 * 4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right 4 bound).trans (by
      calc
        _ = (sample I r s).card * (Fintype.card (V I) * (4*(s+1) * pathFactor r s)) := by ring
        _ ≤ (sample I r s).card * (Fintype.card I^2 * Fintype.card I) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul card_V_le room.paths)
        _ = _ := by ring)

variable {P : Raw I r} {x y : V I} {l : List (Edge I r)}

omit [Fintype I] in
lemma support_cons {e : Edge I r} (step : (network P).step e x y) (l : List (Edge I r)) :
    support P x (e::l) = insert x (support P y l) := by
  ext z
  simp only [support,List.toFinset_cons,image_insert,mem_insert,mem_union]
  rcases step with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> tauto

omit [DecidableEq I] [Fintype I] in
lemma step_index {e : Edge I r} (step : (network P).step e x y) :
    ∃ i, i ∈ x.val ∧ i ∈ y.val := by
  obtain ⟨a,b⟩ := edge_index P e
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a,b⟩
  · exact ⟨_,b,a⟩

/-- A visited pair lying entirely in Y can be charged to the length
instead of to an index outside Y. -/
lemma labels_and_visits {p : Outcome I r} (split : (lists I r).graph p = network P)
    (w : (network P).Run x y l) (Y : Finset I) :
    ((support P x l).filter (fun v => v.val ⊆ Y)).card +
      ((x.val ∪ stock p l) ∪ Y).card ≤ Y.card + l.length + 2 := by
  induction w with
  | @nil x =>
    by_cases ins : x.val ⊆ Y
    · simp [support,stock,filter_singleton,ins,union_eq_right.mpr ins]
      omega
    · have le := card_union_le x.val Y
      rw [x.property] at le
      simp [support,stock,filter_singleton,ins]
      omega
  | @cons x z y e l step _ ih =>
    let T := (z.val ∪ stock p l) ∪ Y
    have same : (x.val ∪ stock p (e::l)) ∪ Y = x.val ∪ T := by
      have st : ((lists I r).graph p).step e x z := split.symm ▸ step
      rw [stock_step st (subset_refl _)]
      simp only [T, union_assoc]
    rw [support_cons step,same,filter_insert,List.length_cons]
    split
    · rename_i ins
      have sub : x.val ⊆ T := ins.trans subset_union_right
      rw [union_eq_right.mpr sub]
      have hc := card_insert_le x ((support P z l).filter (fun v => v.val ⊆ Y))
      unfold T
      omega
    · obtain ⟨i,hi,hz⟩ := step_index step
      have nonempty : 0 < (x.val ∩ T).card := card_pos.mpr
        ⟨i,mem_inter.mpr ⟨hi,mem_union_left _ (mem_union_left _ hz)⟩⟩
      have le := card_union_add_card_inter x.val T
      rw [x.property] at le
      unfold T at *
      omega

/-- In the absence of a counted certificate, every short edge-simple
walk satisfies the label sparsity bound. -/
theorem sparse_of_not_failure {p : Outcome I r} (hp : p ∈ sample I r s)
    (split : (lists I r).graph p = network P) (good : p ∉ traceFailures I r s)
    (w : (network P).Run x y l) (nd : l.Nodup) (short : l.length ≤ s) (Y : Finset I) :
    ((support P x l).filter (fun v => v.val ⊆ Y)).card ≤ Y.card + 2 := by
  have lb : l.length ≤ (x.val ∪ stock p l).card := by
    by_contra! small
    apply good
    have mem : (x,l.length) ∈ startTests I s :=
      mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le short)⟩
    refine mem_biUnion.mpr ⟨_,mem, mem_filter.mpr
      ⟨?_,y,l,?_,nd,fun _ _ => notMem_empty _,rfl,?_⟩⟩
    · rw [post_empty]; exact hp
    · rw [split]; exact w
    · change (x.val ∪ stock p l).card + 3 ≤ x.val.card + l.length
      rw [x.property]; omega
  have le := labels_and_visits split w Y
  have hcard := card_le_card (subset_union_left (s₁:=x.val ∪ stock p l) (s₂:=Y))
  omega

end LargeTransversals.Aux

end

section

namespace LargeTransversals.Aux
open Finset Switching

/-!
# Existence of the graph of pairs (Lemma 3.1)

The high-girth sample is nonempty by switching. Two separate counts
use less than its full cardinality, hence some sample member is both
expanding and sparse on short trails. Finally we exchange the two
arrival labels at shared vertices to obtain one orbit in every row.
The order of the auxiliary graph is unchanged from the paper.
-/

open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {r len : ℕ}

theorem choose_unexceptional (room : Room (Fintype.card I) r len) :
    ∃ p ∈ sample I r len, p ∉ cutFailures I r len ∧ p ∉ traceFailures I r len := by
  have pos := card_pos.mpr (sample_nonempty room)
  have cut := cut_count room
  have path := trace_count room
  have sum := card_union_le (cutFailures I r len) (traceFailures I r len)
  have avoid : ¬ sample I r len ⊆ cutFailures I r len ∪ traceFailures I r len := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨p,hp,good⟩ := not_subset.mp avoid
  exact ⟨p,hp,not_or.mp (fun w => good (mem_union.mpr w))⟩

theorem exists_good_of_room (size : Room (Fintype.card I) r len) :
    ∃ Q : Raw I r, Good Q len := by
  obtain ⟨p,hp,cut,path⟩ := choose_unexceptional size
  obtain ⟨rows,girth⟩ := mem_sample.mp hp
  obtain ⟨P,restrict⟩ := split_perm rows
  have split := network_split restrict
  have expansion : ∀ i j, Expands (P i j) := expands_of_not_failure size hp cut restrict
  choose Q preserve one using fun i j => euler_perm (P i j) (expansion i j)
  have same : network Q = network P := by
    have eq : (network Q).right = (network P).right := by
      funext e
      exact congrArg Subtype.val (preserve e.1 e.2.1 e.2.2)
    change (⟨(network P).left,(network Q).right⟩ : Network (Edge I r) (V I)) = network P
    rw [eq]
  have clear : (network Q).Clear len := by rw [same,← split]; exact girth
  refine ⟨Q, clear, ?_, arcs_regular clear size.long, ?_, one, size.long⟩
  · intro x y l w nd short Y
    rw [same] at w
    simp only [support,same]
    exact sparse_of_not_failure hp split path w nd short Y
  · intro i j S half
    have eq : arcs (Q i j) univ = arcs (P i j) univ := by simp only [arcs,preserve]
    rw [eq]
    exact expansion i j S half

/-- Uniform explicit form of Lemma 3.1. The assumptions also allow
r = 0, when no auxiliary spanning layer is needed. -/
theorem exists_good_64 (I : Type) [Fintype I] [DecidableEq I] {r len : ℕ}
    (hl : 64 ≤ len) (hr : r ≤ len) (hm : (100 * (r+1))^len ≤ Fintype.card I) :
    ∃ P : Raw I r, Good P len :=
  exists_good_of_room (room hl hr hm)

/-- The scale used in the main construction. -/
theorem exists_good (I : Type) [Fintype I] [DecidableEq I] {r len : ℕ}
    (hl : 10^12 ≤ len) (hr : r ≤ len) (hm : (100 * (r+1))^len ≤ Fintype.card I) :
    ∃ P : Raw I r, Good P len :=
  exists_good_64 I (by omega) hr hm

/-- Direct instantiation at the main parameters, requiring no
further estimates at the point where the graph is used. -/
theorem exists_good_parameters {C₀ r k : ℕ}
    (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    ∃ P : Raw (Fin (Size.auxOrder C₀ r k)) r, Good P (C₀*r^2*k) := by
  have h : r ≤ r^2 := by nlinarith
  have b : 1 ≤ C₀ := by omega
  have h₁ : C₀ ≤ C₀*r^2 := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ : C₀*r^2 ≤ C₀*r^2*k := Nat.le_mul_of_pos_right _ hk
  refine exists_good _ (by omega) ?_ ?_
  · exact h.trans ((Nat.le_mul_of_pos_left _ b).trans h₂)
  · rw [Fintype.card_fin,Size.auxOrder]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 5*(4*k-1))).trans (Nat.le_succ _)

end LargeTransversals.Aux

end
