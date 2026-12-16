module

public import LPTLCT.Lower.AdditionalLinks

@[expose] public section

section

/-!
# The graph of changes

The combinatorial input is the set `Q` of links used by the competitor,
the optional pair of blocks containing its ends, and a count of missed
matching pieces at each ordinary block.
-/

namespace LargeTransversals.Census
open Finset Plus Switching
open scoped symmDiff

variable {I : Type} {r k : ℕ}

/-- An arrow of the main tour at index `i`. -/
def tour (i : I) (a : Aux.Visit i) : Link I r k := .inl ⟨i,none,a⟩

def attachment (t : Term k) : Link I r k := .inr (t,none)

/-- The additional spanning layers and additional terminal links. -/
def isNonTour : Link I r k → Prop
  | .inl a => a.2.1.isSome
  | .inr b => b.2.isSome

def isAttachment : Link I r k → Prop
  | .inl _ => False
  | .inr b => b.2 = none

instance : DecidablePred (isNonTour (I := I) (r := r) (k := k))
  | .inl a => inferInstanceAs (Decidable (a.2.1.isSome = true))
  | .inr b => inferInstanceAs (Decidable (b.2.isSome = true))

instance : DecidablePred (isAttachment (I := I) (r := r) (k := k))
  | .inl _ => isFalse id
  | .inr b => inferInstanceAs (Decidable (b.2 = none))

def nonTour (Q : Finset (Link I r k)) := Q.filter isNonTour

def attachments (Q : Finset (Link I r k)) := Q.filter isAttachment

variable [DecidableEq I]

/-- Resolve equality on the dependent sum once for all link sets. -/
instance linkDecidableEq : DecidableEq (Link I r k) := by
  letI : DecidableEq (Aux.Edge I r) := inferInstance
  exact inferInstanceAs (DecidableEq (Aux.Edge I r ⊕ (Term k × Option (Fin (r-1)))))

/-- All four ports of a given row have the same status at this block. -/
def Uniform (P : Aux.Raw I r) (Q : Finset (Link I r k)) (v : Aux.V I) : Prop :=
  ∀ (i : I) (h : i ∈ v.val), ∃ live : Prop, ∀ b : Bool,
    (tour i (⟨v,h⟩,b) ∈ Q ↔ live) ∧
    (tour i ((P i none).symm (⟨v,h⟩,b)) ∈ Q ↔ live)

/-- The three pointwise requirements on the input before selecting rows.
Here `z` counts missed matching pieces, with zero for unvisited blocks. -/
structure Local (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) (z : Aux.V I → ℕ) : Prop where
  parity : ∀ v, (network P L).cutDegree Q v % 2 = Network.endDegree ends v % 2
  budget : ∀ v, (network P L).cutDegree (nonTour Q) (.inl v) ≤
    2 * z v + Network.endDegree ends (.inl v)
  uniform : ∀ v, z v = 0 → Network.endDegree ends (.inl v) = 0 →
    (network P L).cutDegree (attachments Q) (.inl v) = 0 → Uniform P Q v

def isSelected (Y : Finset I) : Link I r k → Prop
  | .inl a => a.2.1 = none ∧ a.1 ∉ Y
  | .inr _ => False

instance (Y : Finset I) : DecidablePred (isSelected (r := r) (k := k) Y)
  | .inl a => inferInstanceAs (Decidable (a.2.1 = none ∧ a.1 ∉ Y))
  | .inr _ => isFalse id

variable [Fintype I]

def row (Q : Finset (Link I r k)) (i : I) : Finset (Aux.Visit i) :=
  univ.filter fun a => tour i a ∈ Q

/-- Ties go to the selected side. -/
def omitted (Q : Finset (Link I r k)) : Finset I :=
  univ.filter fun i => (row Q i).card < Fintype.card I - 1

def selected (Y : Finset I) : Finset (Link I r k) :=
  univ.filter (isSelected Y)

def changed (Q : Finset (Link I r k)) : Finset (Link I r k) :=
  Q ∆ selected (omitted Q)

def affected (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) : Finset (Block I k) :=
  (network P L).changedVertices (changed Q) ends

def changes (Q : Finset (Link I r k)) (i : I) : ℕ := (row (changed Q) i).card

def partials (P : Aux.Raw I r) (Q : Finset (Link I r k)) (i : I) : ℕ :=
  Aux.partials (P i none) (row (changed Q) i)

end LargeTransversals.Census

end

section

/-! # Majority tours and the exact number of changes -/

namespace LargeTransversals.Census
open Finset Plus
open scoped symmDiff

variable {I : Type} {r k len : ℕ} {Q : Finset (Link I r k)}
    {P : Aux.Raw I r} {e : Link I r k}

theorem tour_injective (i : I) :
    Function.Injective (tour (r := r) (k := k) i) := by
  intro x y h
  simpa [tour] using h

theorem tour_index {i j : I} {x : Aux.Visit i} {y : Aux.Visit j}
    (h : (tour i x : Link I r k) = tour j y) : i = j :=
  congrArg Sigma.fst (Sum.inl.inj h)

@[simp] theorem mem_nonTour : e ∈ nonTour Q ↔ e ∈ Q ∧ isNonTour e := mem_filter

@[simp] theorem mem_attachments : e ∈ attachments Q ↔ e ∈ Q ∧ isAttachment e := mem_filter

@[simp] theorem not_nonTour_tour (i : I) (a : Aux.Visit i) :
    ¬isNonTour (tour i a : Link I r k) := by simp [isNonTour,tour]

@[simp] theorem not_attachment_tour (i : I) (a : Aux.Visit i) :
    ¬isAttachment (tour i a : Link I r k) := by simp [isAttachment,tour]

theorem nonTour_disjoint (Q : Finset (Link I r k)) :
    Disjoint (nonTour Q) (attachments Q) := by
  apply disjoint_left.mpr
  rintro (⟨i,j,a⟩ | ⟨t,j⟩) he ha
  · exact (mem_attachments.mp ha).2
  cases j <;> simp [isNonTour,isAttachment] at he ha

variable [DecidableEq I] [Fintype I]

@[simp] theorem mem_row {i : I} {a : Aux.Visit i} : a ∈ row Q i ↔ tour i a ∈ Q := by
  simp [row]

@[simp] theorem mem_omitted {i : I} : i ∈ omitted Q ↔ (row Q i).card < Fintype.card I - 1 := by
  simp [omitted]

@[simp] theorem mem_selected {Y : Finset I} :
    e ∈ selected Y ↔ isSelected Y e := by simp [selected]

@[simp] theorem selected_tour {Y : Finset I} {i : I} {a : Aux.Visit i} :
    (tour i a : Link I r k) ∈ selected Y ↔ i ∉ Y := by
  simp [tour,isSelected]

@[simp] theorem selected_terminal {Y : Finset I} {t : Term k} {j : Option (Fin (r-1))} :
    (Sum.inr (t,j) : Link I r k) ∉ selected Y := by
  simp [isSelected]

theorem selected_iff {Y : Finset I} :
    e ∈ selected Y ↔ ∃ (i : I) (a : Aux.Visit i), e = tour i a ∧ i ∉ Y := by
  constructor
  · rcases e with ⟨i,j,a⟩ | ⟨t,j⟩
    · intro he
      obtain ⟨rfl,hiy⟩ : j = none ∧ i ∉ Y := mem_selected.mp he
      exact ⟨i,a,rfl,hiy⟩
    exact fun h => (selected_terminal h).elim
  rintro ⟨i,a,rfl,h⟩
  exact selected_tour.mpr h

/-- Off the main tours there are no changes of membership. -/
theorem changed_other (other : isNonTour e ∨ isAttachment e) :
    e ∈ changed Q ↔ e ∈ Q := by
  have out : e ∉ selected (omitted Q) := by
    intro h
    obtain ⟨i,a,rfl,_⟩ := selected_iff.mp h
    exact other.elim (not_nonTour_tour i a) (not_attachment_tour i a)
  rw [changed,mem_symmDiff]
  simp only [out,not_false_eq_true,and_true,false_and,or_false]

@[simp] theorem nonTour_changed (Q : Finset (Link I r k)) :
    nonTour (changed Q) = nonTour Q := by
  ext e
  rw [mem_nonTour,mem_nonTour]
  exact and_congr_left fun h => changed_other (.inl h)

@[simp] theorem attachments_changed (Q : Finset (Link I r k)) :
    attachments (changed Q) = attachments Q := by
  ext e
  rw [mem_attachments,mem_attachments]
  exact and_congr_left fun h => changed_other (.inr h)

/-- Each original arrow has a unique row and source visit. -/
private def emit (a : Σ i : I, Aux.Visit i) : Link I r k := tour a.1 a.2

omit [DecidableEq I] [Fintype I] in
private theorem emit_inj : Function.Injective (emit (I := I) (r := r) (k := k)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain rfl : i = j := tour_index h
  obtain rfl := tour_injective i h
  rfl

theorem count_by_kind (Q : Finset (Link I r k)) :
    Q.card = (nonTour Q).card + (attachments Q).card + ∑ i, (row Q i).card := by
  let rows : Finset (Link I r k) := (univ.sigma (row Q)).image emit
  have dis : Disjoint (nonTour Q ∪ attachments Q) rows := by
    apply disjoint_left.mpr
    intro e he hr
    obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp hr
    rcases mem_union.mp he with h | h
    · exact not_nonTour_tour i a (mem_nonTour.mp h).2
    exact not_attachment_tour i a (mem_attachments.mp h).2
  have same : Q = nonTour Q ∪ attachments Q ∪ rows := by
    ext e
    rw [mem_union,mem_union]
    constructor
    · intro he
      rcases e with ⟨i,j,a⟩ | ⟨t,j⟩
      · cases j with
        | none =>
          exact Or.inr (mem_image.mpr ⟨⟨i,a⟩,mem_sigma.mpr
            ⟨mem_univ _,mem_row.mpr he⟩,rfl⟩)
        | some j => exact Or.inl (.inl (mem_nonTour.mpr ⟨he,rfl⟩))
      cases j with
      | none => exact Or.inl (.inr (mem_attachments.mpr ⟨he,rfl⟩))
      | some j => exact Or.inl (.inl (mem_nonTour.mpr ⟨he,rfl⟩))
    rintro ((h | h) | h)
    · exact (mem_nonTour.mp h).1
    · exact (mem_attachments.mp h).1
    obtain ⟨⟨i,a⟩,hr,rfl⟩ := mem_image.mp h
    exact mem_row.mp (mem_sigma.mp hr).2
  calc
    Q.card = (nonTour Q ∪ attachments Q ∪ rows).card := congrArg Finset.card same
    _ = _ := by
      rw [card_union_of_disjoint dis,card_union_of_disjoint (nonTour_disjoint Q)]
      unfold rows
      rw [card_image_of_injective _ emit_inj,card_sigma]

theorem count (Q : Finset (Link I r k)) :
    (changed Q).card = (nonTour Q).card + (attachments Q).card + ∑ i, changes Q i := by
  rw [count_by_kind,nonTour_changed,attachments_changed]
  rfl

theorem row_changed (Q : Finset (Link I r k)) (i : I) :
    row (changed Q) i = if i ∈ omitted Q then row Q i else (row Q i)ᶜ := by
  ext a
  rw [mem_row,changed,mem_symmDiff,selected_tour]
  by_cases h : i ∈ omitted Q
  · rw [ite_eq_left h,mem_row]
    simp [h]
  rw [ite_eq_right h,mem_compl,mem_row]
  simp [h]

theorem minority (Q : Finset (Link I r k)) (i : I) :
    changes Q i ≤ Fintype.card I - 1 := by
  rw [changes,row_changed]
  split
  · exact (mem_omitted.mp (by assumption)).le
  rw [card_compl,Aux.card_Visit]
  have full : ¬(row Q i).card < Fintype.card I - 1 := mt mem_omitted.mpr (by assumption)
  omega

theorem changes_bound (good : Aux.Good P len) (Q : Finset (Link I r k)) (i : I) :
    changes Q i ≤ 1000 * partials P Q i :=
  good.changes i (row (changed Q) i) (minority Q i)

end LargeTransversals.Census

end

section

/-!
# Degrees of complete tours and parity of the difference

At each ordinary block a selected row has two outgoing and two incoming
arrows. Counting the two lists separately works independently of the
permutation used to assign arrivals.
-/

namespace LargeTransversals.Census
open Finset Plus Switching
open scoped symmDiff

variable {I : Type} [DecidableEq I] [Fintype I] {r k len : ℕ}
    {P : Aux.Raw I r} {L : Locations I r k} {Q : Finset (Link I r k)}
    {ends : Option (Block I k × Block I k)} {z : Aux.V I → ℕ}

private theorem selected_incidence (Y : Finset I) (v : Aux.V I)
    (atPoint : Link I r k → Block I k) (p : (i : I) → Equiv.Perm (Aux.Visit i))
    (atTour : ∀ i a, atPoint (tour i a) = .inl (p i a).1.val) :
    ((selected Y).filter (fun e => atPoint e = .inl v)).card = (v.val \ Y).card * 2 := by
  let U := v.val \ Y
  let send : U × Bool → Link I r k := fun q =>
    tour q.1.val ((p q.1.val).symm (⟨v,(mem_sdiff.mp q.1.property).1⟩,q.2))
  have count : (univ : Finset (U × Bool)).card =
      ((selected Y).filter fun e => atPoint e = .inl v).card := by
    apply card_bij (fun q _ => send q)
    · intro q _
      refine mem_filter.mpr ⟨selected_tour.mpr (mem_sdiff.mp q.1.property).2,?_⟩
      unfold send
      rw [atTour,Equiv.apply_symm_apply]
    · rintro ⟨i,b⟩ _ ⟨j,c⟩ _ eq
      obtain rfl : i = j := Subtype.ext (tour_index eq)
      have same := (p i.val).symm.injective (tour_injective i.val eq)
      exact Prod.ext rfl (Prod.mk.inj same).2
    intro e he
    obtain ⟨hm,hv⟩ := mem_filter.mp he
    obtain ⟨i,a,rfl,out⟩ := selected_iff.mp hm
    rw [atTour,Sum.inl.injEq] at hv
    have inside : i ∈ v.val := hv ▸ (p i a).1.property
    let q : U × Bool := (⟨i,mem_sdiff.mpr ⟨inside,out⟩⟩,(p i a).2)
    refine ⟨q,mem_univ _,?_⟩
    have pair : (⟨v,inside⟩,(p i a).2) = (p i a) := Prod.ext (Subtype.ext hv.symm) rfl
    change tour i ((p i).symm (⟨v,inside⟩,(p i a).2)) = _
    rw [pair,Equiv.symm_apply_apply]
  rw [← count,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]

theorem selected_degree (P : Aux.Raw I r) (L : Locations I r k) (Y : Finset I)
    (v : Aux.V I) :
    (network P L).cutDegree (selected Y) (.inl v) = 4*(v.val \ Y).card := by
  rw [Network.cutDegree,
    selected_incidence Y v (network P L).left (fun _ => Equiv.refl _) (fun _ _ => rfl),
    selected_incidence Y v (network P L).right (fun i => P i none) (fun _ _ => rfl)]
  omega

theorem selected_terminal_degree (P : Aux.Raw I r) (L : Locations I r k) (Y : Finset I)
    (t : Term k) :
    (network P L).cutDegree (selected Y) (.inr t) = 0 := by
  have no : ∀ e ∈ selected Y,
      (network P L).left e ≠ .inr t ∧ (network P L).right e ≠ .inr t := by
    intro e he
    obtain ⟨i,a,rfl,_⟩ := selected_iff.mp he
    simp [tour]
  rw [Network.cutDegree,filter_eq_empty_iff.mpr (fun e he => (no e he).1),
    filter_eq_empty_iff.mpr (fun e he => (no e he).2)]
  rfl

theorem selected_even (P : Aux.Raw I r) (L : Locations I r k) (Y : Finset I)
    (v : Block I k) :
    (network P L).cutDegree (selected Y) v % 2 = 0 := by
  rcases v with v | t
  · rw [selected_degree]
    omega
  rw [selected_terminal_degree]

theorem Local.change_parity (h : Local P L Q ends z) (v : Block I k) :
    (network P L).cutDegree (changed Q) v % 2 = Network.endDegree ends v % 2 :=
  ((network P L).parity_symmDiff Q (selected (omitted Q)) v
    (selected_even P L (omitted Q) v)).trans (h.parity v)

theorem Local.covering (h : Local P L Q ends z) (good : Plus.Good P L len)
    (positive : 0 < len) :
    Nonempty ((network P L).Covering len (changed Q) ends) :=
  (network P L).decompose positive good.clear _ _ h.change_parity

theorem clean_end {v : Block I k} (free : v ∉ affected P L Q ends) :
    Network.endDegree ends v = 0 :=
  Nat.eq_zero_of_not_pos (fun pos => free (Network.mem_changedVertices.mpr (.inr pos)))

theorem clean_link {v : Block I k} (free : v ∉ affected P L Q ends)
    {e : Link I r k} (inc : (network P L).left e = v ∨ (network P L).right e = v) :
    e ∈ Q ↔ e ∈ selected (omitted Q) := by
  have out : e ∉ changed Q := by
    intro he
    apply free
    unfold affected Network.changedVertices
    apply mem_union.mpr
    apply Or.inl
    rcases inc with h | h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨e,he,h⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨e,he,h⟩))
  rw [changed,mem_symmDiff] at out
  exact ⟨fun h => by_contra fun n => out (.inl ⟨h,n⟩),
    fun h => by_contra fun n => out (.inr ⟨h,n⟩)⟩

/-- In a block outside the graph of changes, every port has the status
prescribed by the selected rows. -/
theorem clean {v : Aux.V I} (free : Sum.inl v ∉ affected P L Q ends) :
    Network.endDegree ends (.inl v) = 0 ∧
    ∀ (i : I) (h : i ∈ v.val) (b : Bool),
      (tour i (⟨v,h⟩,b) ∈ Q ↔ i ∉ omitted Q) ∧
      (tour i ((P i none).symm (⟨v,h⟩,b)) ∈ Q ↔ i ∉ omitted Q) := by
  refine ⟨clean_end free,?_⟩
  intro i h b
  refine ⟨(clean_link free (Or.inl rfl)).trans selected_tour,
    (clean_link free (Or.inr ?_)).trans selected_tour⟩
  change Sum.inl ((P i none) ((P i none).symm (⟨v,h⟩,b))).1.val = _
  rw [Equiv.apply_symm_apply]

theorem clean_degree {v : Block I k} (free : v ∉ affected P L Q ends) :
    (network P L).cutDegree Q v = (network P L).cutDegree (selected (omitted Q)) v := by
  have eq (f : Link I r k → Block I k)
      (inc : ∀ e, f e = v → (network P L).left e = v ∨ (network P L).right e = v) :
      Q.filter (fun e => f e = v) = (selected (omitted Q)).filter (fun e => f e = v) := by
    ext e
    rw [mem_filter,mem_filter]
    exact and_congr_left fun hx => clean_link free (inc e hx)
  rw [Network.cutDegree,Network.cutDegree,eq _ (fun _ h => .inl h),eq _ (fun _ h => .inr h)]

theorem clean_attachment {v : Block I k} (free : v ∉ affected P L Q ends) :
    (network P L).cutDegree (attachments Q) v = 0 := by
  have no : ∀ e ∈ attachments Q,
      (network P L).left e ≠ v ∧ (network P L).right e ≠ v := by
    intro e he
    obtain ⟨hit,kind⟩ := mem_attachments.mp he
    have out : e ∉ selected (omitted Q) := by
      intro sel
      obtain ⟨i,a,rfl,_⟩ := selected_iff.mp sel
      exact not_attachment_tour i a kind
    exact ⟨fun h => out ((clean_link free (.inl h)).mp hit),
      fun h => out ((clean_link free (.inr h)).mp hit)⟩
  rw [Network.cutDegree,filter_eq_empty_iff.mpr (fun e he => (no e he).1),
    filter_eq_empty_iff.mpr (fun e he => (no e he).2)]
  rfl

end LargeTransversals.Census

end

section

/-! # Non-tour links and attachments -/

namespace LargeTransversals.Census
open Finset Plus Switching

variable {I : Type} [DecidableEq I] {r k : ℕ}
    {P : Aux.Raw I r} {L : Locations I r k} {Q : Finset (Link I r k)}
    {ends : Option (Block I k × Block I k)} {z : Aux.V I → ℕ}

section Sum
variable {A B E : Type} [Fintype A] [DecidableEq B]

private theorem fibers (S : Finset E) (f : E → B) {j : A → B}
    (inj : Function.Injective j) :
    (∑ x, (S.filter (fun e => f e = j x)).card) =
      (S.filter (fun e => f e ∈ univ.image j)).card := by
  rw [← sum_card_fiberwise_eq_card_filter,sum_image inj.injOn]

private theorem fibers_all (S : Finset E) (f : E → B) {j : A → B}
    (inj : Function.Injective j) (all : ∀ e ∈ S, ∃ x, f e = j x) :
    (∑ x, (S.filter (fun e => f e = j x)).card) = S.card := by
  rw [fibers S f inj]
  refine congrArg Finset.card (filter_true_of_mem ?_)
  intro e he
  obtain ⟨x,hx⟩ := all e he
  exact mem_image.mpr ⟨x,mem_univ _,hx.symm⟩

theorem ends_bound (b : Option (B × B)) {j : A → B} (inj : Function.Injective j) :
    (∑ x, Network.endDegree b (j x)) ≤ 2 := by
  have eq := sum_image (s := univ) (f := Network.endDegree b) inj.injOn
  rw [← eq]
  cases b with
  | none => simp [Network.endDegree]
  | some b =>
    rcases b with ⟨x,y⟩
    simp only [Network.endDegree,sum_add_distrib]
    simp
    split_ifs <;> decide

end Sum

/-- The right end of every link lies in an ordinary block, so an ordinary
incidence can be charged for each non-tour link. -/
theorem right_ordinary (P : Aux.Raw I r) (L : Locations I r k) (e : Link I r k) :
    ∃ v, (network P L).right e = .inl v := by
  rcases e with a | ⟨t,i⟩ <;> exact ⟨_,rfl⟩

theorem terminal_degree (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (t : Term k) :
    (network P L).cutDegree Q (.inr t) =
      (Q.filter (fun e => (network P L).left e = .inr t)).card := by
  have empty : (Q.filter (fun e => (network P L).right e = .inr t)) = ∅ := by
    rw [filter_eq_empty_iff]
    intro e _
    obtain ⟨v,hv⟩ := right_ordinary P L e
    simp [hv]
  rw [Network.cutDegree,empty,card_empty,Nat.add_zero]

theorem terminal_split (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (t : Term k) :
    (network P L).cutDegree Q (.inr t) =
      (network P L).cutDegree (nonTour Q) (.inr t) +
      (network P L).cutDegree (attachments Q) (.inr t) := by
  let B (e : Link I r k) := (network P L).left e = .inr t
  let _ : DecidablePred B := fun e => inferInstanceAs (Decidable ((network P L).left e = .inr t))
  have eq : Q.filter B = (nonTour Q).filter B ∪ (attachments Q).filter B := by
    ext e
    rw [mem_union,mem_filter,mem_filter,mem_filter,mem_nonTour,mem_attachments]
    constructor
    · rintro ⟨he,hit⟩
      rcases e with a | ⟨u,i⟩
      · cases hit
      cases i with
      | none => exact .inr ⟨⟨he,rfl⟩,hit⟩
      | some _ => exact .inl ⟨⟨he,rfl⟩,hit⟩
    rintro (⟨⟨he,_⟩,hit⟩ | ⟨⟨he,_⟩,hit⟩) <;> exact ⟨he,hit⟩
  have dis : Disjoint ((nonTour Q).filter B) ((attachments Q).filter B) :=
    (nonTour_disjoint Q).mono (filter_subset _ _) (filter_subset _ _)
  simp only [terminal_degree]
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

theorem attachment_terminal_degree (P : Aux.Raw I r) (L : Locations I r k)
    (Q : Finset (Link I r k)) (t : Term k) :
    (network P L).cutDegree (attachments Q) (.inr t) ≤ 1 := by
  rw [terminal_degree]
  have sub : (attachments Q).filter (fun e => (network P L).left e = .inr t)
      ⊆ {attachment t} := by
    rintro (a | ⟨u,i⟩) h
    · exact ((mem_attachments.mp (mem_filter.mp h).1).2 : False).elim
    obtain ⟨he,hv⟩ := mem_filter.mp h
    obtain rfl : u = t := Sum.inr.inj hv
    obtain rfl : i = none := (mem_attachments.mp he).2
    exact mem_singleton_self _
  exact (card_le_card sub).trans (by simp)

theorem Local.terminal_at (h : Local P L Q ends z) (t : Term k) :
    (network P L).cutDegree (attachments Q) (.inr t) ≤
      (network P L).cutDegree (nonTour Q) (.inr t) + Network.endDegree ends (.inr t) := by
  have par := h.parity (.inr t)
  rw [terminal_split] at par
  have bound := attachment_terminal_degree P L Q t
  omega

theorem terminal_sum (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k)) :
    (∑ t, (network P L).cutDegree Q (.inr t)) ≤ Q.card := by
  simp only [terminal_degree]
  rw [fibers _ _ Sum.inr_injective]
  exact card_filter_le _ _

theorem attachment_terminals (P : Aux.Raw I r) (L : Locations I r k)
    (Q : Finset (Link I r k)) :
    (∑ t, (network P L).cutDegree (attachments Q) (.inr t)) = (attachments Q).card := by
  simp only [terminal_degree]
  apply fibers_all _ _ Sum.inr_injective
  rintro (a | ⟨t,i⟩) he
  · exact ((mem_attachments.mp he).2 : False).elim
  exact ⟨t,rfl⟩

/-- At most one attachment per terminal can be used. It needs either a path
end or another incident link. -/
theorem Local.terminal (h : Local P L Q ends z) :
    (attachments Q).card ≤ (nonTour Q).card + 2 := by
  have bound := sum_le_sum (s := univ) (fun t _ => h.terminal_at t)
  rw [attachment_terminals,sum_add_distrib] at bound
  exact bound.trans (Nat.add_le_add (terminal_sum P L _) (ends_bound ends Sum.inr_injective))

variable [Fintype I]

theorem ordinary_sum (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k)) :
    Q.card ≤ ∑ v, (network P L).cutDegree Q (.inl v) := by
  have count := fibers_all Q (network P L).right Sum.inl_injective
      (fun e _ => right_ordinary P L e)
  simp only [Network.cutDegree,sum_add_distrib,count]
  exact Nat.le_add_left _ _

theorem attachment_ordinary (P : Aux.Raw I r) (L : Locations I r k)
    (Q : Finset (Link I r k)) :
    (∑ v, (network P L).cutDegree (attachments Q) (.inl v)) = (attachments Q).card := by
  have first (v : Aux.V I) :
      ((attachments Q).filter (fun e => (network P L).left e = .inl v)) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro (a | ⟨t,i⟩) he
    · exact ((mem_attachments.mp he).2 : False).elim
    simp
  simp only [Network.cutDegree,first,card_empty,zero_add]
  exact fibers_all (attachments Q) (network P L).right Sum.inl_injective
    (fun e _ => right_ordinary P L e)

/-- Sum the charge at the ordinary ends of all non-tour links. -/
theorem Local.external (h : Local P L Q ends z) :
    (nonTour Q).card ≤ 2 * (∑ v, z v) + 2 := by
  have charge := sum_le_sum (s := univ) (fun v _ => h.budget v)
  rw [sum_add_distrib,← mul_sum] at charge
  exact (ordinary_sum P L _).trans (charge.trans
    (Nat.add_le_add_left (ends_bound ends Sum.inl_injective) _))

end LargeTransversals.Census

end

section

/-! # Charging partial rows to their exceptional blocks -/

namespace LargeTransversals.Census
open Finset Plus Switching

variable {I : Type} [DecidableEq I] [Fintype I] {r k : ℕ}
    {P : Aux.Raw I r} {L : Locations I r k} {Q : Finset (Link I r k)}
    {ends : Option (Block I k × Block I k)} {z : Aux.V I → ℕ}

/-- Taking the complement of the arrows of a row preserves the property
that all four ports have the same status. -/
theorem Uniform.all_or_none {i : I} (v : Aux.Vi i) (ok : Uniform P Q v.val) :
    Aux.deg (P i none) (row (changed Q) i) v = 0 ∨
    Aux.deg (P i none) (row (changed Q) i) v = 4 := by
  obtain ⟨live,h⟩ := ok i v.property
  have out (b : Bool) : (v,b) ∈ row Q i ↔ live := mem_row.trans (h b).1
  have into (b : Bool) : (P i none).symm (v,b) ∈ row Q i ↔ live := mem_row.trans (h b).2
  rw [row_changed]
  by_cases omittedRow : i ∈ omitted Q <;> by_cases used : live <;>
    simp only [omittedRow,↓reduceIte,Aux.deg,mem_compl,out,into,used,
      not_true_eq_false,not_false_eq_true] <;> simp

/-- Charge each partial occurrence to a positive integer cost at its block.
There are exactly two different rows through any one ordinary block. -/
theorem partials_le (P : Aux.Raw I r) (Q : Finset (Link I r k))
    (cost : Aux.V I → ℕ) (zero : ∀ v, cost v = 0 → Uniform P Q v) :
    (∑ i, partials P Q i) ≤ 2 * ∑ v, cost v := by
  have perRow (i : I) : partials P Q i ≤
      ∑ v : Aux.V I, if i ∈ v.val then cost v else 0 := by
    let d := Aux.deg (P i none) (row (changed Q) i)
    let S : Finset (Aux.Vi i) := univ.filter fun v => 0 < d v ∧ d v < 4
    let T := S.image Subtype.val
    have num : T.card = S.card := card_image_of_injective _ Subtype.val_injective
    calc
      partials P Q i = T.card := num.symm
      _ = ∑ _v ∈ T, 1 := by simp
      _ ≤ ∑ v ∈ T, if i ∈ v.val then cost v else 0 := by
        apply sum_le_sum
        intro v hv
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        rw [ite_eq_left u.property]
        by_contra! bad
        have free : cost u.val = 0 := by omega
        have mid : 0 < d u ∧ d u < 4 := (mem_filter.mp hu).2
        have clash : d u = 0 ∨ d u = 4 := Uniform.all_or_none u (zero u.val free)
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  refine (sum_le_sum (s := univ) (fun i _ => perRow i)).trans ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v _
  rw [sum_ite_mem,univ_inter,sum_const,v.property,smul_eq_mul]

/-- Only a missed matching piece, an endpoint, or an attachment allows
partial use of a row. -/
theorem Local.partialCount (h : Local P L Q ends z) :
    (∑ i, partials P Q i) ≤ 2*((∑ v, z v) + 2 + (attachments Q).card) := by
  let cost (v : Aux.V I) := z v + Network.endDegree ends (.inl v) +
    (network P L).cutDegree (attachments Q) (.inl v)
  have zero (v : Aux.V I) (free : cost v = 0) : Uniform P Q v := by
    unfold cost at free
    exact h.uniform v (by omega) (by omega) (by omega)
  refine (partials_le P Q cost zero).trans (Nat.mul_le_mul_left 2 ?_)
  unfold cost
  rw [sum_add_distrib,sum_add_distrib,attachment_ordinary]
  exact Nat.add_le_add_right (Nat.add_le_add_left (ends_bound ends Sum.inl_injective) _) _

end LargeTransversals.Census

end

section

/-! # Transport a tour certificate to any order of its row -/

namespace LargeTransversals.Tours
open Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W]

private theorem renamed_outgoing (p : V ≃ W) (A : Finset (V × V)) (w : W) :
    (outgoing (A.image (p.prodCongr p)) w).card = (outgoing A (p.symm w)).card := by
  rw [outgoing,outgoing,filter_image,card_image_of_injective _ (p.prodCongr p).injective]
  apply congrArg Finset.card
  apply filter_congr
  intro a _
  exact p.eq_symm_apply.symm

private theorem renamed_leaving (p : V ≃ W) (A : Finset (V × V)) (S : Finset W) :
    (leaving (A.image (p.prodCongr p)) S).card = (leaving A (S.image p.symm)).card := by
  rw [leaving,leaving,filter_image,card_image_of_injective _ (p.prodCongr p).injective]
  have hit (x : V) : p x ∈ S ↔ x ∈ S.image p.symm := by
    constructor
    · intro h
      exact mem_image.mpr ⟨p x,h,p.symm_apply_apply _⟩
    rintro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rwa [p.apply_symm_apply]
  apply congrArg Finset.card
  apply filter_congr
  intro a _
  exact and_congr (hit a.1) (not_congr (hit a.2))

variable [Fintype V] [Fintype W] {t b : ℕ}

private theorem renamed_boundary (p : V ≃ W) (A : Finset (V × V)) :
    boundary (A.image (p.prodCongr p)) = (boundary A).image p := by
  ext w
  rw [boundary,mem_filter,renamed_outgoing,mem_image]
  simp only [mem_univ,true_and]
  constructor
  · intro h
    exact ⟨p.symm w,mem_filter.mpr ⟨mem_univ _,h⟩,p.apply_symm_apply _⟩
  rintro ⟨v,hv,rfl⟩
  rw [p.symm_apply_apply]
  exact (mem_filter.mp hv).2

/-- The partial-degree count and the exact set of changed edges are invariant
under an arbitrary equivalence of the row indices. -/
def Change.reindex (c : Change V t b) (p : V ≃ W) : Change W t b where
  A := c.A.image (p.prodCongr p)
  L := c.L.image (p.prodCongr p)
  sub := image_subset_image c.sub
  rev := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨x.swap,c.rev x hx,rfl⟩
  regular := by
    intro w
    rw [renamed_outgoing,c.regular]
  expand := by
    intro S hs
    have n := Fintype.card_congr p
    have count := card_image_of_injective S p.symm.injective
    rw [renamed_leaving,← count]
    exact c.expand _ (by omega)
  minority := c.minority.trans_eq (Fintype.card_congr p)
  edges := by rw [card_image_of_injective _ (p.prodCongr p).injective,c.edges]
  partials := by rw [renamed_boundary,card_image_of_injective _ p.injective,c.partials]

end LargeTransversals.Tours

namespace LargeTransversals.Census
open Finset Plus Comparison
variable {I : Type} [DecidableEq I] [Fintype I] {r k len : ℕ} {P : Aux.Raw I r}

/-- Use the actual row as the source of the numbered tour witness. -/
noncomputable def tours {m : ℕ} (order : Fintype.card I = m) (good : Aux.Good P len)
    (Q : Finset (Link I r k)) (i : I) :
    Tours.Change (Fin (m-1)) (changes Q i) (partials P Q i) :=
  (good.change i (row (changed Q) i) (minority Q i)).reindex
    (Fintype.equivFinOfCardEq (by rw [Aux.card_Vi,order]))

end LargeTransversals.Census

end

section

/-! # Passing from incident blocks to the sets counted in the ledger -/

namespace LargeTransversals.Census
open Finset Plus Switching Comparison

variable {I : Type} [DecidableEq I] [Fintype I] {r k : ℕ}
    {P : Aux.Raw I r} {L : Locations I r k} {Q : Finset (Link I r k)}
    {ends : Option (Block I k × Block I k)} {s : Scale}

theorem extra_affected {v : Aux.V I} (inside : v.val ⊆ omitted Q)
    (hit : 0 < (network P L).cutDegree Q (.inl v)) :
    Sum.inl v ∈ affected P L Q ends := by
  by_contra clear
  rw [clean_degree clear,selected_degree,sdiff_eq_empty_iff_subset.mpr inside,card_empty] at hit
  omega

theorem terminal_affected {t : Term k} (hit : 0 < (network P L).cutDegree Q (.inr t)) :
    Sum.inr t ∈ affected P L Q ends := by
  by_contra clear
  rw [clean_degree clear,selected_terminal_degree] at hit
  exact Nat.lt_irrefl _ hit

/-- When no changes survive a closed competitor, external incidence agrees
exactly with having a label outside the omitted pairs. -/
theorem no_changes_iff (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (zero : (changed Q).card = 0) (v : Aux.V I) :
    0 < (network P L).cutDegree Q (.inl v) ↔ ¬v.val ⊆ omitted Q := by
  have free : Sum.inl v ∉ affected P L Q none := by
    simp [affected,Network.changedVertices,card_eq_zero.mp zero]
  rw [clean_degree free,selected_degree]
  by_cases h : v.val ⊆ omitted Q
  · simp [h,sdiff_eq_empty_iff_subset.mpr h]
  have pos : 0 < (v.val \ omitted Q).card :=
    card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp h))
  exact iff_of_true (by omega) h

/-- The set of labels which need the extra allowance for a changed block. -/
def ordinaryMarks (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) : Finset (Finset I) :=
  ((univ : Finset (Aux.V I)).filter fun v => Sum.inl v ∈ affected P L Q ends).image Subtype.val

@[simp] theorem mem_ordinaryMarks (v : Aux.V I) :
    v.val ∈ ordinaryMarks P L Q ends ↔ Sum.inl v ∈ affected P L Q ends := by
  rw [ordinaryMarks,mem_image]
  constructor
  · rintro ⟨u,hu,e⟩
    obtain rfl := Subtype.ext e
    exact (mem_filter.mp hu).2
  intro h
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem ordinaryMarks_card (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) :
    (ordinaryMarks P L Q ends).card ≤ (affected P L Q ends).card := by
  unfold ordinaryMarks
  refine card_image_le.trans (card_le_card_of_injOn Sum.inl ?_ Sum.inl_injective.injOn)
  exact fun _ h => (mem_filter.mp h).2

theorem extra_card (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) (rows : Ledger s I)
    (chosen : rows.omitted = omitted Q)
    (hit : ∀ v : Aux.V I, 0 < rows.used v.val → 0 < (network P L).cutDegree Q (.inl v)) :
    rows.extra.card ≤ ((affected P L Q ends).filter (ordinary (omitted Q))).card := by
  let send : rows.extra → Aux.V I := fun e =>
    ⟨e.val,(mem_powersetCard.mp (mem_filter.mp e.property).1).2⟩
  have inj : Function.Injective (fun e => (Sum.inl (send e) : Block I k)) :=
    fun _ _ eq => Subtype.ext (congrArg (fun v : Aux.V I => v.val) (Sum.inl.inj eq))
  rw [← card_attach (s := rows.extra)]
  refine card_le_card_of_injOn _ ?_ inj.injOn
  intro e _
  have hy : (send e).val ⊆ omitted Q := by
    rw [← chosen]
    exact (mem_powersetCard.mp (mem_filter.mp e.property).1).1
  exact mem_filter.mpr ⟨extra_affected hy (hit _ (mem_filter.mp e.property).2),hy⟩

theorem terminal_card (P : Aux.Raw I r) (L : Locations I r k) (Q : Finset (Link I r k))
    (ends : Option (Block I k × Block I k)) (T : Finset (Term k))
    (hit : ∀ t ∈ T, 0 < (network P L).cutDegree Q (.inr t)) :
    T.card ≤ ((affected P L Q ends).filter terminal).card := by
  refine card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn
  exact fun t ht => mem_filter.mpr ⟨terminal_affected (hit t ht),trivial⟩

theorem same_visited {len : ℕ} (good : Plus.Good P L len)
    (c : (network P L).Covering len (changed Q) ends) (small : (changed Q).card < len)
    {t u : Term k} (hit : 0 < (network P L).cutDegree Q (.inr t))
    (hit' : 0 < (network P L).cutDegree Q (.inr u)) : t.1 = u.1 :=
  good.same_terminals c small (terminal_affected hit) (terminal_affected hit')

end LargeTransversals.Census

end

section

/-!
# Reports from the network of changed links

The ledger contains the physical block counts. Here we derive the other
fields of its report from the competitor's actual links and the local
incidence bounds, using the two auxiliary network certificates.
-/

namespace LargeTransversals.Census
open Finset Plus Switching Comparison

variable {I : Type} [DecidableEq I] [Fintype I] {r k : ℕ} {s : Scale}
    {P : Aux.Raw I r} {L : Locations I r k} {Q : Finset (Link I r k)}
    {ends : Option (Block I k × Block I k)} {z : Aux.V I → ℕ}

/-- Keep the original, numbered tour certificates in the report. -/
noncomputable def Local.report (h : Local P L Q ends z)
    (order : Fintype.card I = s.m) (old : Aux.Good P s.len)
    (c : (network P L).Covering s.len (changed Q) ends) (rows : Ledger s I)
    (charge : rows.deficit = ∑ v, z v)
    (touch : rows.affected.card ≤ (affected P L Q ends).card) : Report s I where
  rows := rows
  orderI := order
  cut := c.cut
  affectedCount := (affected P L Q ends).card
  affectedBound := touch
  nonTour := (nonTour Q).card
  attachments := (attachments Q).card
  changes := changes Q
  partials := partials P Q
  count := c.tally.trans (count Q)
  external := by rw [charge]; exact h.external
  terminal := h.terminal
  partialCount := by rw [charge]; exact h.partialCount
  tours := tours order old Q

/-- The local covering hypotheses follow as soon as a visited ordinary or
terminal block is known to have an incident link. -/
theorem Local.report_cover (h : Local P L Q ends z)
    (order : Fintype.card I = s.m) (old : Aux.Good P s.len) (good : Plus.Good P L s.len)
    (c : (network P L).Covering s.len (changed Q) ends) (rows : Ledger s I)
    (charge : rows.deficit = ∑ v, z v)
    (touch : rows.affected.card ≤ (affected P L Q ends).card)
    (chosen : rows.omitted = omitted Q)
    (T : Finset (Term k)) (num : rows.terminals = T.card)
    (exit : ∀ v : Aux.V I, 0 < rows.used v.val → 0 < (network P L).cutDegree Q (.inl v))
    (leave : ∀ t ∈ T, 0 < (network P L).cutDegree Q (.inr t)) :
    Nonempty ((h.report order old c rows charge touch).account.LocalCover c.cut.count) := by
  exact good.localCover c _ (omitted Q) (congrArg Finset.card chosen.symm) le_rfl
    (extra_card P L Q ends rows chosen exit) (num.trans_le (terminal_card P L Q ends T leave))

/-- End-to-end form for both kinds of competitor. In the short case the
terminal blocks must be attached to one common ordinary block. -/
theorem Local.assemble (h : Local P L Q ends z)
    (order : Fintype.card I = s.m) (old : Aux.Good P s.len) (good : Plus.Good P L s.len)
    (rows : Ledger s I) (charge : rows.deficit = ∑ v, z v)
    (touch : rows.affected.card ≤ (affected P L Q ends).card)
    (chosen : rows.omitted = omitted Q)
    (T : Finset (Term k)) (num : rows.terminals = T.card)
    (exit : ∀ v : Aux.V I, 0 < rows.used v.val → 0 < (network P L).cutDegree Q (.inl v))
    (leave : ∀ t ∈ T, 0 < (network P L).cutDegree Q (.inr t)) :
    ∃ a : Report s I, a.rows = rows ∧ a.cut.oddPath = ends.isSome ∧
      a.cut.edges = (changed Q).card ∧ Nonempty (a.account.LocalCover a.cut.count) ∧
      (a.cut.edges < s.len → ∀ t ∈ T, ∀ u ∈ T, t.1 = u.1) := by
  obtain ⟨c⟩ := h.covering good (by have := s.length_lower; omega)
  refine ⟨h.report order old c rows charge touch,rfl,c.mode,c.tally,
    h.report_cover order old good c rows charge touch chosen T num exit leave,?_⟩
  intro small t ht u hu
  exact same_visited good c (c.tally ▸ (show c.cut.edges < s.len from small))
    (leave t ht) (leave u hu)

end LargeTransversals.Census

end
