module

public import LPTLCT.Lower.Expansion
public import LPTLCT.Lower.Parity

@[expose] public section

section

/-! # The terminal extension of the auxiliary graph -/

namespace LargeTransversals.Plus
open Finset Switching

abbrev Term (k : ℕ) := Fin (k+1) × Bool
abbrev Block (I : Type) (k : ℕ) := Aux.V I ⊕ Term k
abbrev Link (I : Type) (r k : ℕ) :=
  Aux.Edge I r ⊕ (Term k × Option (Fin (r-1)))

/-- The two terminals numbered `(i,false)` and `(i,true)` have one common
attachment and disjoint sets of additional neighbors. -/
structure Locations (I : Type) [DecidableEq I] (r k : ℕ) where
  anchor : Fin (k+1) → Aux.V I
  sat : Term k → Fin (r-1) → Aux.V I
  indep : ∀ i j, i ≠ j → Disjoint (anchor i).val (anchor j).val
  sat_inj : Function.Injective (fun p : Term k × Fin (r-1) => sat p.1 p.2)
  other : ∀ t j i, sat t j ≠ anchor i

variable {I : Type} [DecidableEq I] {r k len : ℕ}

/-- Ordinary end of a terminal link. Index `none` denotes the attachment. -/
def Locations.target (L : Locations I r k) (t : Term k) : Option (Fin (r-1)) → Aux.V I
  | none => L.anchor t.1
  | some j => L.sat t j

def network (P : Aux.Raw I r) (L : Locations I r k) :
    Network (Link I r k) (Block I k) where
  left
    | .inl a => .inl ((Aux.network P).left a)
    | .inr b => .inr b.1
  right
    | .inl a => .inl ((Aux.network P).right a)
    | .inr b => .inl (L.target b.1 b.2)

/-- An ordinary block labelled by a pair contained in `Y`. -/
def ordinary (Y : Finset I) : Block I k → Prop
  | .inl v => v.val ⊆ Y
  | .inr _ => False

def terminal : Block I k → Prop
  | .inl _ => False
  | .inr _ => True

instance (Y : Finset I) : DecidablePred (ordinary (k := k) Y)
  | .inl v => inferInstanceAs (Decidable (v.val ⊆ Y))
  | .inr _ => isFalse id

instance : DecidablePred (terminal (I := I) (k := k))
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

/-- Clearance and the three local assertions for the extended graph. -/
structure Good (P : Aux.Raw I r) (L : Locations I r k) (len : ℕ) : Prop where
  clear : (network P L).Clear len
  sparse : ∀ (R : (network P L).ShortRoute len) (Y : Finset I),
    (R.verts.filter (ordinary Y)).card ≤ 3*(Y.card+2)
  few : ∀ R : (network P L).ShortRoute len, (R.verts.filter terminal).card ≤ 2
  same : ∀ (R : (network P L).ShortRoute len) (t u : Term k),
    .inr t ∈ R.verts → .inr u ∈ R.verts → t.1 = u.1

end LargeTransversals.Plus

end

section

namespace LargeTransversals.Plus
open Finset Switching

variable {I : Type} [DecidableEq I] {r k len : ℕ} {P : Aux.Raw I r}
    {L : Locations I r k}

namespace Locations
variable (L : Locations I r k)

@[simp] theorem target_none (t : Term k) : L.target t none = L.anchor t.1 := rfl

@[simp] theorem target_some (t : Term k) (j : Fin (r-1)) : L.target t (some j) = L.sat t j := rfl

theorem anchor_inj : Function.Injective L.anchor := by
  intro i j hij
  by_contra ne
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (L.anchor i).val.card by
    rw [(L.anchor i).property]; decide)
  exact disjoint_left.mp (L.indep i j ne) hx (hij ▸ hx)

theorem target_inj (t : Term k) : Function.Injective (L.target t) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact (L.other _ _ _ h.symm).elim
  · exact (L.other _ _ _ h).elim
  case some.some i j =>
    have eq : (t,i) = (t,j) := L.sat_inj h
    exact congrArg some (Prod.mk.inj eq).2

/-- A satellite can be reached by a unique terminal link. -/
theorem sat_unique {t u : Term k} {i : Fin (r-1)} {j : Option (Fin (r-1))}
    (h : L.sat t i = L.target u j) : t = u ∧ some i = j := by
  cases j with
  | none => exact (L.other _ _ _ h).elim
  | some j =>
    have eq : (t,i) = (u,j) := L.sat_inj h
    exact ⟨(Prod.mk.inj eq).1,congrArg some (Prod.mk.inj eq).2⟩

theorem number_eq {t u : Term k} {i j : Option (Fin (r-1))}
    (h : L.target t i = L.target u j) : t.1 = u.1 := by
  cases i with
  | some _ => exact congrArg Prod.fst (L.sat_unique h).1
  | none =>
    cases j with
    | some _ => exact (L.other _ _ _ h.symm).elim
    | none => exact L.anchor_inj h

/-- A matching of `k+1` labels cannot be contained in a set of `2*k` indices. -/
theorem anchor_outside (X : Finset I) (size : X.card = 2*k) :
    ∃ i, ¬ (L.anchor i).val ⊆ X := by
  by_contra! sub
  have cover : univ.biUnion (fun i => (L.anchor i).val) ⊆ X :=
    biUnion_subset.mpr fun i _ => sub i
  have dis : (↑(univ : Finset (Fin (k+1))) : Set _).PairwiseDisjoint
      (fun i => (L.anchor i).val) := fun i _ j _ h => L.indep i j h
  have small := card_le_card cover
  rw [card_biUnion dis] at small
  simp only [(show ∀ i, (L.anchor i).val.card = 2 from fun i => (L.anchor i).property),
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at small
  omega

end Locations

/-- Distinct selected ordinary vertices cannot be joined by a short run
of the original network. -/
def Separated (P : Aux.Raw I r) (L : Locations I r k) (len : ℕ) : Prop :=
  ∀ (t u : Term k) (i j : Option (Fin (r-1))) (l : List (Aux.Edge I r)),
    (Aux.network P).Run (L.target t i) (L.target u j) l →
      l.length ≤ len → L.target t i = L.target u j

@[simp] theorem left_inl (P : Aux.Raw I r) (L : Locations I r k) (e : Aux.Edge I r) :
    (network P L).left (.inl e) = .inl ((Aux.network P).left e) := rfl

@[simp] theorem right_inl (P : Aux.Raw I r) (L : Locations I r k) (e : Aux.Edge I r) :
    (network P L).right (.inl e) = .inl ((Aux.network P).right e) := rfl

@[simp] theorem left_inr (P : Aux.Raw I r) (L : Locations I r k)
    (t : Term k) (j : Option (Fin (r-1))) :
    (network P L).left (.inr (t,j)) = .inr t := rfl

@[simp] theorem right_inr (P : Aux.Raw I r) (L : Locations I r k)
    (t : Term k) (j : Option (Fin (r-1))) :
    (network P L).right (.inr (t,j)) = .inl (L.target t j) := rfl

theorem from_terminal {t : Term k} {e : Link I r k} {v : Block I k}
    (h : (network P L).step e (.inr t) v) :
    ∃ j : Option (Fin (r-1)), e = .inr (t,j) ∧ v = .inl (L.target t j) := by
  rcases e with e | ⟨u,j⟩
  · simp [Network.step] at h
  refine ⟨j,?_⟩
  simp only [Network.step,left_inr,right_inr,Sum.inr.injEq,reduceCtorEq,
    false_and,or_false] at h
  rcases h with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

end LargeTransversals.Plus

end

section

/-! # Choosing all terminal locations by one greedy packing -/

namespace LargeTransversals.Plus
open Finset Switching

variable {I : Type} [DecidableEq I] {r k len a : ℕ} {P : Aux.Raw I r}

private def Apart (P : Aux.Raw I r) (len : ℕ) (x y : Aux.V I) : Prop :=
  Disjoint x.val y.val ∧ ∀ l, (Aux.network P).Run x y l → len < l.length

omit [DecidableEq I] in
private theorem Apart.symm {x y : Aux.V I} (h : Apart P len x y) : Apart P len y x :=
  ⟨h.1.symm,fun l w => by simpa only [List.length_reverse] using h.2 l.reverse w.flip⟩

omit [DecidableEq I] in
private theorem Apart.ne {x y : Aux.V I} (h : Apart P len x y) : x ≠ y := by
  rintro rfl
  exact Nat.not_lt_zero _ (h.2 [] .nil)

variable [Fintype I]

/-- We can also keep every satellite pair disjoint from every other selected
label. Excluding overlapping labels costs only two stars per point. -/
private noncomputable def blocked (P : Aux.Raw I r) (len : ℕ) (x : Aux.V I) : Finset (Aux.V I) :=
  Aux.ball (Aux.network P) x len ∪
    (x.val.biUnion fun i => (univ : Finset (Aux.Vi i)).image Subtype.val)

private theorem blocked_bound (P : Aux.Raw I r) (x : Aux.V I)
    (mass : (100*(r+1))^len ≤ a) :
    (blocked P len x).card ≤ a + 2*(Fintype.card I-1) := by
  have ball := (Aux.network_ball P x len).trans
    ((Nat.pow_le_pow_left (show 8*(r+1)+1 ≤ 100*(r+1) by omega) len).trans mass)
  have star (i : I) (_ : i ∈ x.val) :
      ((univ : Finset (Aux.Vi i)).image Subtype.val).card ≤ Fintype.card I - 1 :=
    card_image_le.trans (by rw [card_univ,Aux.card_Vi])
  unfold blocked
  refine (card_union_le _ _).trans (Nat.add_le_add ball ?_)
  simpa only [x.property] using
    card_biUnion_le_card_mul x.val _ (Fintype.card I-1) star

private theorem apart_of_free {x y : Aux.V I} (free : y ∉ blocked P len x) :
    Apart P len x y := by
  constructor
  · refine disjoint_left.mpr ?_
    intro i hi hy
    exact free (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨i,hi,mem_image.mpr ⟨⟨y,hy⟩,mem_univ _,rfl⟩⟩)))
  intro l w
  by_contra! short
  exact free (mem_union.mpr (.inl (Aux.mem_ball.mpr ⟨l,w,short⟩)))

private theorem packing (P : Aux.Raw I r) (mass : (100*(r+1))^len ≤ a)
    (n : ℕ) (fits : n * (a + 2*(Fintype.card I-1)) < (Fintype.card I).choose 2) :
    ∃ S : Finset (Aux.V I), S.card = n ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart P len x y := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    have fits' : n * (a + 2*(Fintype.card I-1)) < (Fintype.card I).choose 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) fits
    obtain ⟨S,count,old⟩ := ih fits'
    have bad : (S.biUnion (blocked P len)).card < (univ : Finset (Aux.V I)).card := by
      refine lt_of_le_of_lt (card_biUnion_le_card_mul S _ _
        (fun x _ => blocked_bound P x mass)) ?_
      rwa [count,card_univ,Aux.card_V]
    have available : ∃ y, y ∉ S.biUnion (blocked P len) := by
      by_contra! all
      exact bad.not_ge (card_le_card (fun y _ => all y))
    obtain ⟨y,hy⟩ := available
    have separated (x : Aux.V I) (hx : x ∈ S) : Apart P len x y :=
      apart_of_free (fun h => hy (mem_biUnion.mpr ⟨x,hx,h⟩))
    have fresh : y ∉ S := fun h => (separated y h).ne rfl
    refine ⟨insert y S,by rw [card_insert_of_notMem fresh,count],?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with ey | hu'
    · subst u
      rcases mem_insert.mp hv with fy | hv'
      · exact (ne fy.symm).elim
      exact (separated v hv').symm
    rcases mem_insert.mp hv with fy | hv'
    · subst v
      exact separated u hu'
    exact old u hu' v hv' ne

private abbrev Spot (r k : ℕ) := Fin (k+1) ⊕ (Term k × Fin (r-1))

private def addr (t : Term k) : Option (Fin (r-1)) → Spot r k
  | none => .inl t.1
  | some j => .inr (t,j)

private theorem enough_space {m : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (lower : a < m) (many : 100*r*k ≤ a) :
    Fintype.card (Spot r k) * (a + 2*(m-1)) < m.choose 2 := by
  have places : Fintype.card (Spot r k) ≤ 4*r*k := by
    simp only [Spot,Term,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have one : r-1+1 = r := by omega
    have q := Nat.mul_le_mul_left (2*r) (show k+1 ≤ 2*k by omega)
    have eq : (k+1)*2*(r-1)+(k+1)*2 = (k+1)*2*r := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,one]
    linarith only [q,eq,hk]
  have weight : a + 2*(m-1) ≤ 3*(m-1) := by omega
  have estimate := Nat.mul_le_mul places weight
  have t := Nat.mul_le_mul_left (100*r) hk
  rw [Nat.mul_assoc 100 r k] at many t
  have hi : 24*r*k+2 ≤ m := by rw [Nat.mul_assoc]; omega
  have pos : 0 < m-1 := by omega
  have final := Nat.mul_le_mul_right (m-1) hi
  rw [Nat.choose_two_right]
  have gap : 2*(Fintype.card (Spot r k)*(a+2*(m-1))) + 2 ≤ m*(m-1) := by
    linarith only [estimate,final,pos]
  omega

/-- Select the matching, the satellites, and the short-distance exclusion
simultaneously. This argument does not need any randomness assumption on P. -/
theorem choose_locations (P : Aux.Raw I r) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (lower : a < Fintype.card I) (many : 100*r*k ≤ a)
    (mass : (100*(r+1))^len ≤ a) :
    ∃ L : Locations I r k, Separated P L len := by
  obtain ⟨S,count,sep⟩ := packing P mass _ (enough_space hr hk lower many)
  let f : Spot r k ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe,count])
  have different (u v : Spot r k) (h : u ≠ v) : Apart P len (f u).val (f v).val :=
    sep _ (f u).property _ (f v).property (fun e => h (f.injective (Subtype.ext e)))
  let L : Locations I r k := {
    anchor := fun i => (f (.inl i)).val
    sat := fun t j => (f (.inr (t,j))).val
    indep := fun i j h => (different (.inl i) (.inl j) (by simp [h])).1
    sat_inj := fun _ _ e => Sum.inr.inj (f.injective (Subtype.ext e))
    other := fun t j i => (different (.inr (t,j)) (.inl i) (by simp)).ne }
  have target (t : Term k) (i : Option (Fin (r-1))) :
      L.target t i = (f (addr t i)).val := by cases i <;> rfl
  refine ⟨L,?_⟩
  intro t u i j l w short
  rw [target,target] at w ⊢
  by_cases same : addr t i = addr u j
  · rw [same]
  exact (short.not_gt ((different _ _ same).2 l w)).elim

end LargeTransversals.Plus

end

section

/-! # Short runs in the graph extended by terminals -/

namespace LargeTransversals.Plus
open Finset Switching

variable {I : Type} [DecidableEq I] {r k len : ℕ} {P : Aux.Raw I r}
    {L : Locations I r k} {l : List (Link I r k)} {x : Aux.V I}
    {v : Block I k} {t u : Term k}

/-- Follow an ordinary run until it finishes or reaches its first terminal. -/
theorem ordinary_start (p : (network P L).Run (.inl x) v l) :
    (∃ (y : Aux.V I) (a : List (Aux.Edge I r)),
      v = .inl y ∧ l = a.map Sum.inl ∧ (Aux.network P).Run x y a) ∨
    (∃ (a : List (Aux.Edge I r)) (t : Term k) (i : Option (Fin (r-1))) (b : List (Link I r k)),
      l = a.map Sum.inl ++ .inr (t,i) :: b ∧
      (Aux.network P).Run x (L.target t i) a ∧ (network P L).Run (.inr t) v b) := by
  induction l generalizing x with
  | nil =>
    cases p
    exact Or.inl ⟨_,[],rfl,rfl,.nil⟩
  | cons e l ih =>
    cases p with
    | @cons _ y _ _ _ h w =>
      rcases e with e | ⟨t,i⟩
      · obtain ⟨z,rfl,step⟩ : ∃ z : Aux.V I, y = .inl z ∧ (Aux.network P).step e x z := by
          rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
          · exact ⟨_,hy.symm,.inl ⟨Sum.inl.inj hx,rfl⟩⟩
          exact ⟨_,hy.symm,.inr ⟨Sum.inl.inj hx,rfl⟩⟩
        rcases ih w with ⟨z',a,hv,rfl,old⟩ | ⟨a,t,i,b,rfl,old,rest⟩
        · exact .inl ⟨z',e::a,hv,rfl,.cons step old⟩
        exact .inr ⟨e::a,t,i,b,rfl,.cons step old,rest⟩
      simp only [Network.step,left_inr,right_inr,reduceCtorEq,false_and,false_or,
        Sum.inl.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact .inr ⟨[],t,i,l,rfl,.nil,w⟩

theorem terminal_start (p : (network P L).Run (.inr t) v l) (h : l ≠ []) :
    ∃ i b, l = .inr (t,i) :: b ∧ (network P L).Run (.inl (L.target t i)) v b := by
  cases p with
  | nil => exact (h rfl).elim
  | cons step w =>
    obtain ⟨i,rfl,rfl⟩ := from_terminal step
    exact ⟨i,_,rfl,w⟩

namespace Separated
variable (sep : Separated P L len)

include sep in
/-- A satellite on a short closed trail would have to be joined to the next
terminal by the very same link. -/
theorem no_satellite (t : Term k) (i : Fin (r-1)) :
    ¬(network P L).Bad len (.inr (t,some i)) := by
  intro bad
  obtain ⟨m,p,_,fresh,short⟩ := bad.detour
  have w : (network P L).Run (.inl (L.target t (some i))) (.inr t) m.reverse := p.flip
  rcases ordinary_start w with ⟨_,_,h,_⟩ | ⟨a,u,j,b,h,old,_⟩
  · cases h
  have small : a.length ≤ len := by
    have eq := congrArg List.length h
    simp only [List.length_reverse,List.length_append,List.length_map,List.length_cons] at eq
    omega
  have eq := sep t u (some i) j a old small
  obtain ⟨rfl,rfl⟩ := L.sat_unique eq
  apply fresh
  rw [← List.mem_reverse,h]
  exact List.mem_append.mpr (.inr (List.mem_cons_self))

include sep in
/-- No terminal link belongs to a short closed trail. Once the satellite
links are excluded the attachment is the only incident edge left. -/
theorem no_link (t : Term k) (i : Option (Fin (r-1))) :
    ¬(network P L).Bad len (.inr (t,i)) := by
  cases i with
  | some j => exact sep.no_satellite t j
  | none =>
    intro bad
    obtain ⟨m,p,nd,fresh,short⟩ := bad.detour
    let e : Link I r k := .inr (t,none)
    have w : (network P L).Run (.inr t) (.inl (L.anchor t.1)) m := p
    have cycle : (network P L).Run (.inl (L.anchor t.1)) (.inl (L.anchor t.1))
        (e::m) := .cons (.inr ⟨rfl,rfl⟩) w
    have nz : m ≠ [] := by rintro rfl; cases w
    obtain ⟨j,b,h,_⟩ := terminal_start w nz
    cases j with
    | none => exact fresh (h.symm ▸ List.mem_cons_self)
    | some j =>
      have hj : (Sum.inr (t,some j) : Link I r k) ∈ m := h.symm ▸ List.mem_cons_self
      exact sep.no_satellite t j ⟨_,_,cycle,List.nodup_cons.mpr ⟨fresh,nd⟩,
        List.mem_cons_of_mem _ hj,short⟩

include sep in
theorem clear (old : (Aux.network P).Clear len) : (network P L).Clear len := by
  intro e bad
  obtain ⟨v,l,p,nd,he,short⟩ := bad
  have no (t : Term k) (i : Option (Fin (r-1))) :
      (Sum.inr (t,i) : Link I r k) ∉ l :=
    fun h => sep.no_link t i ⟨_,_,p,nd,h,short⟩
  rcases v with x | t
  · rcases ordinary_start p with ⟨y,a,eq,rfl,u⟩ | ⟨a,t,i,b,rfl,_,_⟩
    · obtain rfl := Sum.inl.inj eq
      obtain ⟨f,hf,_⟩ := List.mem_map.mp he
      exact old f ⟨_,a,u,List.Nodup.of_map _ nd,hf,by simpa using short⟩
    exact no t i (List.mem_append.mpr (.inr List.mem_cons_self))
  have nz : l ≠ [] := fun h => List.not_mem_nil (h ▸ he)
  obtain ⟨i,b,rfl,_⟩ := terminal_start p nz
  exact no t i List.mem_cons_self

include sep in
/-- Even a non-simple short run between terminals cannot change the number
of the anchor, since successive terminal visits use the same ordinary point. -/
theorem same_run (w : (network P L).Run (.inr t) (.inr u) l)
    (short : l.length ≤ len) : t.1 = u.1 := by
  suffices ∀ n (m : List (Link I r k)) (z : Term k), m.length ≤ n → m.length ≤ len →
      (network P L).Run (.inr z) (.inr u) m → z.1 = u.1 from
    this l.length l t le_rfl short w
  intro n
  induction n with
  | zero =>
    intro m z small _ p
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
    cases p
    rfl
  | succ n ih =>
    intro m z small hl p
    by_cases nil : m = []
    · subst m
      cases p
      rfl
    obtain ⟨i,c,rfl,s⟩ := terminal_start p nil
    rcases ordinary_start s with ⟨_,_,h,_⟩ | ⟨a,y,j,b,rfl,old,rest⟩
    · cases h
    simp only [List.length_cons,List.length_append,List.length_map] at small hl
    have hit := sep z y i j a old (by omega)
    exact (L.number_eq hit).trans (ih b y (by omega) (by omega) rest)

private theorem between {E V : Type} [DecidableEq V] {g : Network E V} {x y u v : V}
    {m : List E} (p : g.Run x y m) (hu : u ∈ g.runList x m) (hv : v ∈ g.runList x m) :
    ∃ a, g.Run u v a ∧ a.length ≤ m.length := by
  induction p with
  | nil =>
    simp only [Network.runList,List.mem_singleton] at hu hv
    subst u v
    exact ⟨[],.nil,le_rfl⟩
  | @cons x y z e l h w ih =>
    rw [Network.runList_step h,List.mem_cons] at hu hv
    rcases hu with rfl | hm
    · obtain ⟨a,b,eq,q,_⟩ := (Network.Run.cons h w).pivot
        ((show v ∈ g.runList _ (e::l) from by rw [Network.runList_step h,List.mem_cons]; exact hv))
      exact ⟨a,q,by rw [eq]; simp⟩
    rcases hv with rfl | hn
    · obtain ⟨a,b,eq,q,_⟩ := (Network.Run.cons h w).pivot
        ((show u ∈ g.runList _ (e::l) from by rw [Network.runList_step h]; exact List.mem_cons_of_mem _ hm))
      exact ⟨a.reverse,q.flip,by rw [eq]; simp⟩
    obtain ⟨a,q,le⟩ := ih hm hn
    exact ⟨a,q,le.trans (by simp)⟩

include sep in
theorem same (R : (network P L).ShortRoute len) (t u : Term k)
    (ht : .inr t ∈ R.verts) (hu : .inr u ∈ R.verts) : t.1 = u.1 := by
  obtain ⟨_,w,h⟩ := between R.run (List.mem_toFinset.mp ht) (List.mem_toFinset.mp hu)
  exact sep.same_run w (h.trans R.short)

include sep in
theorem few (R : (network P L).ShortRoute len) : (R.verts.filter terminal).card ≤ 2 := by
  rcases (R.verts.filter terminal).eq_empty_or_nonempty with h | ⟨v,h⟩
  · simp [h]
  rcases v with v | t
  · exact ((mem_filter.mp h).2 : False).elim
  have sub : R.verts.filter terminal ⊆ {.inr (t.1,false),.inr (t.1,true)} := by
    rintro (v | ⟨i,b⟩) hv
    · exact ((mem_filter.mp hv).2 : False).elim
    have eq : t.1 = i := sep.same R t (i,b) (mem_filter.mp h).1 (mem_filter.mp hv).1
    subst i
    cases b <;> simp
  exact (card_le_card sub).trans (by simp)

end Separated
end LargeTransversals.Plus

end

section

/-! # Bounding the ordinary labels on a short path after extension -/

namespace LargeTransversals.Plus
open Finset Switching

variable {I : Type} [DecidableEq I] {r k len : ℕ} {P : Aux.Raw I r}
    {L : Locations I r k} {l : List (Link I r k)} {a : List (Aux.Edge I r)}
    {x y : Aux.V I} {v w : Block I k}

private theorem old_step {e : Aux.Edge I r} (s : (Aux.network P).step e x y) :
    (network P L).step (.inl e) (.inl x) (.inl y) := by
  simpa only [Network.step,left_inl,right_inl,Sum.inl.injEq] using s

private theorem old_list (L : Locations I r k) (u : (Aux.network P).Run x y a) :
    (network P L).runList (.inl x) (a.map Sum.inl) =
      ((Aux.network P).runList x a).map Sum.inl := by
  induction u with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,Network.runList_step (old_step h),ih,Network.runList_step h,
      List.map_cons]

private theorem first_list (u : (Aux.network P).Run x y a)
    (t : Term k) (i : Option (Fin (r-1))) (b : List (Link I r k))
    (hy : y = L.target t i) :
    (network P L).runList (.inl x) (a.map Sum.inl ++ .inr (t,i) :: b) =
      ((Aux.network P).runList x a).map Sum.inl ++ (network P L).runList (.inr t) b := by
  induction u with
  | nil =>
    subst_vars
    have step : (network P L).step (.inr (t,i)) (.inl (L.target t i)) (.inr t) :=
      .inr ⟨rfl,rfl⟩
    rw [List.map_nil,List.nil_append,Network.runList_step step]
    rfl
  | cons h _ ih =>
    rw [List.map_cons,List.cons_append,Network.runList_step (old_step h),ih hy,
      Network.runList_step h,List.map_cons,List.cons_append]

variable [Fintype I]

private theorem old_count (good : Aux.Good P len) (u : (Aux.network P).Run x y a)
    (nd : a.Nodup) (short : a.length ≤ len) (Y : Finset I) :
    ((((Aux.network P).runList x a).map
      (Sum.inl : Aux.V I → Block I k)).toFinset.filter (ordinary Y)).card ≤ Y.card + 2 := by
  let R : (Aux.network P).ShortRoute len := ⟨x,y,a,u,nd,short⟩
  have small : (R.verts.filter fun e => e.val ⊆ Y).card ≤ Y.card + 2 := by
    rw [R.verts_eq]
    exact good.sparse x y a u nd short Y
  apply le_trans _ ((card_image_le (f := (Sum.inl : Aux.V I → Block I k))).trans small)
  apply card_le_card
  intro v hv
  obtain ⟨hm,hy⟩ := mem_filter.mp hv
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr he,hy⟩,rfl⟩

private def initial : Block I k → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Each terminal pays for the ordinary interval immediately following it.
The initial interval is charged separately if the first vertex is ordinary. -/
private theorem intervals (good : Aux.Good P len) (clear : (network P L).Clear len)
    (Y : Finset I) (p : (network P L).Run v w l) (nd : l.Nodup)
    (short : l.length ≤ len) (n : ℕ) (budget : l.length < n) :
    (((network P L).runList v l).toFinset.filter (ordinary Y)).card ≤
      ((((network P L).runList v l).toFinset.filter terminal).card + initial v) * (Y.card+2) := by
  induction n generalizing v l with
  | zero => omega
  | succ n ih =>
    rcases v with x | t
    · rcases ordinary_start p with ⟨y,a,_,rfl,u⟩ | ⟨a,t,i,b,rfl,u,q⟩
      · rw [old_list L u]
        apply (old_count good u (List.Nodup.of_map _ nd) (by simpa using short) Y).trans
        rw [initial,Nat.add_mul,Nat.one_mul]
        exact Nat.le_add_left _ _
      obtain ⟨nda,ndb,_⟩ := List.nodup_append.mp nd
      have size : a.length + (b.length + 1) ≤ len := by simpa using short
      have first := old_count (k := k) good u (List.Nodup.of_map _ nda) (by omega) Y
      have hb : b.length < n := by
        simp only [List.length_append,List.length_cons,List.length_map] at budget
        omega
      have more := ih q (List.nodup_cons.mp ndb).2 (by omega) hb
      simp only [initial,Nat.add_zero] at more
      rw [first_list u t i b rfl,List.toFinset_append,filter_union,initial,Nat.add_mul,
        Nat.one_mul,Nat.add_comm _ (Y.card+2)]
      refine (card_union_le _ _).trans (Nat.add_le_add first (more.trans ?_))
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset_filter _ (subset_union_right)))
    by_cases nil : l = []
    · subst l
      rw [Network.runList,List.toFinset_cons,filter_insert]
      simp [ordinary]
    obtain ⟨i,b,rfl,q⟩ := terminal_start p nil
    have step : (network P L).step (.inr (t,i)) (.inr t) (.inl (L.target t i)) := .inl ⟨rfl,rfl⟩
    have simple := p.simple_of_short nd short clear
    rw [Network.runList_step step,List.nodup_cons] at simple
    have next := ih q (List.nodup_cons.mp nd).2 (by simp at short; omega) (by simpa using budget)
    have fresh : Sum.inr t ∉
        (((network P L).runList (.inl (L.target t i)) b).toFinset.filter terminal) :=
      fun h => simple.1 (List.mem_toFinset.mp (mem_filter.mp h).1)
    rw [Network.runList_step step,List.toFinset_cons,filter_insert,filter_insert]
    simpa only [initial,ordinary,terminal,↓reduceIte,card_insert_of_notMem fresh,
      Nat.add_zero] using next

theorem Separated.sparse (sep : Separated P L len) (good : Aux.Good P len)
    (R : (network P L).ShortRoute len) (Y : Finset I) :
    (R.verts.filter (ordinary Y)).card ≤ 3*(Y.card+2) := by
  have count := intervals good (sep.clear good.clear) Y R.run R.nodup R.short (R.edges.length+1) (Nat.lt_succ_self _)
  have bonus : initial R.start ≤ 1 := by cases R.start <;> simp [initial]
  exact count.trans (Nat.mul_le_mul_right _ (show
    (R.verts.filter terminal).card + initial R.start ≤ 3 from
      (Nat.add_le_add (sep.few R) bonus)))

theorem Separated.good (sep : Separated P L len) (old : Aux.Good P len) : Good P L len :=
  ⟨sep.clear old.clear,sep.sparse old,sep.few,sep.same⟩

end LargeTransversals.Plus

end

section

/-! # Terminal extension at the scale of the construction -/

namespace LargeTransversals.Plus
open Finset Switching Comparison

variable {I : Type} [Fintype I] [DecidableEq I] {r k len a : ℕ} {P : Aux.Raw I r}

/-- The auxiliary graph extends by two terminal blocks at each anchor of a
matching. The separation and sparsity conclusions apply to every short path. -/
theorem exists_good (hr : 1 ≤ r) (hk : 1 ≤ k)
    (m : Fintype.card I = 5*(4*k-1)*a+1) (many : 100*r*k ≤ a)
    (mass : (100*(r+1))^len ≤ a) (good : Aux.Good P len) :
    ∃ L : Locations I r k, Good P L len := by
  have times : a ≤ 5*(4*k-1)*a := by
    simpa only [one_mul] using Nat.mul_le_mul_right a (show 1 ≤ 5*(4*k-1) by omega)
  obtain ⟨L,sep⟩ := choose_locations P hr hk (by omega) many mass
  exact ⟨L,sep.good good⟩

/-- At the chosen scale the only remaining size check is the power lower
bound on the number of indices. -/
theorem scale_good (s : Scale) (m : Fintype.card I = s.m)
    (mass : (100*(s.r+1))^s.len ≤ s.a) {P : Aux.Raw I s.r} (good : Aux.Good P s.len) :
    ∃ L : Locations I s.r s.k, Good P L s.len := by
  have many : 100*s.r*s.k ≤ s.a := by
    have a := Nat.mul_le_mul_right s.k (Nat.mul_le_mul (by norm_num : 100 ≤ 10^12)
      (show s.r ≤ s.r^2 from Nat.le_self_pow (by decide) _))
    exact (a.trans s.large).trans ((Nat.le_succ _).trans s.many)
  exact exists_good s.rpos s.kpos (m.trans s.chooseM) many mass good

theorem parameters_good {C₀ n : ℕ} (big : 10^12 ≤ C₀)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (size : 8*(Size.auxOrder C₀ r k)^3 ≤ n)
    {P : Aux.Raw (Fin (Size.auxOrder C₀ r k)) r} (good : Aux.Good P (C₀*r^2*k)) :
    ∃ L : Locations (Fin (Size.auxOrder C₀ r k)) r k, Good P L (C₀*r^2*k) :=
  scale_good (Size.parameters C₀ r k n big hr hk size) (Fintype.card_fin _) le_rfl good

variable {L : Locations I r k}

omit [Fintype I] in
/-- Direct bridge from the extended network to the local comparison ledger. -/
theorem Good.localCover {s : Scale} (good : Good P L s.len)
    {F : Finset (Link I r k)} {ends : Option (Block I k × Block I k)}
    (c : (network P L).Covering s.len F ends) (u : Account s) (Y : Finset I)
    (omitted : Y.card = u.y)
    (touched : u.vertices ≤ ((network P L).changedVertices F ends).card)
    (added : u.b ≤ (((network P L).changedVertices F ends).filter (ordinary Y)).card)
    (tips : u.visited ≤ (((network P L).changedVertices F ends).filter terminal).card) :
    Nonempty (u.LocalCover c.cut.count) :=
  c.localCover u (ordinary Y) terminal touched added tips
    (fun R => by rw [← omitted]; exact good.sparse R Y) good.few

omit [Fintype I] in
/-- With fewer than `len` changes there is at most one route. Every two
terminals that are actually touched have the same matched anchor. -/
theorem Good.same_terminals (good : Good P L len)
    {F : Finset (Link I r k)} {ends : Option (Block I k × Block I k)}
    (c : (network P L).Covering len F ends) (small : F.card < len)
    {t u : Term k}
    (ht : .inr t ∈ (network P L).changedVertices F ends)
    (hu : .inr u ∈ (network P L).changedVertices F ends) : t.1 = u.1 := by
  obtain ⟨i,hi⟩ := c.covers ht
  obtain ⟨j,hj⟩ := c.covers hu
  have count : c.cut.count ≤ 1 := by
    rw [c.cut.count_small (c.tally.symm ▸ small)]
    split <;> decide
  have eq : i = j := Fin.ext (by omega)
  subst j
  exact good.same (c.route i) t u hi hj

end LargeTransversals.Plus

end
