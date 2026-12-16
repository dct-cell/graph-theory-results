module

public import LPTLCT.Upper.Rail.ExpandingPieces
public import LPTLCT.Upper.Rail.Detours
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-!
## Cuts of an unfinished Euler network

A view is any two-colouring consistent with the connections already made
and those pieces which are still collapsed.  At an exposed piece each
outside colour class has even size.  This permits us to work with colours
instead of choosing and repeatedly cutting an explicit Euler tour.
-/

noncomputable def bit (q : Prop) : ℕ := if q then 1 else 0

@[simp] theorem bit_pos {q : Prop} (h : q) : bit q = 1 := ite_eq_left h
@[simp] theorem bit_neg {q : Prop} (h : ¬q) : bit q = 0 := ite_eq_right h

noncomputable def count {A : Type} (s : Finset A) (c : A → Prop) : ℕ :=
  ∑ x ∈ s, bit (c x)

variable {A V : Type} {S T : Finset A} {c : A → Prop}

theorem count_filter (s : Finset A) (p : A → Prop) [DecidablePred p] :
    count s p = (s.filter p).card := by
  calc
    _ = ∑ _x ∈ s.filter p, (1 : ℕ) := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : p x <;> simp [h,bit]
    _ = _ := by simp

@[simp] theorem count_empty (p : A → Prop) : count ∅ p = 0 := by simp [count]

theorem count_insert [DecidableEq A] {x : A} (h : x ∉ S) (p : A → Prop) :
    count (insert x S) p = bit (p x) + count S p := by rw [count,sum_insert h]; rfl

theorem count_mono (h : T ⊆ S) (p : A → Prop) : count T p ≤ count S p := by
  rw [count_filter,count_filter]
  exact card_le_card (filter_subset_filter _ h)

theorem count_congr {d : A → Prop} (h : ∀ x ∈ S, c x ↔ d x) : count S c = count S d :=
  sum_congr rfl fun x hx => congrArg bit (propext (h x hx))

theorem count_sum {p : A → Prop} (s : Finset A) [DecidablePred p] :
    count (s.filter p) c = count s (fun x => p x ∧ c x) := by
  rw [count_filter,count_filter,filter_filter]

theorem count_univ {I : Type} [Fintype I] (f : I → Prop) :
    count univ f = ∑ i, bit (f i) := rfl

/-- Equality of all admissible colours. -/
def Tied (C : (A → Prop) → Prop) (x y : A) : Prop :=
  ∀ c, C c → (c x ↔ c y)

/-- In particular, the colouring of a single component against the rest
is available. -/
def Saturated (C : (A → Prop) → Prop) : Prop :=
  ∀ c : A → Prop, (∀ x y, Tied C x y → (c x ↔ c y)) → C c

/-- Number of open ends of either colour, tested against every view. -/
def Parity (C : (A → Prop) → Prop) (S : Finset A) : Prop :=
  ∀ c, C c → count S c % 2 = 0

variable {C : (A → Prop) → Prop} {x y z : A}

@[refl] theorem Tied.refl (C : (A → Prop) → Prop) (x : A) : Tied C x x :=
  fun _ _ => Iff.rfl

@[symm] theorem Tied.symm (e : Tied C x y) : Tied C y x :=
  fun c hc => (e c hc).symm

theorem Tied.trans (e : Tied C x y) (f : Tied C y z) : Tied C x z :=
  fun c hc => (e c hc).trans (f c hc)

/-- Joining two open ends preserves saturation. -/
theorem Saturated.join (h : Saturated C) (x y : A) :
    Saturated (fun c => C c ∧ (c x ↔ c y)) := by
  intro c hc
  exact ⟨h c (fun v w e => hc v w (fun p hp => e p hp.1)),
    hc x y (fun _ hp => hp.2)⟩

theorem Saturated.component (h : Saturated C) (x : A) : C (Tied C x) :=
  h _ fun _ _ e => ⟨fun f => f.trans e,fun f => f.trans e.symm⟩

theorem Parity.partner (h : Parity C S) (sat : Saturated C) (hx : x ∈ S) :
    ∃ y ∈ S, y ≠ x ∧ Tied C x y := by
  have even := h _ (sat.component x)
  rw [count_filter] at even
  have hit : x ∈ S.filter (Tied C x) := mem_filter.mpr ⟨hx,Tied.refl _ _⟩
  have pos := card_pos.mpr ⟨x,hit⟩
  obtain ⟨y,hy,d⟩ := exists_mem_ne (s := S.filter (Tied C x)) (by omega) x
  exact ⟨y,(mem_filter.mp hy).1,d,(mem_filter.mp hy).2⟩

variable [DecidableEq A]

theorem count_erase_two (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (c : A → Prop) :
    count S c = bit (c x) + (bit (c y) + count ((S.erase x).erase y) c) := by
  have h : y ∈ S.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  rw [← count_insert (notMem_erase y (S.erase x)) c,insert_erase h,
    ← count_insert (notMem_erase x S) c,insert_erase hx]

theorem Parity.erase_two (h : Parity C S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (e : Tied C x y) : Parity C ((S.erase x).erase y) := by
  intro c hc
  have v := h c hc
  rw [count_erase_two hx hy ne, propext (e c hc)] at v
  omega

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Open excursions, indexed by their pair of ends -/

variable {A V : Type} {C : (A → Prop) → Prop} {S : Finset A}
    {b : A → V} {x y : A}

/-- At most two ports per block. -/
def AtMostTwo (b : A → V) (S : Finset A) : Prop :=
  ∀ v, count S (fun x => b x = v) ≤ 2

/-- Every two ports of a common block are equivalent. -/
def Flat (b : A → V) (S : Finset A) (c : A → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, b x = b y → (c x ↔ c y)

theorem AtMostTwo.mono (cap : AtMostTwo b S) {T : Finset A} (h : T ⊆ S) :
    AtMostTwo b T := fun v => (count_mono h _).trans (cap v)

theorem AtMostTwo.only (cap : AtMostTwo b S) (hx : x ∈ S) (hy : y ∈ S)
    (ne : x ≠ y) (eq : b x = b y) {z : A} (hz : z ∈ S) (e : b x = b z) :
    z = x ∨ z = y := by
  classical
  by_contra! nope
  have high := cap (b x)
  rw [count_filter] at high
  have sub : ({x,y,z} : Finset A) ⊆ S.filter (fun u => b u = b x) :=
    insert_subset (mem_filter.mpr ⟨hx,rfl⟩)
      (insert_subset (mem_filter.mpr ⟨hy,eq.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,e.symm⟩)))
  have h := (card_le_card sub).trans high
  rw [card_insert_of_notMem (by simp [ne,nope.1.symm]),
    card_insert_of_notMem (by simpa using nope.2.symm),card_singleton] at h
  omega

/-- The outside excursions of one piece. Each as-yet unpaired
block occurs on a single excursion. -/
structure Excursions (C : (A → Prop) → Prop) (b : A → V) (S : Finset A) where
  pairs : Finset (A × A)
  lie : ∀ u ∈ pairs, u.1 ∈ S ∧ u.2 ∈ S
  cover : ∀ x ∈ S, ∃ u ∈ pairs, x = u.1 ∨ x = u.2
  tally : ∀ v, count S (fun x => b x = v) =
    ∑ u ∈ pairs, (bit (b u.1 = v) + bit (b u.2 = v))
  disj : ∀ u ∈ pairs, ∀ v ∈ pairs, u ≠ v →
    b u.1 ≠ b v.1 ∧ b u.1 ≠ b v.2 ∧ b u.2 ≠ b v.1 ∧ b u.2 ≠ b v.2
  equal : ∀ u ∈ pairs, Tied C u.1 u.2

private theorem choose_two (sat : Saturated C) (par : Parity C S)
    (flat : ∀ c, C c → Flat b S c) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ Tied C x y ∧
      (b x = b y ∨ Set.InjOn b (S : Set A)) := by
  by_cases ok : Set.InjOn b (S : Set A)
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,d,e⟩ := par.partner sat hx
    exact ⟨x,hx,y,hy,d.symm,e,Or.inr ok⟩
  unfold Set.InjOn at ok
  push Not at ok
  obtain ⟨x,hx,y,hy,e,d⟩ := ok
  exact ⟨x,hx,y,hy,d,fun c hc => flat c hc x hx y hy e,Or.inl e⟩

theorem excursions (sat : Saturated C) (par : Parity C S) (cap : AtMostTwo b S)
    (flat : ∀ c, C c → Flat b S c) : Nonempty (Excursions C b S) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,y,hy,d,e,main⟩ := choose_two sat par flat ne
      let T := (S.erase x).erase y
      have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have small : T ⊂ S := ⟨sub,fun h => (notMem_erase y _) (h hy)⟩
      have sep (z : A) (hz : z ∈ T) : b x ≠ b z ∧ b y ≠ b z := by
        obtain ⟨zy,zx,zs⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ S by simpa [T] using hz)
        rcases main with same|inj
        · have dx : b x ≠ b z := fun ez =>
            (cap.only hx hy d same zs ez).elim zx zy
          exact ⟨dx,fun ey => dx (same.trans ey)⟩
        exact ⟨fun eq => zx (inj hx zs eq).symm,fun eq => zy (inj hy zs eq).symm⟩
      obtain ⟨q⟩ := ih T small (par.erase_two hx hy d e) (cap.mono sub)
        (fun c hc i hi j hj => flat c hc i (sub hi) j (sub hj))
      have fresh : (x,y) ∉ q.pairs := by
        intro hp
        exact (notMem_erase y _) (q.lie _ hp).2
      refine ⟨⟨insert (x,y) q.pairs,?_,?_,?_,?_,?_⟩⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl|h
        · exact ⟨hx,hy⟩
        exact ⟨sub (q.lie u h).1,sub (q.lie u h).2⟩
      · intro z hz
        by_cases h : z = x ∨ z = y
        · exact ⟨(x,y),mem_insert_self _ _,h⟩
        have ht : z ∈ T := mem_erase.mpr ⟨fun e => h (Or.inr e),
          mem_erase.mpr ⟨fun e => h (Or.inl e),hz⟩⟩
        obtain ⟨u,hu,eq⟩ := q.cover z ht
        exact ⟨u,mem_insert_of_mem hu,eq⟩
      · intro v
        rw [sum_insert fresh,count_erase_two hx hy d,← q.tally]
        exact (add_assoc _ _ _).symm
      · intro u hu v hv diff
        rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
        · exact (diff rfl).elim
        · obtain ⟨l,r⟩ := q.lie v hv
          exact ⟨(sep _ l).1,(sep _ r).1,(sep _ l).2,(sep _ r).2⟩
        · obtain ⟨l,r⟩ := q.lie u hu
          exact ⟨(sep _ l).1.symm,(sep _ l).2.symm,(sep _ r).1.symm,(sep _ r).2.symm⟩
        exact q.disj u hu v hv diff
      · intro u hu
        rcases mem_insert.mp hu with rfl|hu
        · exact e
        exact q.equal u hu
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨⟨∅,by simp,by simp,by simp,by simp,by simp⟩⟩

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-!
## Splicing open excursions

When the two ports of a block belong to different outside excursions,
we can pass straight through the block. The remaining open ends retain
even multiplicities in every admissible colouring.
-/

variable {A V : Type} {C : (A → Prop) → Prop} {S : Finset A}
    {b : A → V} {x y : A}

/-- All blocks with no pending ends are traversed straight through. -/
def Straight (b : A → V) (S T : Finset A) (c : A → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, b x = b y → count T (fun z => b z = b x) = 0 → (c x ↔ c y)

structure Reduction (C : (A → Prop) → Prop) (b : A → V) (S : Finset A) where
  live : Finset A
  sub : live ⊆ S
  nonempty : live.Nonempty
  profile : ∀ v, count S (fun x => b x = v) = count live (fun x => b x = v) ∨
    (count S (fun x => b x = v) = 2 ∧ count live (fun x => b x = v) = 0)
  views : (A → Prop) → Prop
  accept : ∀ c, C c → Straight b S live c → views c
  flat : ∀ c, views c → Flat b S c
  spread : ∀ c, views c → ∀ p : Prop, (∀ x ∈ live, c x ↔ p) → ∀ x ∈ S, c x ↔ p
  pairs : Excursions views b live

theorem reduce (sat : Saturated C) (par : Parity C S) (cap : AtMostTwo b S)
    (hne : S.Nonempty) : Nonempty (Reduction C b S) := by
  classical
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    by_cases reg : ∀ c, C c → Flat b S c
    · obtain ⟨e⟩ := excursions sat par cap reg
      exact ⟨⟨S,Subset.rfl,hne,fun _ => Or.inl rfl,C,fun _ h _ => h,reg,
        fun _ _ _ h => h,e⟩⟩
    unfold Flat at reg
    push Not at reg
    obtain ⟨c₀,h₀,x,hx,y,hy,eq,diff⟩ := reg
    have bad : ¬ (c₀ x ↔ c₀ y) := by tauto
    have ne : x ≠ y := fun e => bad (e ▸ Iff.rfl)
    let T := (S.erase x).erase y
    have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have small : T ⊂ S := ⟨sub,fun h => (notMem_erase y _) (h hy)⟩
    obtain ⟨z,hz,zx,tie⟩ := par.partner sat hx
    have zy : z ≠ y := fun e => bad (e ▸ tie c₀ h₀)
    have zt : z ∈ T := mem_erase.mpr ⟨zy,mem_erase.mpr ⟨zx,hz⟩⟩
    have ct : count T (fun a => b a = b x) = 0 := by
      have h := cap (b x)
      rw [count_erase_two hx hy ne,bit_pos rfl,bit_pos eq.symm] at h
      change 1 + (1 + count T (fun a => b a = b x)) ≤ 2 at h
      omega
    let D := fun c : A → Prop => C c ∧ (c x ↔ c y)
    have par' : Parity D T :=
      Parity.erase_two (C := D) (fun c hc => par c hc.1) hx hy ne (fun _ h => h.2)
    obtain ⟨r⟩ := ih T small (sat.join x y) par' (cap.mono sub) ⟨z,zt⟩
    have vanish : count r.live (fun a => b a = b x) = 0 :=
      Nat.eq_zero_of_le_zero ((count_mono r.sub _).trans ct.le)
    have accept (c) (hc : C c) (st : Straight b S r.live c) : r.views c :=
      r.accept c ⟨hc,st x hx y hy eq vanish⟩
        (fun u hu v hv => st u (sub hu) v (sub hv))
    -- The recursion only ever imposes equations. To retain the original
    -- view on a discarded block we record it alongside the smaller view.
    let D' := fun c : A → Prop => D c ∧ r.views c
    let Q : Excursions D' b r.live :=
      ⟨r.pairs.pairs,r.pairs.lie,r.pairs.cover,r.pairs.tally,r.pairs.disj,
        fun u hu c hc => r.pairs.equal u hu c hc.2⟩
    refine ⟨⟨r.live,r.sub.trans sub,r.nonempty,?_,D',
      fun c hc st => ⟨⟨hc,st x hx y hy eq vanish⟩,accept c hc st⟩,?_,?_,Q⟩⟩
    · intro v
      rw [count_erase_two hx hy ne]
      by_cases h : b x = v
      · subst v
        rw [bit_pos rfl,bit_pos eq.symm,ct]
        exact Or.inr ⟨rfl,vanish⟩
      rw [bit_neg h,bit_neg (fun e => h (eq.trans e)),zero_add,zero_add]
      exact r.profile v
    · intro c hc u hu v hv e
      by_cases g : b x = b u
      · have lift (w : A) (hw : w ∈ S) (gw : b x = b w) : c x ↔ c w := by
          rcases cap.only hx hy ne eq hw gw with rfl|rfl
          · rfl
          exact hc.1.2
        exact (lift _ hu g).symm.trans (lift _ hv (g.trans e))
      have inside (w : A) (hw : w ∈ S) (gw : b u = b w) : w ∈ T :=
        mem_erase.mpr ⟨fun p => g (eq.trans ((congrArg b p).symm.trans gw.symm)),
          mem_erase.mpr ⟨fun p => g ((congrArg b p).symm.trans gw.symm),hw⟩⟩
      exact r.flat c hc.2 u (inside _ hu rfl) v (inside _ hv e) e
    · intro c hc p hp u hu
      have inner := r.spread c hc.2 p hp
      have atx := (tie c hc.1.1).trans (inner z zt)
      by_cases a : u = x
      · exact a.symm ▸ atx
      by_cases a' : u = y
      · exact a'.symm ▸ (hc.1.2.symm.trans atx)
      exact inner u (mem_erase.mpr ⟨a',mem_erase.mpr ⟨a,hu⟩⟩)

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Reading a finite set cyclically -/

variable {I : Type} {n : ℕ}

def rotation (e : I ≃ Fin n) : Equiv.Perm I :=
  (e.trans (finRotate n)).trans e.symm

@[simp] theorem rotation_apply (e : I ≃ Fin n) (x : I) :
    e (rotation e x) = finRotate n (e x) := e.apply_symm_apply _

theorem rotation_orbit (e : I ≃ Fin n) (x y : I) :
    ∃ k : ℕ, (rotation e ^ k) x = y := by
  have := (e x).neZero
  have get (k : ℕ) : e ((rotation e ^ k) x) = (finRotate n)^[k] (e x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,rotation_apply,ih,
        Function.iterate_succ_apply']
  refine ⟨(e y - e x).val, e.injective ?_⟩
  rw [get, ← finCycle_eq_finRotate_iterate, finCycle_apply]
  rw [add_comm, sub_add_cancel]

theorem orbit_ne {σ : Equiv.Perm I} (orbit : ∀ x y : I, ∃ k : ℕ, (σ ^ k) x = y)
    (i j : I) (hne : i ≠ j) : σ i ≠ i := by
  obtain ⟨k,rfl⟩ := orbit i j
  intro fixed
  apply hne
  clear hne
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Equiv.Perm.mul_apply,fixed,← ih]

theorem orbit_constant {σ : Equiv.Perm I} (orbit : ∀ x y : I, ∃ k : ℕ, (σ ^ k) x = y)
    (c : I → Prop) (next : ∀ x, c x ↔ c (σ x)) (x y : I) : c x ↔ c y := by
  obtain ⟨k,rfl⟩ := orbit x y
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact ih.trans (next _)

/-- A cyclic order also remembers its only possible wrap-around. -/
theorem rotation_step (e : I ≃ Fin n) (x : I) :
    (e (rotation e x)).val = (e x).val + 1 ∨
    ((e x).val + 1 = n ∧ (e (rotation e x)).val = 0) := by
  cases n with
  | zero => exact (e x).elim0
  | succ n =>
    rw [rotation_apply,coe_finRotate]
    split
    · rename_i h
      right
      simp [h]
    exact Or.inl rfl

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Joining the open excursions in a cyclic order

The waypoints are degenerate excursions.  Consequently every connection
has different end blocks, including when all outside ends are on one block.
-/

variable {A V I : Type} {C : (A → Prop) → Prop} {S : Finset A}
    {b : A → V} {W : Finset V}

/-- A list of connections entirely inside one piece. -/
structure Plan (I : Type) [Fintype I] (C : (A → Prop) → Prop) (b : A → V)
    (S : Finset A) (W : Finset V) where
  live : Finset A
  sub : live ⊆ S
  profile : ∀ v, count S (fun x => b x = v) = count live (fun x => b x = v) ∨
    (count S (fun x => b x = v) = 2 ∧ count live (fun x => b x = v) = 0)
  start : I → V
  stop : I → V
  distinct : ∀ i, start i ≠ stop i
  tally : ∀ v, count univ (fun i => start i = v) + count univ (fun i => stop i = v) =
    count live (fun x => b x = v) + 2 * bit (v ∈ W)
  flat : ∀ c, C c → Straight b S live c → Flat b S c
  collect : ∀ c, C c → Straight b S live c → ∀ r : V → Prop,
    (∀ x ∈ live, c x ↔ r (b x)) → (∀ i, r (start i) ↔ r (stop i)) →
      ∃ p : Prop, (∀ x ∈ S, c x ↔ p) ∧ ∀ i, r (start i) ↔ p

theorem tally_pos {X : Type} {T : Finset X} {p : X → Prop} {x : X}
    (hx : x ∈ T) (hp : p x) : 0 < count T p := by
  rw [count_filter]
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩⟩

theorem tally_zero {X : Type} {T : Finset X} {p : X → Prop}
    (hp : ∀ x ∈ T, ¬ p x) : count T p = 0 :=
  sum_eq_zero (fun x hx => bit_neg (hp x hx))

theorem tally_pos_iff {X : Type} {T : Finset X} {p : X → Prop} :
    0 < count T p ↔ ∃ x ∈ T, p x := by simp [count_filter,card_pos,Finset.Nonempty]

section
variable [Fintype I] (q : Plan I C b S W)

theorem Plan.tally_mono (cap : AtMostTwo b S) (off : ∀ x ∈ S, b x ∉ W) (v : V) :
    count univ (fun i => q.start i = v) + count univ (fun i => q.stop i = v) ≤ 2 := by
  rw [q.tally]
  by_cases h : v ∈ W
  · rw [bit_pos h,tally_zero (T := q.live) (p := fun x => b x = v) (fun x hx e => off x (q.sub hx) (e.symm ▸ h))]
  rw [bit_neg h,mul_zero,add_zero]
  exact (cap.mono q.sub) _

theorem Plan.hits (v : V) (either : (∃ i, q.start i = v) ∨ ∃ i, q.stop i = v) :
    v ∈ W ∨ ∃ x ∈ S, b x = v := by
  by_cases h : v ∈ W
  · exact Or.inl h
  have ht := q.tally v
  rw [bit_neg h,mul_zero,add_zero] at ht
  have pos : 0 < count q.live (fun x => b x = v) := by
    rw [← ht]
    rcases either with ⟨i,hi⟩|⟨i,hi⟩
    · exact Nat.add_pos_left (tally_pos (mem_univ i) hi) _
    exact Nat.add_pos_right _ (tally_pos (mem_univ i) hi)
  exact Or.inr (tally_pos_iff.mp (pos.trans_le (count_mono q.sub _)))

end

theorem count_subtype {X : Type} (T : Finset X) (f : X → Prop) :
    count univ (fun x : T => f x.val) = count T f := by
  unfold count
  simpa only [Finset.univ_eq_attach] using sum_attach T (fun x => bit (f x))

theorem count_one {v : V} (W : Finset V) :
    count univ (fun w : W => w.val = v) = bit (v ∈ W) := by
  rw [count_subtype W (fun w => w = v)]
  by_cases h : v ∈ W
  · rw [bit_pos h,count,sum_eq_single v]
    · exact bit_pos rfl
    · exact fun _ _ ne => bit_neg ne
    exact fun out => (out h).elim
  rw [bit_neg h]
  exact tally_zero (fun _ hw e => h (e ▸ hw))

theorem plan (sat : Saturated C) (par : Parity C S) (cap : AtMostTwo b S)
    (hne : S.Nonempty) (hw : W.Nonempty) (off : ∀ x ∈ S, b x ∉ W) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Plan I C b S W) := by
  classical
  obtain ⟨u⟩ := reduce sat par cap hne
  let e := u.pairs
  let I := e.pairs ⊕ W
  let left : I → V := Sum.elim (fun i => b i.val.1) (fun w => w.val)
  let right : I → V := Sum.elim (fun i => b i.val.2) (fun w => w.val)
  let σ := rotation (Fintype.equivFin I)
  have orbit : ∀ i j, ∃ k : ℕ, (σ ^ k) i = j := rotation_orbit _
  have many (i : I) : ∃ j : I, i ≠ j := by
    cases i with
    | inl =>
      obtain ⟨w,h⟩ := hw
      exact ⟨.inr ⟨w,h⟩,by simp⟩
    | inr =>
      obtain ⟨x,hx⟩ := u.nonempty
      obtain ⟨a,ha,_⟩ := e.cover x hx
      exact ⟨.inl ⟨a,ha⟩,by simp⟩
  have sep (i j : I) (diff : i ≠ j) : right i ≠ left j := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact (e.disj _ i.property _ j.property
          (fun h => diff (congrArg _ (Subtype.ext h)))).2.2.1
      | inr w =>
        exact fun h => off _ (u.sub (e.lie _ i.property).2)
          (by rw [show b i.val.2 = w.val from h]; exact w.property)
    | inr w =>
      cases j with
      | inl j =>
        exact fun h => off _ (u.sub (e.lie _ j.property).1)
          (by rw [show b j.val.1 = w.val from h.symm]; exact w.property)
      | inr z => exact fun h => diff (congrArg _ (Subtype.ext h))
  refine ⟨I,inferInstance,⟨⟨u.live,u.sub,u.profile,right,fun i => left (σ i),
    fun i => ?_,?_,fun c hc st => u.flat c (u.accept c hc st),?_⟩⟩⟩
  · obtain ⟨j,ne⟩ := many i
    exact sep _ _ (orbit_ne orbit _ j ne).symm
  · intro v
    have eq : count univ (fun i => left (σ i) = v) =
        count univ (fun i => left i = v) :=
      Equiv.sum_comp σ (fun i => bit (left i = v))
    rw [eq,e.tally]
    unfold count
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,sum_add_distrib]
    have aux (j : A × A → A) : (∑ i : e.pairs, bit (b (j i.val) = v)) =
        ∑ i ∈ e.pairs, bit (b (j i) = v) :=
      count_subtype e.pairs (fun i => b (j i) = v)
    have w := count_one (v := v) W
    unfold count at w
    simp only [left,right,Sum.elim_inl,Sum.elim_inr]
    rw [w,aux Prod.fst,aux Prod.snd]
    omega
  · intro c hc hs r corr step
    have hu := u.accept c hc hs
    have lr (i : I) : r (left i) ↔ r (right i) := by
      cases i with
      | inr => rfl
      | inl i =>
        obtain ⟨hx,hy⟩ := e.lie _ i.property
        exact (corr _ hx).symm.trans ((e.equal _ i.property c hu).trans (corr _ hy))
    obtain ⟨w,h⟩ := hw
    have all (i : I) : r (right i) ↔ r w :=
      orbit_constant orbit (fun j => r (right j))
        (fun j => (step j).trans (lr (σ j))) i (.inr ⟨w,h⟩)
    refine ⟨r w,u.spread c hu _ ?_,all⟩
    intro x hx
    obtain ⟨i,hi,hx⟩ := e.cover x hx
    let j : I := .inl ⟨i,hi⟩
    rcases hx with rfl|rfl
    · exact (corr _ (e.lie i hi).1).trans ((lr j).trans (all j))
    exact (corr _ (e.lie i hi).2).trans (all j)

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## The cyclic system on the first rail -/

abbrev Port (n : ℕ) := Block n × Bool

variable {n d L : ℕ} {p : Position n d → Position n d}

/-- A physical cut on the first rail. A left port lies immediately
before its block, a right port immediately after it. -/
def cut (a : Port n) : ℕ := a.1.2.val + (if a.2 then 1 else 0)

def gate (mask : ℕ → Prop) (a : Port n) : Prop :=
  a.1.1 = false ∧ mask (cut a)

noncomputable def ports (mask : ℕ → Prop) (X : Finset (Block n)) : Finset (Port n) :=
  univ.filter fun a => a.1 ∈ X ∧ gate mask a

@[simp] theorem mem_ports {mask : ℕ → Prop} {X : Finset (Block n)} {a : Port n} :
    a ∈ ports mask X ↔ a.1 ∈ X ∧ gate mask a := by simp [ports]

/-- Blocks with at least one incident selected transition. -/
noncomputable def terminals (mask : ℕ → Prop) (X : Finset (Block n)) : Finset X :=
  univ.filter fun v => ∃ s : Bool, gate mask (v.val,s)

/-- An outside connection imposes an equality of endpoint colours. -/
def Respects (edges : Finset (Port n × Port n)) (c : Port n → Prop) : Prop :=
  ∀ e ∈ edges, c e.1 ↔ c e.2

def Constant {A : Type} (S : Finset A) (c : A → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, c x ↔ c y

/-- Only the first rail is used for transitions. The mask records
exactly where a transition runs through an omitted interval. -/
structure Frame (q : Pieces p L) (J t : ℕ) where
  parts : Finset (Finset (Block n))
  sub : parts ⊆ q.parts
  large : n ≤ 32 * t^(8*J) * ∑ X ∈ parts, X.card
  mask : ℕ → Prop
  wrap : mask 0 ↔ mask n
  skip : ∀ i : Fin n, (∀ X ∈ parts, (false,i) ∉ X) →
    (mask i.val ↔ mask (i.val+1))
  live : ∀ X ∈ parts, (ports mask X).Nonempty
  even : ∀ X ∈ parts, (ports mask X).card % 2 = 0
  sparse : ∀ X ∈ parts, ∀ v : X,
    ((pieceGraph p X).neighborFinset v ∩ terminals mask X).card ≤ d / t^4
  edges : Finset (Port n × Port n)
  parity : ∀ c, Respects edges c → (∑ X ∈ parts, count (ports mask X) c) % 2 = 0
  joined : ∀ c, Respects edges c → (∀ X ∈ parts, Constant (ports mask X) c) →
    ∃ f : Prop, ∀ X ∈ parts, ∀ a ∈ ports mask X, c a ↔ f
  follow : ∀ u : ℕ → Prop, (u 0 ↔ u n) →
    (∀ i : Fin n, (∀ X ∈ parts, (false,i) ∉ X) → (u i.val ↔ u (i.val+1))) →
      Respects edges (fun a => u (cut a))

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Colour equations of one block

The ports lie to the left and right of all the matching positions.
In a block with two ports and two positions, each port connects to
the nearer position. These are four distinct tokens, even if a
matching edge runs from the very first or last vertex of the block.
-/

variable {B : Type} [LinearOrder B]

/-- Local multiplicities of a circuit. -/
structure Profile (l r : Prop) (s : Finset B) : Prop where
  small : s.card ≤ 2
  parity : (bit l + bit r + s.card) % 2 = 0

/-- Equations imposed by linking consecutive tokens within a block. -/
structure Pulse (l r : Prop) (s : Finset B) (u v : Prop) (f : B → Prop) : Prop where
  through : s = ∅ → l → r → (u ↔ v)
  middle : ¬ l → ¬ r → Constant s f
  left : l → ∀ i ∈ s, (∀ j ∈ s, i ≤ j) → (u ↔ f i)
  right : r → ∀ i ∈ s, (∀ j ∈ s, j ≤ i) → (v ↔ f i)

variable {s : Finset B} {l r u v : Prop} {f : B → Prop}

omit [LinearOrder B] in
theorem Profile.state (q : Profile l r s) :
    (s.card % 2 = 0 ∧ (l ↔ r)) ∨ (s.card = 1 ∧ (l ↔ ¬r)) := by
  have h := q.parity
  have lo := q.small
  by_cases hl : l <;> by_cases hr : r <;> simp [hl,hr,bit] at h ⊢ <;> omega

theorem Profile.split (q : Profile l r s) :
    (s = ∅ ∧ (l ↔ r)) ∨ (∃ i, s = {i} ∧ (l ↔ ¬r)) ∨
    ∃ i j, i < j ∧ s = {i,j} ∧ (l ↔ r) := by
  have lo := q.small
  rcases q.state with ⟨even,eq⟩|⟨one,eq⟩
  · by_cases hz : s.card = 0
    · exact Or.inl ⟨card_eq_zero.mp hz,eq⟩
    obtain ⟨i,j,d,e⟩ := card_eq_two.mp (show s.card = 2 by omega)
    rcases lt_or_gt_of_ne d with lt|lt
    · exact Or.inr (Or.inr ⟨i,j,lt,e,eq⟩)
    exact Or.inr (Or.inr ⟨j,i,lt,e.trans (pair_comm _ _),eq⟩)
  obtain ⟨i,e⟩ := card_eq_one.mp one
  exact Or.inr (Or.inl ⟨i,e,eq⟩)

private theorem bit_twice (u : Prop) : (bit u + bit u) % 2 = 0 := by omega

theorem Pulse.parity (p : Pulse l r s u v f) (q : Profile l r s) :
    (bit (l ∧ u) + bit (r ∧ v) + count s f) % 2 = 0 := by
  rcases q.split with ⟨rfl,eq⟩|⟨i,rfl,eq⟩|⟨i,j,lt,rfl,eq⟩
  · by_cases hl : l
    · have hr := eq.mp hl
      simpa only [hl,hr,true_and,count_empty,add_zero,propext (p.through rfl hl hr)]
        using bit_twice v
    have hr := mt eq.mpr hl
    simp [hl,hr,bit]
  · have left (a : l) := p.left a i (mem_singleton_self _) (by simp)
    have right (a : r) := p.right a i (mem_singleton_self _) (by simp)
    by_cases hl : l
    · simpa only [hl,true_and,eq.mp hl,false_and,count,sum_singleton,
        propext (left hl),bit_neg not_false,add_zero] using bit_twice (f i)
    have hr : r := by tauto
    simpa only [hl,true_and,hr,false_and,count,sum_singleton,
      propext (right hr),bit_neg not_false,zero_add] using bit_twice (f i)
  · rw [count_insert (by simpa using lt.ne),count,sum_singleton]
    by_cases hl : l
    · have hr := eq.mp hl
      have a := p.left hl i (by simp) (by simp [lt.le])
      have b := p.right hr j (by simp) (by simp [lt.le])
      simp only [hl,hr,true_and,propext a,propext b]
      omega
    have hr := mt eq.mpr hl
    have e := p.middle hl hr i (by simp) j (by simp)
    simp only [hl,hr,false_and,bit_neg not_false,zero_add,propext e]
    omega

/-- Straightening a block with two ports only needs the outside
colour equality at those ports. -/
theorem Pulse.flat (p : Pulse l r s u v f) (q : Profile l r s) (e : l → r → (u ↔ v)) :
    Constant s f ∧ ∀ i ∈ s, (l → (u ↔ f i)) ∧ (r → (v ↔ f i)) := by
  rcases q.split with ⟨rfl,_⟩|⟨i,rfl,_⟩|⟨i,j,lt,rfl,eq⟩
  · simp [Constant]
  · refine ⟨?_,?_⟩
    · simp [Constant]
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨fun hl => p.left hl _ (by simp) (by simp),
      fun hr => p.right hr _ (by simp) (by simp)⟩
  · by_cases hl : l
    · have hr := eq.mp hl
      have a := p.left hl i (by simp) (by simp [lt.le])
      have b := p.right hr j (by simp) (by simp [lt.le])
      have all (x) (h : x ∈ ({i,j} : Finset B)) : u ↔ f x := by
        rcases mem_insert.mp h with rfl|h
        · exact a
        rw [mem_singleton.mp h]
        exact (e hl hr).trans b
      exact ⟨fun x hx y hy => (all x hx).symm.trans (all y hy),
        fun x hx => ⟨fun _ => all x hx,fun _ => (e hl hr).symm.trans (all x hx)⟩⟩
    have hr := mt eq.mpr hl
    exact ⟨p.middle hl hr,fun _ _ => ⟨fun h => (hl h).elim,fun h => (hr h).elim⟩⟩

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## An order-only form of the two-rail assertion

For a linearly ordered set of contacts, a view respects the pairs of
consecutive contacts if each even prefix contains an even number of
contacts of its colour. On the first rail, two contacts are left free.
Their matching edges are the two end edges of the chain.
-/

variable {I : Type}

/-- Prefix of a family of contact positions. -/
def before (S : Finset I) (z : I → ℕ) (k : ℕ) : Finset I :=
  S.filter fun i => z i < k

def Paired (S : Finset I) (z : I → ℕ) (c : I → Prop) : Prop :=
  ∀ k, (before S z k).card % 2 = 0 → count (before S z k) c % 2 = 0

/-- Two alternating pairings form a connected path. The degenerate
cases of zero and one selected edge are allowed. -/
def Chain [DecidableEq I] (l r : I → ℕ) (S : Finset I) : Prop :=
  S.card ≤ 1 ∨ (S.card % 2 = 0 ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
    ∀ c : I → Prop, Paired ((S.erase u).erase v) l c → Paired S r c →
      ∀ i ∈ S, ∀ j ∈ S, c i ↔ c j)

/-- Exact integer version before eliminating the large-power parameters. -/
def PowerChains : Prop :=
  ∀ (J t n L : ℕ), 32 ≤ J → 16 + J^2 ≤ t → n*t^(2*J) = t^(J^2) →
    1 ≤ L → 2*n ≤ 2^L → 4*(16*L)^2*(2*(L+3)+2) ≤ t →
  ∀ {I : Type} [Fintype I] [DecidableEq I] (l r : I → ℕ),
    Function.Injective l → Function.Injective r → t^(J^2) ≤ Fintype.card I →
    ∃ S : Finset I, Chain l r S ∧ t^(J^2) ≤ 256*t^(14*J)*S.card

/-- The uniform two-rail estimate before instantiating the contacts. -/
def Chains (ε c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} (l r : I → ℕ),
    Function.Injective l → Function.Injective r → Fintype.card I ≤ N →
    ∃ S : Finset I, Chain l r S ∧ c * Fintype.card I ≤ (N : ℝ) ^ ε * S.card

/-- Parameters for subdividing the rail, first into two children and
then into t children when treating batches of t contacts. -/
def Levels (ε δ K : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ t L B : ℕ, 2 ≤ t ∧ 2 ≤ L ∧ 2 ≤ B ∧ 3^L < t ∧
    N*t ≤ t^L ∧ N*3 ≤ 2^B ∧
      ((2*B*L*t^5 : ℕ) : ℝ) * (N : ℝ)^δ ≤ K * (N : ℝ)^ε

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Tracking the colour of an active cut

While scanning the rail, its state toggles at every used matching
position. The colour state toggles only at positions of its colour.
An inactive cut carries no colour. These rules give exactly the local
connections between consecutive positions and active ports.
-/

variable {A B : Type}

@[simp] theorem bit_mod (p : Prop) : bit p % 2 = bit p := by
  by_cases h : p <;> simp [bit,h]

theorem bit_sum_even {p q : Prop} : (bit p + bit q) % 2 = 0 ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

theorem bit_equal {p q : Prop} : bit p = bit q ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b]

theorem bit_residue (k : ℕ) : bit (k % 2 ≠ 0) = k % 2 := by
  by_cases e : k % 2 = 0
  · simp [bit,e]
  have r : k % 2 = 1 := by omega
  simp [bit,r]

theorem Pulse.from_states [LinearOrder A] {s : Finset A} {l r u v : Prop}
    {f : A → Prop} (shape : Profile l r s) (hl : u → l) (hr : v → r)
    (track : (bit u + count s f) % 2 = bit v)
    (mid : ∀ i j, i < j → s = {i,j} → l → (bit u + bit (f i)) % 2 = 0) :
    Pulse l r s u v f := by
  rcases shape.split with ⟨rfl,_⟩|⟨i,rfl,eq⟩|⟨i,j,lt,rfl,eq⟩
  · rw [count_empty,add_zero,bit_mod] at track
    exact ⟨fun _ _ _ => bit_equal.mp track,by simp [Constant],by simp,by simp⟩
  · have one : count {i} f = bit (f i) := by simp [count]
    rw [one] at track
    refine ⟨by simp,by simp [Constant],?_,?_⟩
    · intro l' j hj _
      have nv := mt hr (eq.mp l')
      rw [bit_neg nv] at track
      rw [mem_singleton.mp hj]
      exact bit_sum_even.mp track
    intro r' j hj _
    have nu : ¬u := fun h => eq.mp (hl h) r'
    rw [bit_neg nu,zero_add,bit_mod] at track
    rw [mem_singleton.mp hj]
    exact (bit_equal.mp track).symm
  · have two : count {i,j} f = bit (f i) + bit (f j) := by
      rw [count_insert (by simpa using lt.ne), count,sum_singleton]
    rw [two] at track
    refine ⟨by simp,?_,?_,?_⟩
    · intro nl nr
      rw [bit_neg (mt hl nl),bit_neg (mt hr nr),zero_add] at track
      have e := bit_sum_even.mp track
      intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto
    · intro l' a ha lea
      have ai : a = i := by
        rcases mem_insert.mp ha with h|h
        · exact h
        exact (lt.not_ge ((mem_singleton.mp h) ▸ lea i (by simp))).elim
      rw [ai]
      exact bit_sum_even.mp (mid i j lt rfl l')
    intro r' a ha lea
    have aj : a = j := by
      rcases mem_insert.mp ha with h|h
      · subst a
        exact (lt.not_ge (lea j (by simp))).elim
      exact mem_singleton.mp h
    rw [aj]
    have m := mid i j lt rfl (eq.mpr r')
    apply bit_equal.mp
    have := bit_mod (f j)
    omega

/-- A possibly wrapped pairing of an even set of positions on one rail. -/
def Phase (s : Finset A) (z : A → ℕ) (first : Prop) (c : A → Prop) : Prop :=
  count s c % 2 = 0 ∧ ∃ initial : Prop,
    ∀ k, ((before s z k).card + bit first) % 2 = 0 →
      (count (before s z k) c + bit initial) % 2 = 0

@[simp] theorem mem_before {s : Finset A} {z : A → ℕ} {k : ℕ} {a : A} :
    a ∈ before s z k ↔ a ∈ s ∧ z a < k := mem_filter

theorem before_all (s : Finset A) (z : A → ℕ) (k : ℕ) (h : ∀ i ∈ s, z i < k) :
    before s z k = s := filter_true_of_mem h

theorem before_eq (s : Finset A) (z : A → ℕ) :
    ∃ k, before s z k = s := by
  refine ⟨s.sup z + 1,before_all _ _ _ ?_⟩
  exact fun _ hi => Nat.lt_succ_of_le (le_sup hi)

theorem Paired.even {s : Finset A} {z : A → ℕ} {c : A → Prop}
    (p : Paired s z c) (e : s.card % 2 = 0) : count s c % 2 = 0 := by
  obtain ⟨k,hk⟩ := before_eq s z
  simpa only [hk] using p k (by rw [hk]; exact e)

theorem Paired.phase {s : Finset A} {z : A → ℕ} {c : A → Prop}
    (p : Paired s z c) (e : s.card % 2 = 0) : Phase s z False c := by
  refine ⟨p.even e,False,?_⟩
  simpa [bit,Paired] using p

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## The ports and matching positions on a block -/

variable {n d : ℕ} {p : Position n d → Position n d} {mask : ℕ → Prop}
    {X : Finset (Block n)} {F : Finset (Position n d)} {v : Block n}
    {c : Port n → Prop} {f : Position n d → Prop}

noncomputable def slots (F : Finset (Position n d)) (v : Block n) : Finset (Fin d) :=
  univ.filter fun i => (v,i) ∈ F

@[simp] theorem mem_slots {i : Fin d} : i ∈ slots F v ↔ (v,i) ∈ F := by simp [slots]

def LocalShape (mask : ℕ → Prop) (F : Finset (Position n d)) (v : Block n) :=
  Profile (gate mask (v,false)) (gate mask (v,true)) (slots F v)

def Matches (p : Position n d → Position n d) (F : Finset (Position n d))
    (f : Position n d → Prop) : Prop :=
  ∀ e ∈ F, f e ↔ f (p e)

def Across (mask : ℕ → Prop) (F : Finset (Position n d))
    (c : Port n → Prop) (f : Position n d → Prop) (v : Block n) : Prop :=
  Pulse (gate mask (v,false)) (gate mask (v,true)) (slots F v)
    (c (v,false)) (c (v,true)) (fun i => f (v,i))

theorem ports_fiber (mask : ℕ → Prop) (hv : v ∈ X) (c : Port n → Prop) :
    count ((ports mask X).filter fun a => a.1 = v) c =
      bit (gate mask (v,false) ∧ c (v,false)) + bit (gate mask (v,true) ∧ c (v,true)) := by
  calc
    _ = ∑ b : Bool, bit (gate mask (v,b) ∧ c (v,b)) := by
      let S := (univ : Finset Bool).filter fun b => gate mask (v,b)
      have seteq : ((ports mask X).filter fun a => a.1 = v) =
          S.image (fun b => (v,b)) := by
        ext ⟨u,b⟩
        by_cases h : u = v
        · subst u
          simp [S,hv]
        simp [S,h,Ne.symm h]
      rw [seteq,count,sum_image (by intro a ha b hb e; exact (Prod.mk.inj e).2)]
      unfold S
      rw [sum_filter]
      exact sum_congr rfl fun b _ => by by_cases h : gate mask (v,b) <;> simp [h,bit]
    _ = _ := by rw [Fintype.sum_bool,add_comm]

theorem count_ports (mask : ℕ → Prop) (hv : v ∈ X) :
    count (ports mask X) (fun a => a.1 = v) =
      bit (gate mask (v,false)) + bit (gate mask (v,true)) := by
  have h := ports_fiber mask hv (fun _ => True)
  simp only [and_true] at h
  rw [count_filter]
  rw [count_filter,filter_true_of_mem (by simp)] at h
  exact h

theorem cap_ports (mask : ℕ → Prop) (X : Finset (Block n)) :
    AtMostTwo Prod.fst (ports mask X) := by
  intro v
  by_cases h : v ∈ X
  · rw [count_ports _ h]
    unfold bit
    split_ifs <;> omega
  rw [tally_zero (p := fun a : Port n => a.1 = v)
    (fun a ha e => h (e ▸ (mem_ports.mp ha).1))]
  exact Nat.zero_le _

theorem mem_ports_block {a : Port n} (ha : a ∈ ports mask X) :
    (⟨a.1,(mem_ports.mp ha).1⟩ : X) ∈ terminals mask X :=
  mem_filter.mpr ⟨mem_univ _,a.2,(mem_ports.mp ha).2⟩

@[simp] theorem mem_terminals {v : X} :
    v ∈ terminals mask X ↔ ∃ b : Bool, gate mask (v.val,b) := by simp [terminals]

theorem slots_fiber (F : Finset (Position n d)) (v : Block n) (f : Position n d → Prop) :
    count (F.filter fun a => a.1 = v) f =
      count (slots F v) (fun i => f (v,i)) := by
  have eq : F.filter (fun a => a.1 = v) = (slots F v).image (fun i => (v,i)) := by
    ext ⟨u,i⟩
    by_cases e : u = v
    · subst u
      simp
    simp [e,Ne.symm e]
  rw [eq,count,sum_image (by intro a ha b hb e; exact (Prod.mk.inj e).2)]
  rfl

theorem card_slots (F : Finset (Position n d)) (v : Block n) :
    (slots F v).card = (F.filter fun a => a.1 = v).card := by
  simpa [count,bit] using
    (slots_fiber F v (fun _ => True)).symm

theorem no_slots (out : ∀ e ∈ F, e.1 ≠ v) : slots F v = ∅ :=
  eq_empty_of_forall_notMem fun i hi => out (v,i) (mem_slots.mp hi) rfl

theorem slots_union {H : Finset (Position n d)} (v : Block n) :
    slots (F ∪ H) v = slots F v ∪ slots H v := by ext; simp

/-- A colouring of the blocks obtained by looking at a used position. -/
def shade (F : Finset (Position n d)) (f : Position n d → Prop) (v : Block n) : Prop :=
  ∃ i ∈ slots F v, f (v,i)

theorem Across.shade_slot (a : Across mask F c f v) (shape : LocalShape mask F v)
    (flat : gate mask (v,false) → gate mask (v,true) → (c (v,false) ↔ c (v,true)))
    {i : Fin d} (hi : (v,i) ∈ F) : shade F f v ↔ f (v,i) := by
  have same := (Pulse.flat a shape flat).1
  constructor
  · rintro ⟨j,hj,h⟩
    exact (same j hj i (mem_slots.mpr hi)).mp h
  exact fun h => ⟨i,mem_slots.mpr hi,h⟩

theorem Across.port_shade (a : Across mask F c f v) (shape : LocalShape mask F v)
    (flat : gate mask (v,false) → gate mask (v,true) → (c (v,false) ↔ c (v,true)))
    (pos : 0 < (slots F v).card) (b : Bool) (h : gate mask (v,b)) :
    c (v,b) ↔ shade F f v := by
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have col := (Pulse.flat a shape flat).2 i hi
  rw [a.shade_slot shape flat (mem_slots.mp hi)]
  cases b
  · exact col.1 h
  exact col.2 h

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Installing the local paths -/

variable {n d : ℕ} {p : Position n d → Position n d} {mask : ℕ → Prop}
    {X W : Finset (Block n)} {I : Type} [Fintype I]
    {C : (Port n → Prop) → Prop}

def Target (mask : ℕ → Prop) (W : Finset (Block n)) (v : Block n) : Prop :=
  v ∈ W ∨ ∃ b : Bool, gate mask (v,b)

abbrev Itinerary (I : Type) [Fintype I] (C : (Port n → Prop) → Prop)
    (mask : ℕ → Prop) (X W : Finset (Block n)) :=
  Plan I C Prod.fst (ports mask X) W

/-- A set of marked matching positions inside the piece. -/
structure Layout (p : Position n d → Position n d) {I : Type} [Fintype I]
    (q : Itinerary I C mask X W) where
  F : Finset (Position n d)
  closed : ∀ e ∈ F, e.1 ∈ X ∧ p e ∈ F
  target : ∀ v ∈ X, Target mask W v → (slots F v).card =
    count q.live (fun a => a.1 = v) + 2 * bit (v ∈ W)
  inner : ∀ v ∈ X, ¬ Target mask W v → (slots F v).card = 0 ∨ (slots F v).card = 2
  reach : ∀ r : Block n → Prop, (∀ e ∈ F, r e.1 ↔ r (p e).1) →
    (∀ i, r (q.start i) ↔ r (q.stop i)) ∧ ∀ e ∈ F, ∃ i, r e.1 ↔ r (q.start i)

theorem off_waypoints {Y : Finset X} (hy : Disjoint Y (terminals mask X)) :
    ∀ a ∈ ports mask X, a.1 ∉ Y.image Subtype.val := by
  intro a ha h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  have : v ∈ terminals mask X := mem_terminals.mpr ⟨a.2,by rw [e];exact (mem_ports.mp ha).2⟩
  exact disjoint_left.mp hy hv this

theorem layout (p : Position n d → Position n d)
    (invol : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    {Y : Finset X} (hy : Disjoint Y (terminals mask X)) [DecidableEq I]
    (q : Itinerary I C mask X (Y.image Subtype.val))
    (paths : LocalLemma.Routable (pieceGraph p X) (terminals mask X ∪ Y) I) :
    Nonempty (Layout p q) := by
  have toX (v : Block n) (hit : v ∈ Y.image Subtype.val ∨ ∃ x ∈ ports mask X, x.1 = v) :
      v ∈ X := by
    rcases hit with h|⟨x,hx,rfl⟩
    · obtain ⟨w,_,rfl⟩ := mem_image.mp h
      exact w.property
    exact (mem_ports.mp hx).1
  have toS (v : X) :
      (v ∈ terminals mask X ∪ Y ↔ Target mask (Y.image Subtype.val) v.val) := by
    simp [Target,or_comm]
  have onS (v : X) (h : v.val ∈ Y.image Subtype.val ∨ ∃ x ∈ ports mask X, x.1 = v.val) :
      v ∈ terminals mask X ∪ Y := by
    apply (toS v).mpr
    rcases h with h|⟨x,hx,h⟩
    · exact Or.inl h
    exact Or.inr ⟨x.2,by rw [← h]; exact (mem_ports.mp hx).2⟩
  let a : I → X := fun i => ⟨q.start i,toX _ (q.hits _ (Or.inl ⟨i,rfl⟩))⟩
  let b : I → X := fun i => ⟨q.stop i,toX _ (q.hits _ (Or.inr ⟨i,rfl⟩))⟩
  have tally (v : X) : (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card =
      count univ (fun i => q.start i = v.val) + count univ (fun i => q.stop i = v.val) := by
    simp only [count_filter,Subtype.ext_iff,a,b]
  have multi (v : X) : (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2 :=
    (tally v).trans_le (q.tally_mono (cap_ports _ _) (off_waypoints hy) _)
  obtain ⟨r⟩ := projection p invol flip X _ paths a b
    (fun i => onS _ (q.hits _ (Or.inl ⟨i,rfl⟩))) (fun i => onS _ (q.hits _ (Or.inr ⟨i,rfl⟩)))
    (fun i h => q.distinct i (congrArg Subtype.val h)) multi
  refine ⟨⟨r.F,r.closed,?_,?_,r.propagation⟩⟩
  · intro v hv ht
    rw [card_slots]
    exact (r.ends ⟨v,hv⟩ ((toS _).mpr ht)).trans ((tally _).trans (q.tally v))
  · intro v hv ht
    rw [card_slots]
    exact r.internal ⟨v,hv⟩ (fun h => ht ((toS _).mp h))

variable {q : Itinerary I C mask X W}

theorem Layout.gain (g : Layout p q) (sub : W ⊆ X) :
    W.card ≤ g.F.card := by
  suffices W ⊆ g.F.image Prod.fst from (card_le_card this).trans card_image_le
  intro v hv
  have pos : 0 < (slots g.F v).card := by
    rw [g.target v (sub hv) (Or.inl hv),bit_pos hv]
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  exact mem_image.mpr ⟨(v,i),mem_slots.mp hi,rfl⟩

theorem Layout.shape (g : Layout p q) (off : ∀ a ∈ ports mask X, a.1 ∉ W)
    (v : Block n) (hv : v ∈ X) : LocalShape mask g.F v := by
  have ct := count_ports mask hv
  by_cases ht : Target mask W v
  · have card := g.target v hv ht
    by_cases hw : v ∈ W
    · have zero : count (ports mask X) (fun a => a.1 = v) = 0 :=
        tally_zero (fun a ha e => off a ha (e.symm ▸ hw))
      have sub := count_mono q.sub (fun a => a.1 = v)
      rw [bit_pos hw] at card
      constructor <;> omega
    rw [bit_neg hw] at card
    rw [mul_zero,add_zero] at card
    constructor
    · exact card.trans_le ((cap_ports mask X).mono q.sub v)
    rw [card,← ct]
    rcases q.profile v with eq|⟨eq,lo⟩
    · rw [eq]
      omega
    rw [eq,lo]
  have zero : count (ports mask X) (fun a => a.1 = v) = 0 := by
    apply tally_zero
    intro a ha e
    exact ht (Or.inr ⟨a.2,by rw [← e]; exact (mem_ports.mp ha).2⟩)
  rcases g.inner v hv ht with eq|eq <;> constructor <;> omega

end LargeTransversals.Upper.Rail

end
