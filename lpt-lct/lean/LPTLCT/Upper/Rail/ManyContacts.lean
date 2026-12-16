module

public import LPTLCT.Upper.Basic
public import LPTLCT.Lower.Crossings
public import LPTLCT.Upper.Rail.Separation

@[expose] public section

section

/-!
# Reading cuts along the original rail

The rail edge entering position k survives exactly when an even number
of contacts precede k. At a contact this state toggles. To prove
connectivity we scan again, counting the contacts of just one colour.
At every inactive cut their parity records the colour of the starting
point. The weaving criterion then forces all detours and each retained
portion of the rail to have that colour.
-/

namespace LargeTransversals.Upper.Rail.Attach

open Finset SimpleGraph
open scoped Classical

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {w : ℕ} (D : Detours P I 2 w)

/-- A contact is a vertex where one of the inserted paths meets the rail. -/
def Contact (v : V) : Prop := ∃ i a, D.contact i a = v

theorem pos_get (a : I × Fin 2) :
    P.getVert (D.pos a) = D.contact a.1 a.2 :=
  P.getVert_support_idxOf (D.onPath a.1 a.2)

theorem pos_inj : Function.Injective D.pos := by
  intro a b eq
  exact D.inj ((pos_get D a).symm.trans ((congrArg P.getVert eq).trans (pos_get D b)))

theorem pos_le (a : I × Fin 2) : D.pos a ≤ P.length := by
  have h := List.idxOf_lt_length_of_mem (D.onPath a.1 a.2)
  rw [Walk.length_support] at h
  exact Nat.le_of_lt_succ h

variable [Fintype I]

/-- The state just before visiting the vertex at position k. -/
def Active (k : ℕ) : Prop := (before univ D.pos k).card % 2 = 0

@[simp] theorem active_zero : Active D 0 := by simp [Active, before]

theorem active_after {k : ℕ} (large : P.length < k) : Active D k := by
  rw [Active, before_all _ _ _ (fun a _ => (pos_le D a).trans_lt large), card_univ,
    Fintype.card_prod, Fintype.card_fin]
  omega

theorem no_step {k : ℕ} (none : ¬∃ a, D.pos a = k) :
    before univ D.pos (k+1) = before univ D.pos k := by
  ext a
  have ne : D.pos a ≠ k := fun h => none ⟨a,h⟩
  simp only [mem_before, mem_univ, true_and]
  omega

variable [DecidableEq I]

theorem one_step {k : ℕ} {a : I × Fin 2} (atK : D.pos a = k) :
    before univ D.pos (k+1) = insert a (before univ D.pos k) ∧
    a ∉ before univ D.pos k := by
  constructor
  · ext b
    simp only [mem_before, mem_univ, true_and, mem_insert]
    have same : b = a ↔ D.pos b = k := ⟨fun h => by rw [h,atK],
      fun e => pos_inj D (e.trans atK.symm)⟩
    rw [same]
    omega
  · simp [atK]

theorem toggle {k : ℕ} {a : I × Fin 2} (atK : D.pos a = k) :
    Active D (k+1) ↔ ¬ Active D k := by
  obtain ⟨step, fresh⟩ := one_step D atK
  unfold Active
  rw [step, card_insert_of_notMem fresh]
  omega

theorem change_on {v : V} (h : Contact D v) :
    Active D (P.support.idxOf v + 1) ↔ ¬Active D (P.support.idxOf v) := by
  obtain ⟨i, a, rfl⟩ := h
  exact toggle D (a := (i,a)) rfl

omit [DecidableEq I] in
theorem same_off {v : V} (hv : v ∈ P.support) (h : ¬ Contact D v) :
    Active D (P.support.idxOf v + 1) ↔ Active D (P.support.idxOf v) := by
  have ne : ¬ ∃ a, D.pos a = P.support.idxOf v := by
    rintro ⟨a,eq⟩
    exact h ⟨a.1,a.2,(pos_get D a).symm.trans
      ((congrArg P.getVert eq).trans (P.getVert_support_idxOf hv))⟩
  unfold Active
  rw [no_step D ne]

/-- A closed colour assignment is constant on every retained rail edge
and on each pair of contact points. -/
def Tracks (C : V → Prop) : Prop :=
  ∀ k, k < P.length → Active D (k+1) → (C (P.getVert k) ↔ C (P.getVert (k+1)))

private theorem scan (C : V → Prop) (c : I → Prop)
    (edge : Tracks D C) (contact : ∀ i a, c i ↔ C (D.contact i a))
    (k : ℕ) (bound : k ≤ P.length) :
    let n := count (before univ D.pos k) (fun a => c a.1)
    (Active D k → (n + bit (C x) + bit (C (P.getVert k))) % 2 = 0) ∧
    (¬Active D k → (n + bit (C x)) % 2 = 0) := by
  induction k with
  | zero =>
    simp [before]
    omega
  | succ k ih =>
    obtain ⟨left, right⟩ := ih (by omega)
    have next := edge k bound
    dsimp only
    by_cases step : ∃ a, D.pos a = k
    · obtain ⟨a, atK⟩ := step
      obtain ⟨advance, fresh⟩ := one_step D atK
      have colour : c a.1 ↔ C (P.getVert k) := by
        rw [← atK, pos_get]
        exact contact _ _
      rw [advance, count_insert fresh, propext colour]
      constructor
      · intro on
        have old := right ((toggle D atK).mp on)
        rw [← propext (next on)]
        omega
      · intro off
        have old := left (of_not_not (mt (toggle D atK).mpr off))
        omega
    · have advance := no_step D step
      have eq : Active D (k+1) ↔ Active D k := by unfold Active; rw [advance]
      rw [advance]
      constructor
      · intro on
        rw [← propext (next on)]
        exact left (eq.mp on)
      · exact fun off => right (mt eq.mpr off)

theorem common_colour (woven : Woven D.pos) (C : V → Prop) (c : I → Prop)
    (edge : Tracks D C) (contact : ∀ i a, c i ↔ C (D.contact i a)) :
    (∀ i, c i ↔ C x) ∧
      ∀ v ∈ P.support, Active D (P.support.idxOf v) → (C v ↔ C x) := by
  have flat : ∀ i, c i ↔ C x := by
    apply woven c (C x)
    intro k odd
    have off : ¬ Active D k := by unfold Active; omega
    have bound : k ≤ P.length := le_of_not_gt (fun no => off (active_after D no))
    have eq := (scan D C c edge contact k bound).2 off
    have := bit_mod (C x)
    omega
  refine ⟨flat, ?_⟩
  intro v hv on
  have bound := List.idxOf_lt_length_of_mem hv
  rw [Walk.length_support] at bound
  have eq := (scan D C c edge contact _ (Nat.le_of_lt_succ bound)).1 on
  rw [P.getVert_support_idxOf hv, count_congr
    (d := fun _ => C x) (fun a _ => flat a.1), count, sum_const, smul_eq_mul] at eq
  apply bit_equal.mp
  unfold Active at on
  by_cases hx : C x
  · rw [bit_pos hx, mul_one] at eq
    rw [bit_pos hx]
    have := bit_mod (C v)
    omega
  · rw [bit_neg hx, mul_zero] at eq
    rw [bit_neg hx]
    have := bit_mod (C v)
    omega

end LargeTransversals.Upper.Rail.Attach

end

section

noncomputable section

/-!
# Incidences of the retained rail edges

At a vertex in position k the degree, with the two path tips counted,
is the sum of the two adjacent cut indicators. Writing this as two sums
over vertices also covers a single-vertex path without an exception.
-/

namespace LargeTransversals.Upper.Rail.Attach

open Finset SimpleGraph Wire
open scoped Classical

variable {V I : Type} [DecidableEq V] [Fintype I] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {w : ℕ} (D : Detours P I 2 w)

def segment (k : ℕ) : Flux V :=
  if Active D (k+1) then bar (P.getVert k) (P.getVert (k+1)) else 0

def strip : Flux V := ∑ j : Fin P.length, segment D j.val

theorem strip_legal : Legal G (strip D) := by
  apply many_legal
  intro j
  unfold segment
  split
  · exact bar_legal (P.adj_getVert_succ j.isLt)
  · exact ⟨fun _ _ => rfl, fun _ _ h => False.elim ((Nat.lt_irrefl _) h)⟩

theorem strip_tracks {C : V → Prop} (closed : ClosedBy (strip D) C) :
    Tracks D C := by
  intro k hk on
  refine across (strip_legal D) closed ?_
  apply lt_of_lt_of_le _ (among (fun j : Fin P.length => segment D j.val) ⟨k,hk⟩ _ _)
  change 0 < segment D k _ _
  rw [segment, ite_eq_left on]
  exact bar_pos _ _

variable [Fintype V]

private theorem row_segment (v : V) (k : ℕ) :
    row (segment D k) v =
      bit (Active D (k+1)) * atom (P.getVert k) v +
      bit (Active D (k+1)) * atom (P.getVert (k+1)) v := by
  by_cases h : Active D (k+1)
  · simp [segment,h,row_bar]
  · simp [segment,h,row]

private theorem strip_sum (v : V) :
    row (strip D) v + tip (some (x,y)) v =
      ∑ k ∈ range (P.length+1),
        (bit (Active D k) + bit (Active D (k+1))) * atom (P.getVert k) v := by
  let enter (k : ℕ) := bit (Active D k) * atom (P.getVert k) v
  let leave (k : ℕ) := bit (Active D (k+1)) * atom (P.getVert k) v
  have start : enter 0 = atom x v := by simp [enter]
  have finish : leave P.length = atom y v := by
    simp [leave, active_after D (Nat.lt_succ_self _)]
  have step : row (strip D) v = ∑ k ∈ range P.length, (leave k + enter (k+1)) := by
    rw [strip, row_many, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => row_segment D v i.val
  have rhs (k : ℕ) :
      (bit (Active D k) + bit (Active D (k+1))) * atom (P.getVert k) v =
      enter k + leave k := by rw [add_mul]
  simp only [rhs, step, sum_add_distrib]
  rw [sum_range_succ' enter, sum_range_succ leave, start, finish]
  change _ + (atom x v + atom y v) = _
  omega

theorem strip_on (hp : P.IsPath) {v : V} (hv : v ∈ P.support) :
    row (strip D) v + tip (some (x,y)) v =
      bit (Active D (P.support.idxOf v)) + bit (Active D (P.support.idxOf v + 1)) := by
  rw [strip_sum]
  have bound := List.idxOf_lt_length_of_mem hv
  rw [Walk.length_support] at bound
  rw [sum_eq_single_of_mem _ (mem_range.mpr bound)]
  · rw [P.getVert_support_idxOf hv, atom_same, mul_one]
  · intro k hk ne
    have diff : P.getVert k ≠ v := fun e =>
      ne (hp.getVert_injOn (Nat.le_of_lt_succ (mem_range.mp hk))
        (Nat.le_of_lt_succ bound) (e.trans (P.getVert_support_idxOf hv).symm))
    simp [atom, diff]

theorem strip_off {v : V} (hv : v ∉ P.support) :
    row (strip D) v + tip (some (x,y)) v = 0 := by
  rw [strip_sum]
  apply sum_eq_zero
  intro k _
  have ne : P.getVert k ≠ v := fun e => hv (e ▸ P.getVert_mem_support k)
  simp [atom, ne]

end LargeTransversals.Upper.Rail.Attach

end

end

section

noncomputable section

/-!
# Inserting all the disjoint two-contact paths

Each inserted path is counted once, even if the corresponding original
vertices are consecutive. Its only contacts on the old path are its two
ends. The paths have pairwise disjoint vertex sets including their ends.
-/

namespace LargeTransversals.Upper.Rail.Attach

open Finset SimpleGraph Wire
open scoped Classical

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y v : V} {P : G.Walk x y} {w : ℕ} (D : Detours P I 2 w)

def jump (i : I) : G.Walk (D.contact i 0) (D.contact i 1) :=
  Classical.choose (D.route i 0 1 (by decide))

def occupied (i : I) : Finset V := (jump D i).support.toFinset

theorem jump_spec (i : I) :
    (jump D i).IsPath ∧ w ≤ (jump D i).length ∧
      occupied D i ⊆ insert (D.contact i 0) (insert (D.contact i 1) (D.outer i)) :=
  Classical.choose_spec (D.route i 0 1 (by decide))

theorem distinct (i : I) : D.contact i 0 ≠ D.contact i 1 := by
  intro eq
  have h : (i, (0 : Fin 2)) = (i,1) := D.inj eq
  exact (by decide : (0 : Fin 2) ≠ 1) (Prod.mk.inj h).2

theorem endpoints (i : I) (a : Fin 2) : D.contact i a ∈ occupied D i := by
  fin_cases a
  · exact List.mem_toFinset.mpr (jump D i).start_mem_support
  · exact List.mem_toFinset.mpr (jump D i).end_mem_support

theorem jump_contact (hv : v ∈ P.support) {i : I} (h : v ∈ occupied D i) :
    ∃ a, D.contact i a = v := by
  have off : v ∉ D.outer i :=
    fun m => Finset.disjoint_left.mp (D.off i) m (List.mem_toFinset.mpr hv)
  rcases mem_insert.mp ((jump_spec D i).2.2 h) with eq | h'
  · exact ⟨0, eq.symm⟩
  · exact ⟨1, ((mem_insert.mp h').resolve_right off).symm⟩

theorem jump_outer (hv : v ∉ P.support) {i : I} (h : v ∈ occupied D i) :
    v ∈ D.outer i := by
  have ne (a : Fin 2) : v ≠ D.contact i a :=
    fun eq => hv (eq.symm ▸ D.onPath i a)
  exact (mem_insert.mp ((mem_insert.mp ((jump_spec D i).2.2 h)).resolve_left
    (ne 0))).resolve_left (ne 1)

theorem occupied_disjoint {i j : I} (ne : i ≠ j) :
    Disjoint (occupied D i) (occupied D j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  by_cases hv : v ∈ P.support
  · obtain ⟨a, ha⟩ := jump_contact D hv hi
    obtain ⟨b, hb⟩ := jump_contact D hv hj
    have e : (i,a) = (j,b) := D.inj (ha.trans hb.symm)
    exact ne (Prod.mk.inj e).1
  · exact Finset.disjoint_left.mp (D.apart i j ne) (jump_outer D hv hi) (jump_outer D hv hj)

variable [Fintype I]

def installed : Finset V := univ.biUnion (occupied D)

theorem installed_on (hv : v ∈ P.support) : v ∈ installed D ↔ Contact D v := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact ⟨i, jump_contact D hv hi⟩
  · rintro ⟨i,a,rfl⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, endpoints D i a⟩

theorem installed_size :
    w * Fintype.card I + Fintype.card I ≤ (installed D).card := by
  rw [installed, card_biUnion (fun _ _ _ _ ne => occupied_disjoint D ne)]
  calc
    _ = ∑ _i : I, (w+1) := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [occupied, path_card (jump_spec D i).1]
      exact Nat.add_le_add_right (jump_spec D i).2.1 _

def inserted : Flux V := ∑ i, (Route.read (jump D i)).wt

theorem inserted_legal : Legal G (inserted D) :=
  many_legal fun _ => Route.read_legal _

theorem jump_colour {C : V → Prop} (closed : ClosedBy (inserted D) C)
    {i : I} (hv : v ∈ occupied D i) : C (D.contact i 0) ↔ C v := by
  have flat := Route.read_united (jump D i) C
    (mono_closed closed (among (fun j => (Route.read (jump D j)).wt) i))
  have start : D.contact i 0 ∈ occupied D i := endpoints D i 0
  exact ⟨flat _ start _ hv, flat _ hv _ start⟩

variable [Fintype V]

omit [Fintype I] in
private theorem row_away (i : I) (hv : v ∉ occupied D i) :
    row (Route.read (jump D i)).wt v = 0 := by
  have h := Route.read_path _ (jump_spec D i).1 v
  rw [ite_eq_right (show v ∉ (Route.read (jump D i)).verts from hv)] at h
  omega

omit [Fintype I] in
private theorem row_here (i : I) (hv : v ∈ occupied D i) :
    row (Route.read (jump D i)).wt v = if v ∈ P.support then 1 else 2 := by
  have h := Route.read_path _ (jump_spec D i).1 v
  rw [ite_eq_left (show v ∈ (Route.read (jump D i)).verts from hv), tip] at h
  by_cases on : v ∈ P.support
  · rw [ite_eq_left on]
    obtain ⟨a, ha⟩ := jump_contact D on hv
    have ne := distinct D i
    fin_cases a
    · change D.contact i 0 = v at ha
      rw [ite_eq_left ha, ite_eq_right (show D.contact i 1 ≠ v from
        fun e => ne (ha.trans e.symm))] at h
      omega
    · change D.contact i 1 = v at ha
      rw [ite_eq_left ha, ite_eq_right (show D.contact i 0 ≠ v from
        fun e => ne (e.trans ha.symm))] at h
      omega
  · rw [ite_eq_right on]
    have diff (a : Fin 2) : D.contact i a ≠ v := fun e => on (e ▸ D.onPath i a)
    rw [ite_eq_right (diff 0), ite_eq_right (diff 1)] at h
    omega

theorem row_inserted (v : V) :
    row (inserted D) v =
      if v ∈ installed D then if v ∈ P.support then 1 else 2 else 0 := by
  rw [inserted, row_many]
  by_cases h : v ∈ installed D
  · rw [ite_eq_left h]
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp h
    rw [sum_eq_single_of_mem i hi]
    · exact row_here D i hv
    · exact fun j _ ne => row_away D j
        (fun m => Finset.disjoint_left.mp (occupied_disjoint D ne) m hv)
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => row_away D i (fun m => h (mem_biUnion.mpr ⟨i,hi,m⟩))

end LargeTransversals.Upper.Rail.Attach

end

end

section

/-!
# Realising a woven pattern by a simple path

Use the sum of the rail and detour incidence matrices. The cut indicators
give the exact degrees. Any predicate constant along all positive edges
induces a compatible colouring, hence is constant on the whole support.
The resulting collection is traversed by an actual path with the two
prescribed endpoints.
-/

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph Wire
open scoped Classical

namespace Attach

variable {V I : Type} [DecidableEq V] [Fintype I] {G : SimpleGraph V}
    {x y v : V} {P : G.Walk x y} {w : ℕ} (D : Detours P I 2 w)

noncomputable def kept : Finset V :=
  (P.support.toFinset.filter fun v => Active D (P.support.idxOf v)) ∪ installed D

theorem kept_on (hv : v ∈ P.support) :
    v ∈ kept D ↔ Active D (P.support.idxOf v) ∨ Contact D v := by
  simp only [kept, mem_union, mem_filter, List.mem_toFinset, hv, true_and, installed_on D hv]

theorem subset_allowed : kept D ⊆ D.allowed := by
  intro v h
  by_cases hv : v ∈ P.support
  · exact mem_union_left _ (List.mem_toFinset.mpr hv)
  have hi := (mem_union.mp h).resolve_left fun m => hv (List.mem_toFinset.mp (mem_filter.mp m).1)
  obtain ⟨i, hI, m⟩ := mem_biUnion.mp hi
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hI,jump_outer D hv m⟩)

theorem size : w * Fintype.card I + Fintype.card I ≤ (kept D).card :=
  (installed_size D).trans (card_le_card subset_union_right)

variable [DecidableEq I]

theorem united (woven : Woven D.pos) : United (strip D + inserted D) (kept D) := by
  intro C closed
  obtain ⟨left, right⟩ := take_closed closed
  have path := strip_tracks D left
  have flat := common_colour D woven C (fun i => C (D.contact i 0)) path
    (fun i a => jump_colour D right (endpoints D i a))
  have constant (v : V) (hv : v ∈ kept D) : C v ↔ C x := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨mem, active⟩ := mem_filter.mp h
      exact flat.2 v (List.mem_toFinset.mp mem) active
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact (jump_colour D right hi).symm.trans (flat.1 i)
  exact fun u hu v hv => (constant v hv).mpr ∘ (constant u hu).mp

variable [Fintype V]

theorem balanced (hp : P.IsPath) :
    Balanced (strip D + inserted D) (kept D) (some (x,y)) := by
  intro v
  rw [row_add, row_inserted]
  by_cases hv : v ∈ P.support
  · rw [ite_eq_left hv]
    have h := strip_on D hp hv
    by_cases contact : Contact D v
    · rw [ite_eq_left ((installed_on D hv).mpr contact),
        ite_eq_left ((kept_on D hv).mpr (Or.inr contact))]
      rw [propext (change_on D contact)] at h
      by_cases on : Active D (P.support.idxOf v)
      · simp [on] at h
        omega
      · simp [on] at h
        omega
    · rw [ite_eq_right (mt (installed_on D hv).mp contact)]
      rw [propext (same_off D hv contact)] at h
      by_cases on : Active D (P.support.idxOf v)
      · rw [ite_eq_left ((kept_on D hv).mpr (Or.inl on))]
        rw [bit_pos on] at h
        omega
      · rw [ite_eq_right (mt (kept_on D hv).mp (not_or.mpr ⟨on,contact⟩))]
        rw [bit_neg on] at h
        omega
  · have e : v ∈ kept D ↔ v ∈ installed D := by simp [kept,hv]
    have h := strip_off D hv
    simp only [hv, ↓reduceIte, e]
    omega

/-- The incidence argument can keep prescribed endpoints, including
the case where both coincide and the answer is the trivial path. -/
theorem path_from_flux {a : Flux V} {U : Finset V} (leg : Legal G a)
    (conn : United a U) (bal : Balanced a U (some (x,y))) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = U := by
  have hx : x ∈ U := bal.tip_mem (by simp [tip])
  have hy : y ∈ U := bal.tip_mem (by simp [tip])
  obtain ⟨p,hp⟩ := (conn.reach leg hx hy).exists_isPath
  have less (u v : V) : (Route.read p).wt u v ≤ a u v := by
    rcases Nat.eq_zero_or_pos ((Route.read p).wt u v) with zero | pos
    · rw [zero]
      exact Nat.zero_le _
    have edge : leg.graph.Adj u v :=
      p.adj_of_mem_edges (List.mem_toFinset.mp (Route.wt_pos.mp pos))
    exact ((Route.read p).wt_le u v).trans edge
  have same := (conn.exhaust bal _ (Route.read_legal p) (Route.read_path p hp)
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩ less).1
  exact ⟨p.mapLe leg.sub, hp.mapLe leg.sub, by simpa [Route.read] using same⟩

end Attach

/-- Every woven two-contact pattern can be inserted without repeating a
vertex. This gives both the length gain and the exact remaining contacts. -/
theorem overlay : Overlay := by
  intro V I _ _ _ _ G x y w P hp D woven
  obtain ⟨q, hq, eq⟩ := Attach.path_from_flux
    (add_legal (Attach.strip_legal D) (Attach.inserted_legal D))
    (Attach.united D woven) (Attach.balanced D hp)
  refine ⟨q,hq,eq.le.trans (Attach.subset_allowed D),?_,?_⟩
  · have large := Attach.size D
    rw [← eq, path_card hq] at large
    by_cases zero : Fintype.card I = 0
    · simp [zero]
    · omega
  · intro v hv
    rw [← List.mem_toFinset, eq]
    exact Attach.kept_on D hv

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-!
## Restricting and combining switching patterns

The tests are stated for arbitrary initial subsets. This lets us
extend an initial subset across all the earlier groups at once.
A whole group contributes two copies of each of its labels.
-/

variable {A B I : Type}

/-- A down-set for a numerical ordering. -/
structure First (s : Finset A) (z : A → ℕ) (t : Finset A) : Prop where
  sub : t ⊆ s
  lt : ∀ x ∈ t, ∀ y ∈ s, y ∉ t → z x < z y

theorem First.realize {s t : Finset A} {z : A → ℕ} (h : First s z t) :
    ∃ k, before s z k = t := by
  rcases t.eq_empty_or_nonempty with empty|ne
  · exact ⟨0,by simp [empty,before]⟩
  obtain ⟨x,hx,top⟩ := exists_max_image t z ne
  refine ⟨z x+1,?_⟩
  ext y
  rw [mem_before]
  constructor
  · intro hy
    by_contra bad
    exact (h.lt _ hx y hy.1 bad).not_ge (Nat.le_of_lt_succ hy.2)
  exact fun hy => ⟨h.sub hy,Nat.lt_succ_of_le (top y hy)⟩

abbrev tokens (S : Finset I) := S ×ˢ (univ : Finset (Fin 2))

@[simp] theorem mem_tokens {S : Finset I} {a : I × Fin 2} :
    a ∈ tokens S ↔ a.1 ∈ S := by simp [tokens]

@[simp] theorem card_tokens (S : Finset I) : (tokens S).card = S.card * 2 := by
  simp [tokens]

theorem count_tokens (S : Finset I) (c : I → Prop) :
    count (tokens S) (fun x => c x.1) = count S c * 2 := by
  unfold count tokens
  rw [sum_product,Finset.sum_mul]
  exact sum_congr rfl fun i _ => by simp [Nat.mul_comm]

/-- Test a given colouring on each odd initial set. -/
def Tester (S : Finset I) (z : I × Fin 2 → ℕ) (c : I → Prop) (b : Prop) : Prop :=
  ∀ T, First (tokens S) z T → T.card % 2 = 1 →
    count T (fun x => c x.1) % 2 = bit b

/-- A connected switching pattern on a subset of the labels. -/
def Weave (S : Finset I) (z : I × Fin 2 → ℕ) : Prop :=
  ∀ c b, Tester S z c b → ∀ i ∈ S, c i ↔ b

variable {S T : Finset I} {z : I × Fin 2 → ℕ} {c : I → Prop} {b : Prop}

theorem Tester.congr {z' : I × Fin 2 → ℕ}
    (eq : ∀ i ∈ S, ∀ j, z (i,j) = z' (i,j)) (h : Tester S z c b) :
    Tester S z' c b := by
  intro A hA
  apply h A
  refine ⟨hA.sub,?_⟩
  rintro ⟨i,r⟩ hi ⟨j,s⟩ hj h
  rw [eq _ (mem_tokens.mp (hA.sub hi)) _,eq _ (mem_tokens.mp hj) _]
  exact hA.lt _ hi _ hj h

variable [DecidableEq I]

/-- A group separated from every other pair inherits all tests. -/
theorem Tester.restrict (h : Tester S z c b) (sub : T ⊆ S)
    (sep : ∀ i ∈ S, i ∉ T →
      (∀ j ∈ T, ∀ a d, z (i,a) < z (j,d)) ∨ (∀ j ∈ T, ∀ a d, z (j,a) < z (i,d))) :
    Tester T z c b := by
  intro A hA odd
  let L := S.filter fun i => i ∉ T ∧ ∀ j ∈ T, ∀ a d, z (i,a) < z (j,d)
  have into : tokens L ∪ A ⊆ tokens S := by
    apply union_subset
    · exact fun _ hx => mem_tokens.mpr (mem_filter.mp (mem_tokens.mp hx)).1
    exact fun _ hx => mem_tokens.mpr (sub (mem_tokens.mp (hA.sub hx)))
  have dis : Disjoint (tokens L) A :=
    Finset.disjoint_left.mpr (fun _ hl ha =>
      (mem_filter.mp (mem_tokens.mp hl)).2.1 (mem_tokens.mp (hA.sub ha)))
  have ord : First (tokens S) z (tokens L ∪ A) := by
    refine ⟨into,?_⟩
    rintro ⟨x,k⟩ hx ⟨y,m⟩ hy hy'
    have cond : y ∉ L := fun h => hy' (mem_union_left _ (mem_tokens.mpr h))
    by_cases ty : y ∈ T
    · rcases mem_union.mp hx with hl|ha
      · exact (mem_filter.mp (mem_tokens.mp hl)).2.2 y ty k m
      exact hA.lt _ ha (y,m) (mem_tokens.mpr ty) (fun h => hy' (mem_union_right _ h))
    have back := (sep y (mem_tokens.mp hy) ty).resolve_left fun low =>
      cond (mem_filter.mpr ⟨mem_tokens.mp hy,ty,low⟩)
    rcases mem_union.mp hx with hl|ha
    · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < A.card by omega)
      have tw := mem_tokens.mp (hA.sub hw)
      exact ((mem_filter.mp (mem_tokens.mp hl)).2.2 w.1 tw k w.2).trans
        (back w.1 tw w.2 m)
    exact back _ (mem_tokens.mp (hA.sub ha)) k m
  have hh := h _ ord (by rw [card_union_of_disjoint dis,card_tokens];omega)
  have add : count (tokens L ∪ A) (fun x => c x.1) = count (tokens L) (fun x => c x.1) +
      count A (fun x => c x.1) := sum_union dis
  rw [add,count_tokens] at hh
  omega

omit [DecidableEq I] in
theorem Tester.first (h : Tester S z c b) {i : I} (hi : i ∈ S) (a : Fin 2)
    (early : ∀ j ∈ S, ∀ k, (j,k) ≠ (i,a) → z (i,a) < z (j,k)) : c i ↔ b := by
  have init : First (tokens S) z {(i,a)} := by
    refine ⟨singleton_subset_iff.mpr (mem_tokens.mpr hi),?_⟩
    intro x hx y hy other
    rw [mem_singleton.mp hx]
    exact early _ (mem_tokens.mp hy) _ (fun eq => other (mem_singleton.mpr eq))
  have t := h _ init (by simp)
  rw [count,sum_singleton,bit_mod] at t
  exact bit_equal.mp t

theorem count_image [DecidableEq B] (s : Finset A) (f : A → B)
    (inj : Function.Injective f) (c : B → Prop) :
    count (s.image f) c = count s (fun x => c (f x)) := by
  rw [count,sum_image inj.injOn]
  rfl

def embed (S : Finset I) (i : S × Fin 2) : I × Fin 2 := (i.1.val,i.2)

omit [DecidableEq I] in
theorem embed_inj (S : Finset I) : Function.Injective (embed S) :=
  fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd I (Fin 2)) e)

theorem embed_before (S : Finset I) (z : I × Fin 2 → ℕ) (k : ℕ) :
    (before univ (fun a => z (embed S a)) k).image (embed S) = before (tokens S) z k := by
  ext ⟨i,j⟩
  rw [mem_before,mem_tokens]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    change (u.val,v) = (i,j) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨u.property,(mem_before.mp hu).2⟩
  exact fun h => mem_image.mpr ⟨(⟨i,h.1⟩,j),mem_before.mpr ⟨mem_univ _,h.2⟩,rfl⟩

theorem Weave.woven (w : Weave S z) : Woven (fun a => z (embed S a)) := by
  intro c b h
  let f := fun i => if hi : i ∈ S then c ⟨i,hi⟩ else False
  have eq (i : S) : f i.val ↔ c i := by simp [f]
  have t : Tester S z f b := by
    intro A ha ho
    obtain ⟨k,rfl⟩ := ha.realize
    rw [← embed_before,card_image_of_injective _ (embed_inj S)] at ho
    rw [← embed_before,count_image _ _ (embed_inj S),
      count_congr (c := fun a : S × Fin 2 => f (embed S a).1) (d := fun a : S × Fin 2 => c a.1) (fun a _ => eq a.1)]
    exact h k ho
  exact fun i => (eq i).symm.trans (w _ _ t _ i.property)

end LargeTransversals.Upper.Rail

end

section

/-!
# Selecting two contacts on each chosen detour

Unused detours do not enter the support of the construction. We retain
the exact prefix test on the selected token set, so that subsequent
steps may also use the vacated portions of the original rail.
-/

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {r w : ℕ}

namespace Attach

def selected (D : Detours P I r w) (S : Finset I)
    (choice : I → Fin 2 → Fin r) (inj : ∀ i ∈ S, Function.Injective (choice i)) :
    Detours P S 2 w where
  contact i a := D.contact i.val (choice i.val a)
  inj := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have e : (i.val,choice i.val a) = (j.val,choice j.val b) := D.inj eq
    have same : i = j := Subtype.ext (Prod.mk.inj e).1
    subst j
    exact Prod.ext rfl (inj i.val i.property (Prod.mk.inj e).2)
  onPath i a := D.onPath _ _
  outer i := D.outer i.val
  off i := D.off i.val
  apart i j ne := D.apart i.val j.val (fun e => ne (Subtype.ext e))
  route i a b ne := D.route _ _ _ ((inj i.val i.property).ne ne)

theorem selected_allowed (D : Detours P I r w) (S : Finset I)
    (choice : I → Fin 2 → Fin r) (inj : ∀ i ∈ S, Function.Injective (choice i)) :
    (selected D S choice inj).allowed = P.support.toFinset ∪ S.biUnion D.outer := by
  unfold Detours.allowed
  apply congrArg (P.support.toFinset ∪ ·)
  ext v
  simp [selected]

end Attach

variable [Fintype V] [DecidableEq I]

theorem choose_positions (hp : P.IsPath) (D : Detours P I r w)
    (S : Finset I) (choice : I → Fin 2 → Fin r)
    (inj : ∀ i ∈ S, Function.Injective (choice i))
    (ok : Weave S (fun x => D.pos (x.1, choice x.1 x.2))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ P.support.toFinset ∪ S.biUnion D.outer ∧
      w * S.card ≤ Q.length ∧
      ∀ v ∈ P.support, (v ∈ Q.support ↔
        (before (tokens S) (fun a => D.pos (a.1,choice a.1 a.2))
          (P.support.idxOf v)).card % 2 = 0 ∨
        ∃ i ∈ S, ∃ a, D.contact i (choice i a) = v) := by
  obtain ⟨q, simple, inside, long, kept⟩ :=
    overlay hp (Attach.selected D S choice inj) ok.woven
  rw [Attach.selected_allowed] at inside
  rw [Fintype.card_coe] at long
  refine ⟨q, simple, inside, long, ?_⟩
  intro v hv
  rw [kept v hv, ← embed_before, card_image_of_injective _ (embed_inj S)]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,a,h⟩
    exact ⟨i.val, i.property, a, h⟩
  · rintro ⟨i,hi,a,h⟩
    exact ⟨⟨i,hi⟩,a,h⟩

theorem choose_detours [Fintype I] (hp : P.IsPath) (D : Detours P I r w)
    (S : Finset I) (choice : I → Fin 2 → Fin r)
    (inj : ∀ i ∈ S, Function.Injective (choice i))
    (ok : Weave S (fun x => D.pos (x.1,choice x.1 x.2))) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w*S.card ≤ Q.length := by
  obtain ⟨q, simple, inside, long, _⟩ := choose_positions hp D S choice inj ok
  refine ⟨q, simple, inside.trans (union_subset_union Subset.rfl ?_), long⟩
  intro v hv
  obtain ⟨i, _, h⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨i, mem_univ _, h⟩

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Choosing chains on a prescribed subset -/

variable {I J : Type} [DecidableEq J] {S : Finset I}
    {l r : J → ℕ} {c : J → Prop} {e : I → J}

theorem Paired.reindex (inj : Function.Injective e) (h : Paired (S.image e) l c) :
    Paired S (fun i => l (e i)) (fun i => c (e i)) := by
  intro k even
  have eq : before (S.image e) l k = (before S (fun i => l (e i)) k).image e := by
    ext j
    simp only [mem_before,mem_image]
    aesop
  have col := h k
  rw [eq,card_image_of_injective _ inj,count_image _ e inj] at col
  exact col even

variable [DecidableEq I]

theorem Chain.reindex (inj : Function.Injective e)
    (h : Chain (fun i => l (e i)) (fun i => r (e i)) S) : Chain l r (S.image e) := by
  unfold Chain
  rw [card_image_of_injective _ inj]
  rcases h with small|⟨even,u,hu,v,hv,d,conn⟩
  · exact Or.inl small
  refine Or.inr ⟨even,e u,mem_image_of_mem _ hu,e v,mem_image_of_mem _ hv,
    fun eq => d (inj eq),?_⟩
  intro c hl hr i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [← image_erase inj,← image_erase inj] at hl
  exact conn _ (hl.reindex inj) (hr.reindex inj) a ha b hb

theorem Chains.onSubset {δ a : ℝ} (power : Chains δ a) (S : Finset I)
    (l r : I → ℕ) (hl : Set.InjOn l (S : Set I)) (hr : Set.InjOn r (S : Set I))
    {N : ℕ} (hn : S.card ≤ N) :
    ∃ T ⊆ S, Chain l r T ∧ a * S.card ≤ (N : ℝ)^δ * T.card := by
  obtain ⟨Y,Q,K⟩ := power (I := S) (fun i => l i.val) (fun i => r i.val)
    (fun _ _ e => Subtype.ext (hl (Subtype.property _) (Subtype.property _) e))
    (fun _ _ e => Subtype.ext (hr (Subtype.property _) (Subtype.property _) e))
    (N := N) (by simpa using hn)
  refine ⟨Y.image Subtype.val,?_,Chain.reindex Subtype.val_injective Q,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact x.property
  rw [card_image_of_injective _ Subtype.val_injective]
  simpa only [Fintype.card_coe] using K

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Reading an internal column after an odd number of contacts -/

variable {I : Type} [DecidableEq I] {S T : Finset I}
    {z : I × Fin 2 → ℕ} {c : I → Prop} {b : Prop}

theorem Tester.column (h : Tester S z c b) (layer : I × Fin 2 → Fin 4)
    (ord : ∀ x ∈ tokens S, ∀ y ∈ tokens S, layer x < layer y → z x < z y)
    (k : Fin 4) (j : Fin 2) (base : Finset (I × Fin 2))
    (pre : ∀ x, x ∈ base ↔ x ∈ tokens S ∧ layer x < k) (odd : base.card % 2 = 1)
    (entries : ∀ x, x ∈ tokens S ∧ layer x = k ↔ x.1 ∈ T ∧ x.2 = j)
    (key : I → ℕ) (val : ∀ i ∈ T, z (i,j) = key i) :
    Paired T key c := by
  have first : First (tokens S) z base := by
    refine ⟨fun x hx => ((pre x).mp hx).1,?_⟩
    intro x hx y hy no
    exact ord x ((pre x).mp hx).1 y hy (((pre x).mp hx).2.trans_le
      (le_of_not_gt fun e => no ((pre y).mpr ⟨hy,e⟩)))
  have col := h base first odd
  intro r even
  let f := fun i : I => (i,j)
  let H := (before T key r).image f
  have inj : Function.Injective f := fun _ _ e => (Prod.mk.inj e).1
  have inside (x) : x ∈ H ↔ x ∈ tokens S ∧ layer x = k ∧ z x < r := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨ht,lt⟩ := mem_before.mp hi
      obtain ⟨hs,e⟩ := (entries (i,j)).mpr ⟨ht,rfl⟩
      exact ⟨hs,e,(val i ht).trans_lt lt⟩
    rintro ⟨hx,e,lt⟩
    obtain ⟨ht,same⟩ := (entries _).mp ⟨hx,e⟩
    have eq : f x.1 = x := Prod.ext rfl same.symm
    exact mem_image.mpr ⟨x.1,mem_before.mpr ⟨ht,(val x.1 ht).symm.trans_lt
      (show z (f x.1) < r by rw [eq];exact lt)⟩,eq⟩
  have dis : Disjoint base H := Finset.disjoint_left.mpr fun x hb hh =>
    ((pre x).mp hb).2.ne ((inside x).mp hh).2.1
  have init : First (tokens S) z (base ∪ H) := by
    refine ⟨union_subset first.sub (fun x hx => ((inside x).mp hx).1),?_⟩
    intro x hx y hy no
    have yb : y ∉ base := fun h => no (mem_union_left _ h)
    rcases mem_union.mp hx with h|h
    · exact first.lt x h y hy yb
    obtain ⟨hs,eq,lt⟩ := (inside _).mp h
    rcases (le_of_not_gt (fun e => yb ((pre y).mpr ⟨hy,e⟩))).eq_or_lt with he|he
    · exact lt.trans_le (le_of_not_gt (fun e => no (mem_union_right _
        ((inside y).mpr ⟨hy,he.symm,e⟩))))
    exact ord x hs y hy (eq.trans_lt he)
  have w := h _ init (by rw [card_union_of_disjoint dis,card_image_of_injective _ inj];omega)
  have tot : count (base ∪ H) (fun x => c x.1) = count base (fun x => c x.1) +
      count (before T key r) c := by
    rw [count,sum_union dis]
    exact congrArg (fun x => count base (fun y => c y.1) + x)
      (count_image _ f inj (fun y => c y.1))
  rw [tot] at w
  omega

/-- Restore the first and last free ends on the two outer intervals. -/
def column (u v : I) (x : I × Fin 2) : Fin 4 :=
  if x.2 = 1 then 2 else if x.1 = u then 0 else if x.1 = v then 3 else 1

theorem column_zero {u v : I} (x : I × Fin 2) :
    column u v x = 0 ↔ x = (u,0) := by
  rcases x with ⟨x,j⟩
  fin_cases j <;> simp [column]
  split_ifs <;> simp_all

theorem column_one {u v : I} (x : I × Fin 2) :
    column u v x = 1 ↔ x.1 ≠ v ∧ x.1 ≠ u ∧ x.2 = 0 := by
  rcases x with ⟨x,j⟩
  fin_cases j <;> simp [column]
  split_ifs <;> simp_all

theorem column_two {u v : I} (x : I × Fin 2) :
    column u v x = 2 ↔ x.2 = 1 := by
  unfold column
  split_ifs <;> simp_all

theorem column_tail {u v : I} (d : u ≠ v) (x : I × Fin 2) :
    column u v x < 2 ↔ x.1 ≠ v ∧ x.2 = 0 := by
  rcases x with ⟨x,j⟩
  fin_cases j <;> simp [column]
  split_ifs <;> simp_all

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Extending a chain to the ends of its parent interval -/

variable {I : Type} [DecidableEq I] {S : Finset I}
    {z : I → Fin 4 → ℕ}

theorem column_inj (u v i : I) : Function.Injective (fun a => column u v (i,a)) := by
  intro x y eq
  change column u v (i,x) = column u v (i,y) at eq
  have e : x = 1 ↔ y = 1 := by
    change (i,x).2 = 1 ↔ (i,y).2 = 1
    rw [← column_two (u := u) (v := v),← column_two (u := u) (v := v),eq]
  omega

/-- Select a pair of contacts for each chosen detour. The chain arrives
from the first interval, runs on the two middle ones and leaves via the
last interval. -/
theorem Chain.restore
    (ord : ∀ i ∈ S, ∀ j ∈ S, ∀ a b : Fin 4, a < b → z i a < z j b)
    (ch : Chain (fun i => z i 1) (fun i => z i 2) S) :
    ∃ pick : I → Fin 2 → Fin 4, (∀ i, Function.Injective (pick i)) ∧
      Weave S (fun x => z x.1 (pick x.1 x.2)) := by
  rcases ch with small|⟨even,u,hu,v,hv,d,connected⟩
  · let p := fun _ : I => fun j : Fin 2 => if j = 0 then (0 : Fin 4) else 3
    refine ⟨p,?_,?_⟩
    · intro i a b eq
      dsimp only [p] at eq
      split_ifs at eq <;> omega
    intro c b hc i hi
    apply hc.first hi 0
    intro j hj k e
    have eq := card_le_one.mp small i hi j hj
    have ne : k ≠ 0 := fun h => e (Prod.ext eq.symm h)
    exact ord _ hi _ hj _ _ (by simp [p,ne])
  let key := column u v
  let atP := fun x : I × Fin 2 => z x.1 (key x)
  have sort (x) (hx : x ∈ tokens S) (y) (hy : y ∈ tokens S) (lt : key x < key y) :
      atP x < atP y := ord x.1 (mem_tokens.mp hx) y.1 (mem_tokens.mp hy) _ _ lt
  refine ⟨fun i a => column u v (i,a),column_inj u v,?_⟩
  intro c b hc
  change Tester S atP c b at hc
  have head : c u ↔ b := by
    apply hc.first hu 0
    intro j hj k ne
    have start : key (u,0) = 0 := (column_zero _).mpr rfl
    have nz : key (j,k) ≠ 0 := fun h => ne ((column_zero _).mp h)
    exact sort _ (mem_tokens.mpr hu) (j,k) (mem_tokens.mpr hj) (by omega)
  let T := (S.erase u).erase v
  have left : Paired T (fun i => z i 1) c := by
    apply hc.column key sort 1 0 {(u,0)}
    · intro x
      have eq : key x < 1 ↔ key x = 0 := by omega
      rw [mem_singleton,eq,column_zero]
      exact ⟨fun e => ⟨by rw [e];exact mem_tokens.mpr hu,e⟩,And.right⟩
    · simp
    · intro x
      simp only [mem_tokens,key,column_one,T,mem_erase]
      tauto
    intro i hi
    have k : key (i,0) = 1 :=
      (column_one _).mpr ⟨(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1,rfl⟩
    exact congrArg (z i) k
  have right : Paired S (fun i => z i 2) c := by
    let g := fun i : I => (i,(0 : Fin 2))
    apply hc.column key sort 2 1 ((S.erase v).image g)
    · rintro ⟨i,j⟩
      simp only [g,key,column_tail d,mem_image,mem_tokens,mem_erase,Prod.mk.injEq]
      constructor
      · rintro ⟨x,⟨ne,hx⟩,rfl,rfl⟩
        exact ⟨hx,ne,rfl⟩
      rintro ⟨hi,ne,rfl⟩
      exact ⟨i,⟨ne,hi⟩,rfl,rfl⟩
    · have inj : Function.Injective g := fun _ _ e => (Prod.mk.inj e).1
      have pos := card_pos.mpr ⟨u,hu⟩
      rw [card_image_of_injective _ inj,card_erase_of_mem hv]
      omega
    · exact fun x => and_congr Iff.rfl (column_two x) |>.trans
        (and_congr (mem_tokens (S := S) (a := x)) Iff.rfl)
    intro i _
    exact congrArg (z i) ((column_two _).mpr rfl)
  exact fun i hi => (connected c left right i hi u hu).trans head

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open LocalLemma

/-! ## Simultaneous choices on disjoint parent intervals -/

variable {I : Type} [DecidableEq I] {groups : Finset (Finset I)}
    {z : I → Fin 4 → ℕ}

private theorem combine (ord : Ordered z groups)
    (S : Finset I → Finset I) (sub : ∀ A ∈ groups, S A ⊆ A)
    (pick : Finset I → I → Fin 2 → Fin 4)
    (inj : ∀ A ∈ groups, ∀ i, Function.Injective (pick A i))
    (pattern : ∀ A ∈ groups, Weave (S A) (fun x => z x.1 (pick A x.1 x.2))) :
    ∃ r : I → Fin 2 → Fin 4, (∀ i ∈ groups.biUnion S, Function.Injective (r i)) ∧
      Weave (groups.biUnion S) (fun x => z x.1 (r x.1 x.2)) := by
  have common (i : I) : ∃ e : Fin 2 → Fin 4, ∀ A ∈ groups, i ∈ A → e = pick A i := by
    by_cases h : ∃ A ∈ groups, i ∈ A
    · obtain ⟨A,hA,hi⟩ := h
      refine ⟨pick A i,?_⟩
      intro B hB hj
      have eq : A = B := by
        by_contra diff
        exact Finset.disjoint_left.mp (ord.2 A hA B hB diff).1 hi hj
      rw [eq]
    exact ⟨fun _ => 0,fun A hA hi => (h ⟨A,hA,hi⟩).elim⟩
  choose r hr using common
  refine ⟨r,?_,?_⟩
  · intro i hi
    obtain ⟨A,hA,hs⟩ := mem_biUnion.mp hi
    rw [hr i A hA (sub A hA hs)]
    exact inj A hA i
  intro c b test i hi
  obtain ⟨A,hA,hs⟩ := mem_biUnion.mp hi
  refine pattern A hA c b ?_ i hs
  apply Tester.congr (z := fun x => z x.1 (r x.1 x.2))
  · intro j hj u
    rw [hr j A hA (sub A hA hj)]
  apply test.restrict (fun _ h => mem_biUnion.mpr ⟨A,hA,h⟩)
  intro j hj no
  obtain ⟨B,hB,hj⟩ := mem_biUnion.mp hj
  have ne : B ≠ A := fun e => no (e ▸ hj)
  rcases (ord.2 B hB A hA ne).2 with before|after
  · exact Or.inl (fun k hk a d => before _ (sub B hB hj) _ (sub A hA hk) _ _)
  exact Or.inr (fun k hk a d => after _ (sub B hB hj) _ (sub A hA hk) _ _)

theorem group_bound {δ a : ℝ} {N : ℕ} (groups : Finset (Finset I))
    (S : Finset I → Finset I) (sep : (groups : Set (Finset I)).PairwiseDisjoint S)
    (bound : ∀ A ∈ groups, a * A.card ≤ (N : ℝ)^δ * (S A).card) :
    a * (∑ A ∈ groups, A.card : ℕ) ≤ (N : ℝ)^δ * (groups.biUnion S).card := by
  rw [card_biUnion sep,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum bound

variable [Fintype I]

theorem choose_many {δ a : ℝ} (powers : Chains δ a) (pos : 0 < a)
    {t L N : ℕ} (z : I → Fin t → ℕ)
    (inj : Function.Injective (fun x : I × Fin t => z x.1 x.2))
    (hN : Fintype.card I ≤ N) (hL : 2 ≤ L) (ht : 2 ≤ t) (size : N*t ≤ t^L)
    (large : 3^L < t) :
    ∃ S : Finset I, ∃ pick : I → Fin 2 → Fin t,
      (∀ i ∈ S, Function.Injective (pick i)) ∧
      Weave S (fun x => z x.1 (pick x.1 x.2)) ∧
      a * Fintype.card I ≤ ((L*t^4 : ℕ) : ℝ) * (N : ℝ)^δ * S.card := by
  classical
  obtain ⟨groups,cols,ord,mass,sorted⟩ := four_groups (L := L) z inj hL ht
    ((Nat.mul_le_mul_right t hN).trans size) large
  let w := fun i j => z i (cols i j)
  have mono (A) (hA : A ∈ groups) (i : I) (hi : i ∈ A) : StrictMono (w i) :=
    fun _ _ h => sorted A hA i hi i hi _ _ h
  have sat (j : Fin 4) : Function.Injective (fun i => w i j) := by
    intro i k eq
    exact (Prod.mk.inj (inj (a₁ := (i,cols i j)) (a₂ := (k,cols k j)) eq)).1
  have localPick (A) (hA : A ∈ groups) :
      ∃ S ⊆ A, ∃ pick : I → Fin 2 → Fin 4, (∀ i, Function.Injective (pick i)) ∧
      Weave S (fun x => w x.1 (pick x.1 x.2)) ∧ a * A.card ≤ (N : ℝ)^δ * S.card := by
    obtain ⟨S,sub,ch,bound⟩ := powers.onSubset A (fun i => w i 1) (fun i => w i 2)
      (sat 1).injOn (sat 2).injOn ((card_le_univ _).trans hN)
    obtain ⟨pick,hp,ok⟩ := Chain.restore (z := w)
      (fun i hi j hj => sorted A hA i (sub hi) j (sub hj)) ch
    exact ⟨S,sub,pick,hp,ok,bound⟩
  choose! S sub pick ip ok bound using localPick
  obtain ⟨r,ir,pat⟩ := combine ord S sub pick ip ok
  have sep : (groups : Set (Finset I)).PairwiseDisjoint S := by
    intro A ha B hb diff
    exact Disjoint.mono (sub A ha) (sub B hb) (ord.2 A ha B hb diff).1
  refine ⟨groups.biUnion S,fun i j => cols i (r i j),?_,pat,?_⟩
  · intro i hi j k eq
    obtain ⟨A,ha,hs⟩ := mem_biUnion.mp hi
    exact ir i hi ((mono A ha i (sub A ha hs)).injective (congrArg (z i) eq))
  calc
    _ ≤ a * (((L*t^4 : ℕ) : ℝ) * (∑ A ∈ groups, A.card : ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ pos.le
      exact_mod_cast mass
    _ = ((L*t^4 : ℕ) : ℝ) * (a * (∑ A ∈ groups, A.card : ℕ)) := by ring
    _ ≤ ((L*t^4 : ℕ) : ℝ) * ((N : ℝ)^δ * (groups.biUnion S).card) :=
      mul_le_mul_of_nonneg_left (group_bound groups S sep bound) (by positivity)
    _ = _ := by ring

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## The matching theorem and the many-contact case -/

/-- The connected-chain form of the matching theorem of Bucić,
Christoph, Pokrovskiy and Steiner, proved here from finite estimates.
The first and last selected matching edges have their first-rail
endpoints free. -/
theorem chains (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ Chains δ a :=
  chains_of_powers (powers_of_words words) δ hδ

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {t w : ℕ}

theorem Detours.pos_injective (D : Detours P I t w) : Function.Injective D.pos := by
  intro i j e
  have eq := congrArg P.getVert e
  rw [Detours.pos,Detours.pos,P.getVert_support_idxOf (D.onPath _ _),
    P.getVert_support_idxOf (D.onPath _ _)] at eq
  exact D.inj eq

variable [Fintype V] [Fintype I] [DecidableEq I]

/-- Simultaneous insertion of detours having many contacts. -/
theorem many {δ a : ℝ} (powers : Chains δ a) (pos : 0 < a)
    {L N : ℕ} (hN : Fintype.card I ≤ N) (hL : 2 ≤ L) (ht : 2 ≤ t)
    (size : N*t ≤ t^L) (large : 3^L < t)
    (hp : P.IsPath) (D : Detours P I t w) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      a * w * Fintype.card I ≤ ((L*t^4 : ℕ) : ℝ) * (N : ℝ)^δ * Q.length := by
  obtain ⟨S,pick,hp',sel,bound⟩ := choose_many powers pos
    (fun i j => D.pos (i,j)) D.pos_injective hN hL ht size large
  obtain ⟨Q,hQ,sub,len⟩ := choose_detours hp D S pick hp' sel
  refine ⟨Q,hQ,sub,?_⟩
  calc
    _ = a * Fintype.card I * w := by ring
    _ ≤ ((L*t^4 : ℕ) : ℝ) * (N : ℝ)^δ * S.card * w :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = ((L*t^4 : ℕ) : ℝ) * (N : ℝ)^δ * ((w*S.card : ℕ) : ℝ) := by
      simp only [Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr len) (by positivity)

end LargeTransversals.Upper.Rail

end
