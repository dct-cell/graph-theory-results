module

public import LPTLCT.Upper.Wiring.Words
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.OfFn

@[expose] public section

section

/-!
# Ordering the active cuts by their physical positions
-/

namespace LargeTransversals.Upper.Search.Wiring

variable {j t : ℕ}

/-- Each outside cut is entirely before or entirely after this strip. -/
def ClearStrip (has : Fin t → Bool) (priority : Index j t → ℕ)
    (f : Fin t → Index j t) : Prop :=
  ∀ x, Index.active has x → (∀ i, x ≠ f i) →
    (∀ i, priority x < priority (f i)) ∨ (∀ i, priority (f i) < priority x)

/-- The slot order is prescribed in every ancestor strip. -/
structure Priorities (has : Fin t → Bool) (priority : Index j t → ℕ) : Prop where
  distinct : ∀ x, Index.active has x → ∀ y, Index.active has y →
    priority x = priority y → x = y
  increasing : ∀ l b, StrictMono (fun i => priority (.slot l b i))
  clear : ∀ l b, ClearStrip has priority (.slot l b)

/-- Gate order within either role is unrestricted. The gap order is fixed. -/
structure TerminalPriorities (has : Fin 2 → Bool) (priority : Index j 2 → ℕ)
    : Prop extends Priorities has priority where
  all : ∀ i, has i = true
  gaps : ClearStrip has priority .gap
  before : priority (.gap 0) < priority (.gap 1)
  gates : ∀ b, ClearStrip has priority (.gate b)

def Arrange : Prop :=
  ∀ {j t : ℕ} {has : Fin t → Bool} {priority : Index j t → ℕ},
    Priorities has priority →
      ∃ O : Order j t, O.has = has ∧ O.line.Pairwise (fun x y => priority x < priority y)

def ArrangeTerminals : Prop :=
  ∀ {j : ℕ} {has : Fin 2 → Bool} {priority : Index j 2 → ℕ},
    TerminalPriorities has priority →
      ∃ O : Order j 2, O.has = has ∧ O.line.Pairwise (fun x y => priority x < priority y) ∧
        O.Terminals

end LargeTransversals.Upper.Search.Wiring

end

section

/-!
# Arranging strips in physical order

Sort the active cuts once. A prescribed increasing list is an interval
of this order if every other active cut lies on one side of the list.
-/

namespace LargeTransversals.Upper.Search.Wiring

open Finset

variable {j t : ℕ} {has : Fin t → Bool} {priority : Index j t → ℕ}

private theorem activeList (h : Priorities has priority) :
    ∃ L : List (Index j t), (∀ x, x ∈ L ↔ Index.active has x) ∧
      L.Pairwise (fun x y => priority x < priority y) := by
  classical
  let gates := (univ : Finset (Bool × Fin t)).image fun w => Index.gate (j := j) w.1 w.2
  let slots := (univ : Finset (Fin j × Bool × Fin t)).image fun w => Index.slot w.1 w.2.1 w.2.2
  let gaps := (univ.filter fun i => has i = true).image (Index.gap (j := j))
  let U := gates ∪ slots ∪ gaps
  have live (x : Index j t) : x ∈ U ↔ Index.active has x := by
    cases x <;> simp [U,gates,slots,gaps,Index.active]
  let le (x y : Index j t) := decide (priority x ≤ priority y)
  let L := U.toList.mergeSort le
  have mem (x : Index j t) : x ∈ L ↔ Index.active has x := by
    rw [← live]
    simp [L]
  have nd : L.Nodup := (List.mergeSort_perm U.toList le).nodup_iff.mpr U.nodup_toList
  have pw : L.Pairwise (fun x y => priority x ≤ priority y) := by
    have trans : ∀ a b c, le a b → le b c → le a c := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    have total : ∀ a b, le a b || le b a := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
    simpa only [L,le,decide_eq_true_eq] using List.pairwise_mergeSort trans total U.toList
  refine ⟨L,mem,(pw.and nd).imp_of_mem ?_⟩
  intro x y hx hy p
  exact lt_of_le_of_ne p.1 (fun eq => p.2 (h.distinct x ((mem _).mp hx) y ((mem _).mp hy) eq))

private theorem strip_infix {L M : List (Index j t)} {f : Fin t → Index j t}
    (mem : ∀ x, x ∈ L ↔ Index.active has x)
    (sorted : L.Pairwise (fun x y => priority x < priority y))
    (clear : ClearStrip has priority f) (active : ∀ i, Index.active has (f i))
    (entries : ∀ x, x ∈ M ↔ ∃ i, f i = x)
    (order : M.Pairwise (fun x y => priority x < priority y)) :
    List.IsInfix M L := by
  classical
  by_cases empty : M = []
  · rw [empty]
    exact List.nil_infix
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil M empty
  let before (x : Index j t) := decide (∀ y ∈ M, priority x < priority y)
  let after (x : Index j t) := decide (∀ y ∈ M, priority y < priority x)
  let A := L.filter before
  let B := L.filter after
  have left (x) (h : x ∈ A) : ∀ y ∈ M, priority x < priority y :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have right (x) (h : x ∈ B) : ∀ y ∈ M, priority y < priority x :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have ord : (A ++ M ++ B).Pairwise (fun x y => priority x < priority y) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨sorted.filter before,order,left⟩, sorted.filter after, ?_⟩
    intro x hx y hy
    rcases List.mem_append.mp hx with h | h
    · exact (left x h z hz).trans (right y hy z hz)
    exact right y hy x h
  have same (x : Index j t) : x ∈ A ++ M ++ B ↔ x ∈ L := by
    simp only [List.mem_append]
    constructor
    · rintro ((ha|hm)|hb)
      · exact (List.mem_filter.mp ha).1
      · obtain ⟨i,rfl⟩ := (entries x).mp hm
        exact (mem _).mpr (active i)
      · exact (List.mem_filter.mp hb).1
    intro hx
    by_cases hm : x ∈ M
    · exact Or.inl (Or.inr hm)
    rcases clear x ((mem x).mp hx) (fun i eq => hm ((entries x).mpr ⟨i,eq.symm⟩)) with lo | hi
    · refine Or.inl (Or.inl (List.mem_filter.mpr ⟨hx,decide_eq_true ?_⟩))
      intro w hw
      obtain ⟨i,rfl⟩ := (entries w).mp hw
      exact lo i
    · refine Or.inr (List.mem_filter.mpr ⟨hx,decide_eq_true ?_⟩)
      intro w hw
      obtain ⟨i,rfl⟩ := (entries w).mp hw
      exact hi i
  let rel := fun x y => priority x < priority y
  let _ : Std.Irrefl rel := ⟨fun x => Nat.lt_irrefl (priority x)⟩
  let _ : Std.Antisymm rel := ⟨fun _ _ a b => False.elim (Nat.lt_asymm a b)⟩
  exact ⟨A,B,List.Pairwise.eq_of_mem_iff (r := rel) ord sorted same⟩

theorem arrange : Arrange := by
  intro j t has priority h
  obtain ⟨L,mem,sorted⟩ := activeList h
  have nd : L.Nodup := sorted.imp (fun a => fun eq => Nat.ne_of_lt a (congrArg priority eq))
  refine ⟨⟨has,L,nd,mem,?_⟩,rfl,sorted⟩
  intro l b
  exact strip_infix mem sorted (h.clear l b) (fun _ => trivial)
    (fun _ => List.mem_ofFn) (List.pairwise_ofFn.mpr (h.increasing l b))

section Terminals

variable {gaps : Fin 2 → Bool} {rank : Index j 2 → ℕ}

private theorem pair_infix {L : List (Index j 2)} {f : Fin 2 → Index j 2}
    (mem : ∀ x, x ∈ L ↔ Index.active gaps x)
    (sorted : L.Pairwise (fun x y => rank x < rank y))
    (clear : ClearStrip gaps rank f) (active : ∀ i, Index.active gaps (f i))
    {i h : Fin 2} (ne : i ≠ h) (lt : rank (f i) < rank (f h)) :
    List.IsInfix [f i, f h] L := by
  refine strip_infix mem sorted clear active ?_ (by simp [lt])
  intro x
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨i,rfl⟩
    exact ⟨h,rfl⟩
  rintro ⟨z,rfl⟩
  rcases (show z = i ∨ z = h by omega) with rfl | rfl
  · exact Or.inl rfl
  exact Or.inr rfl

/-- The terminal layout follows for any order with these priorities. -/
theorem TerminalPriorities.terminals (h : TerminalPriorities gaps rank)
    {O : Order j 2} (has_eq : O.has = gaps)
    (sorted : O.line.Pairwise (fun x y => rank x < rank y)) : O.Terminals := by
  subst gaps
  refine ⟨h.all,pair_infix O.mem sorted h.gaps h.all (by decide) h.before,?_⟩
  intro b
  rcases lt_trichotomy (rank (.gate b 0)) (rank (.gate b 1)) with lt | eq | gt
  · exact ⟨0,1,by decide,pair_infix O.mem sorted (h.gates b) (fun _ => trivial) (by decide) lt⟩
  · have bad := h.distinct (.gate b 0) trivial (.gate b 1) trivial eq
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (Index.gate.inj bad).2)
  exact ⟨1,0,by decide,pair_infix O.mem sorted (h.gates b) (fun _ => trivial) (by decide) gt⟩

theorem arrangeTerminals : ArrangeTerminals := by
  intro j has priority h
  obtain ⟨O,has_eq,sorted⟩ := arrange h.toPriorities
  exact ⟨O,has_eq,sorted,h.terminals has_eq sorted⟩

end Terminals

end LargeTransversals.Upper.Search.Wiring

end
