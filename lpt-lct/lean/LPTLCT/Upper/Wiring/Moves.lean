module

public import LPTLCT.Upper.Wiring.ChoicePart1

@[expose] public section

section

/-!
# Single exchanges of letter occurrences

A change of assignment is made in a single family of ports. We compare
the readings on that family and on its complement separately, so the
other occurrences of the same letters need no uniqueness assumption.
-/

namespace LargeTransversals.Upper.Search.Wiring

namespace Exchange

variable {ι Ω : Type*} [DecidableEq ι]

/-- Evidence for one instance of the exchange property. -/
def Can (L : List ι) (w : Ω → ι → ℕ × ℕ) (o : Ω) (a b : ℕ) : Prop :=
  ∃ (o' : Ω) (p q : ι × Bool), p.1 ∈ L ∧ q.1 ∈ L ∧
    endpoint (w o) p = a ∧ endpoint (w o) q = b ∧
    ∀ r : ι × Bool, r.1 ∈ L →
      endpoint (w o') r = endpoint (w o) (Equiv.swap p q r)

end Exchange

end LargeTransversals.Upper.Search.Wiring

end

section

/-!
# Exchanges in a parent bank

The movable occurrence is at the minus port of an intermediate slot
and at the plus port of a bottom slot. Composing its assignment with
a transposition of the two occupied slots leaves every other port fixed.
-/

namespace LargeTransversals.Upper.Search.Wiring.Exchange

variable {j t : ℕ} {A : Type*}

private def slotPort (l : Fin j) (b : Bool) (i : Fin t) : Index j t × Bool :=
  (.slot l b i, if l.val + 1 < j then false else true)

private theorem slotPort_inj (l : Fin j) (b : Bool) :
    Function.Injective (slotPort (t := t) l b) := by
  intro u v h
  have eq : Index.slot l b u = Index.slot l b v := congrArg Prod.fst h
  exact (Index.slot.inj eq).2.2

variable (O : Order j t) (r : Rank t)
    (w : Step j t × A → Index j t → ℕ × ℕ)
    (slots : ∀ π a l b i, w (π, a) (.slot l b i) = slotWord r π l b i)

include slots in
private theorem read_slot (π : Step j t) (a : A) (l : Fin j) (b : Bool) (i : Fin t) :
    endpoint (w (π, a)) (slotPort l b i) =
      parentLetter l.val b ((π l b).symm i) := by
  by_cases h : l.val + 1 < j <;> simp [endpoint, slotPort, slots, slotWord, h]

include slots in
theorem bank
    (gates : ∀ π π' a b i, w (π', a) (.gate b i) = w (π, a) (.gate b i))
    (gaps : ∀ π π' a i, w (π', a) (.gap i) = w (π, a) (.gap i))
    (o : Step j t × A) {x y : ℕ} (h : Bank j t x y) :
    Can O.line w o x y := by
  obtain ⟨π, a⟩ := o
  obtain ⟨l, b, i, k, rfl, rfl⟩ := h
  let u := π l b i
  let v := π l b k
  let π' : Step j t := Function.update π l
    (Function.update (π l) b ((π l b).trans (Equiv.swap u v)))
  have exch : π' l b = (π l b).trans (Equiv.swap u v) := by simp [π']
  refine ⟨(π', a), slotPort l b u, slotPort l b v,
    (O.mem _).mpr trivial, (O.mem _).mpr trivial, ?_, ?_, ?_⟩
  · rw [read_slot r w slots, Equiv.symm_apply_apply]
  · rw [read_slot r w slots, Equiv.symm_apply_apply]
  intro p _
  refine swap_on_bank (a := u) (b := v) (slotPort l b) (slotPort_inj l b) ?_ ?_ p
  · intro z
    rw [read_slot r w slots, read_slot r w slots, exch]
    rfl
  rintro ⟨ind, side⟩ avoid
  cases ind with
  | gate c z =>
    simp only [endpoint, gates π π' a c z]
  | gap z =>
    simp only [endpoint, gaps π π' a z]
  | slot m c z =>
    by_cases level : m = l
    · subst m
      by_cases role : c = b
      · subst c
        have no := avoid z
        by_cases endLevel : l.val + 1 < j <;> cases side <;>
          simp [slotPort, endpoint, slots, slotWord, endLevel] at no ⊢
      · have eq : π' l c = π l c := by simp [π', role]
        simp only [endpoint, slots, slotWord, eq]
    · have eq : π' m c = π m c := by simp [π', level]
      simp only [endpoint, slots, slotWord, eq]

end LargeTransversals.Upper.Search.Wiring.Exchange

end

section

/-!
# Exchanges at the gaps

In an optional gap the two ends of a single cut change places. In a
terminal test the two assignments are independent, so we can exchange
one role across gaps while fixing the other role. The latter argument
does not depend on whether the gates are already at the root.
-/

namespace LargeTransversals.Upper.Search.Wiring.Exchange

variable {j t : ℕ} {Ω : Type*}

private theorem read_gap (O : Order j t) (r : Rank t) (π : Step j t) (f : Flips t)
    (i : Fin t) (s : Bool) :
    endpoint (trial O r (π, f)) (.gap i, s) =
      free O.has (if s then !(f i) else f i) i := by
  cases s <;> rfl

theorem optional (O : Order j t) (r : Rank t) (o : Step j t × Flips t)
    (i : Fin t) (u v : Bool) (hi : O.has i = true)
    (hne : free O.has u i ≠ free O.has v i) :
    Can O.line (trial O r) o (free O.has u i) (free O.has v i) := by
  obtain ⟨π, f⟩ := o
  have huv : u ≠ v := fun h => hne (by rw [h])
  have initial (b : Bool) :
      ∃ s : Bool, (if s then !b else b) = u ∧ (if !s then !b else b) = v := by
    cases b <;> cases u <;> cases v <;> first | exact (huv rfl).elim | decide
  obtain ⟨s, hs, hn⟩ := initial (f i)
  let f' := Function.update f i (!(f i))
  let port : Bool → Index j t × Bool := fun a => (.gap i, a)
  have on (a : Bool) : (port a).1 ∈ O.line := (O.mem _).mpr hi
  refine ⟨(π, f'), port s, port (!s), on _, on _, ?_, ?_, ?_⟩
  · exact (read_gap O r π f i s).trans (congrArg (fun b => free O.has b i) hs)
  · exact (read_gap O r π f i (!s)).trans (congrArg (fun b => free O.has b i) hn)
  intro p _
  refine swap_on_bank (a := s) (b := !s) port (fun _ _ h => congrArg Prod.snd h) ?_ ?_ p
  · intro a
    cases a <;> cases s <;> simp [port, read_gap, f']
  rintro ⟨ind, side⟩ avoid
  cases ind with
  | gate _ _ => rfl
  | slot _ _ _ => rfl
  | gap k =>
    have ne : k ≠ i := by
      intro h
      subst k
      exact avoid side rfl
    simp [read_gap, f', ne]

private def gapPort (e : Bool) (i : Fin 2) : Index j 2 × Bool := (.gap i, e)

private theorem gapPort_inj (e : Bool) :
    Function.Injective (gapPort (j := j) e) := by
  intro u v h
  exact Index.gap.inj (congrArg Prod.fst h)

variable (w : Ω → Index j 2 → ℕ × ℕ) (choose : Assign → Ω)
    (gaps : ∀ a i, w (choose a) (.gap i) = (2*(a false i).val, 2*(a true i).val+1))

include gaps in
private theorem read_fixed (a : Assign) (e : Bool) (i : Fin 2) :
    endpoint (w (choose a)) (gapPort e i) = 2 * (a e i).val + e.toNat := by
  cases e <;> simp [endpoint, gapPort, gaps]

include gaps in
theorem terminal (O : Order j 2) (ho : O.Terminals)
    (gates : ∀ a a' b i, w (choose a') (.gate b i) = w (choose a) (.gate b i))
    (slots : ∀ a a' l b i, w (choose a') (.slot l b i) = w (choose a) (.slot l b i))
    (a : Assign) (e : Bool) (i k : Fin 2) :
    Can O.line w (choose a) (2*i.val + e.toNat) (2*k.val + e.toNat) := by
  let u := (a e).symm i
  let v := (a e).symm k
  let a' : Assign := Function.update a e ((Equiv.swap u v).trans (a e))
  have on (h : Fin 2) : (gapPort (j := j) e h).1 ∈ O.line := (O.mem _).mpr (ho.1 h)
  refine ⟨choose a', gapPort e u, gapPort e v, on _, on _, ?_, ?_, ?_⟩
  · rw [read_fixed w choose gaps, Equiv.apply_symm_apply]
  · rw [read_fixed w choose gaps, Equiv.apply_symm_apply]
  intro p _
  refine swap_on_bank (a := u) (b := v) (gapPort e) (gapPort_inj e) ?_ ?_ p
  · intro h
    rw [read_fixed w choose gaps, read_fixed w choose gaps]
    simp [a']
  rintro ⟨ind, side⟩ avoid
  cases ind with
  | gate b h => simp only [endpoint, gates a a' b h]
  | slot l b h => simp only [endpoint, slots a a' l b h]
  | gap h =>
    have ne : side ≠ e := by
      intro eq
      subst side
      exact avoid h rfl
    change endpoint (w (choose a')) (gapPort side h) =
      endpoint (w (choose a)) (gapPort side h)
    rw [read_fixed w choose gaps, read_fixed w choose gaps]
    simp [a', ne]

end LargeTransversals.Upper.Search.Wiring.Exchange

end

section

/-!
# Allowed exchanges of the wiring words

All the transpositions used in the circuit-merging argument are realised
by actual changes of the assignments. No rank ordering or bound on the
number of positions per bank is needed for these exchanges.
-/

namespace LargeTransversals.Upper.Search.Wiring

variable {j t : ℕ}

/-- Older slot assignments and optional gap orientations. -/
theorem moves (O : Order j t) (r : Rank t) :
    Move O.line (trial O r) (Switch O) := by
  intro o x y switch hne
  rcases switch with bank | ⟨i, u, v, hi, rfl, rfl⟩
  · exact Exchange.bank O r (trial O r) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) o bank
  · exact Exchange.optional O r o i u v hi hne

/-- Older slot assignments and independent role assignments to the two
terminal gaps. -/
theorem moves_dual (O : Order j 2) (ho : O.Terminals) (r : Rank 2) :
    Move O.line (dual j r) (TerminalSwitch j) := by
  rintro ⟨π, a⟩ x y (bank | ⟨e, i, k, rfl, rfl⟩) _
  · exact Exchange.bank O r (dual j r) (by intros; rfl) (by intros; rfl)
      (by intros; rfl) (π, a) bank
  · exact Exchange.terminal (dual j r) (fun c => (π, c)) (by intros; rfl)
      O ho (by intros; rfl) (by intros; rfl) a e i k

/-- At the roots there are no older slots. The gap assignments are still
independently variable in the two roles. -/
theorem moves_root (O : Order 0 2) (ho : O.Terminals) (r : Rank 2) :
    Move O.line (rootWord r) (TerminalSwitch 0) := by
  rintro a x y (⟨l, _⟩ | ⟨e, i, k, rfl, rfl⟩) _
  · exact Fin.elim0 l
  · exact Exchange.terminal (rootWord r) id (by intros; rfl)
      O ho (by intros; rfl) (by intros; rfl) a e i k

end LargeTransversals.Upper.Search.Wiring

end
