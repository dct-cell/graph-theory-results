module

public import Six.Tree
public import Six.UniformDefs
public import Six.UniformFibres
public import Six.EntropyAtoms

/-!
# Interfaces for output counts and common hit patterns

For a fixed outer label and micro-pattern the active positions are the
current positions outside the micro-pattern, including the whole-word
marker if the marker is listed in the position set.
-/

@[expose] public section

namespace Six

variable {Ω α Q : Type} [DecidableEq Ω]

open scoped Classical in
/-- The fibre for the letters in the micro-pattern and all lower outputs. -/
noncomputable def hitFibre (f : UniformTable Ω α Q) (pos : Pattern Ω → Pattern Ω)
    (W : Finset (Ω → α)) (P T : Pattern Ω) (x : Ω → α) : Finset (Ω → α) :=
  W.filter fun y => (∀ i ∈ cover T, x i = y i) ∧
    ∀ R ⊂ P, ∀ i ∈ pos R, f R i x = f R i y

theorem mem_hitFibre {f : UniformTable Ω α Q} {pos : Pattern Ω → Pattern Ω}
    {W : Finset (Ω → α)} {P T : Pattern Ω} {x y : Ω → α} :
    y ∈ hitFibre f pos W P T x ↔ y ∈ W ∧ (∀ i ∈ cover T, x i = y i) ∧
      ∀ R ⊂ P, ∀ i ∈ pos R, f R i x = f R i y := by
  classical
  exact Finset.mem_filter

/-- The active output tuple. -/
def hitOutput (f : UniformTable Ω α Q) (pos : Pattern Ω → Pattern Ω)
    (P T : Pattern Ω) (x : Ω → α) : (↥(pos P \ T) → Q) :=
  fun i => f P i.val x

/-- The number of distinct active outputs is small on each fibre. -/
def FewOutputs [DecidableEq Q] (f : UniformTable Ω α Q) (pos : Pattern Ω → Pattern Ω)
    (k : ℕ) (W : Finset (Ω → α)) (P T : Pattern Ω) : Prop :=
  ∀ x ∈ W,
    ((hitFibre f pos W P T x).image (hitOutput f pos P T)).card < k ^ (pos P \ T).card

/-- A list predictor at each position, with at least one success per word. -/
structure HitLists (f : UniformTable Ω α Q) (pos : Pattern Ω → Pattern Ω)
    (k : ℕ) (W : Finset (Ω → α)) (P T : Pattern Ω) where
  lists : Node Ω → (Ω → α) → Finset Q
  len : ∀ j, ∀ x ∈ W, (lists j x).card ≤ k
  read : ∀ j, ∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ cover T, x i = y i) →
    UniformObs pos f P j x y → lists j x = lists j y
  hit : ∀ x ∈ W, ∃ j ∈ pos P \ T, f P j x ∈ lists j x

/-- A common hit on a fixed set of surviving words. Its list at a word
may only depend on the letters in the micro-pattern and the observation. -/
def FixedHit (f : UniformTable Ω α Q) (pos : Pattern Ω → Pattern Ω)
    (k : ℕ) (W : Finset (Ω → α)) (P T : Pattern Ω) (j : Node Ω) : Prop :=
  j ∈ pos P \ T ∧ ∃ L : (Ω → α) → Finset Q,
    (∀ x ∈ W, (L x).card ≤ k) ∧
    (∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ cover T, x i = y i) →
      UniformObs pos f P j x y → L x = L y) ∧
    ∀ x ∈ W, f P j x ∈ L x

/-- The final prediction statement needed by the entropy argument. -/
def HitBound [DecidableEq α] (B M sMax : ℕ) (W : Finset (Ω → α))
    (A : Finset (Pattern Ω × Pattern Ω)) (target : Pattern Ω → Pattern Ω → Node Ω) : Prop :=
  ∀ (s : ℕ), s ≤ sMax → ∀ (Z j : Node Ω) (t : Finset (Pattern Ω)), M ≤ t.card →
    (∀ P ∈ t, P.card = s ∧ ∃ T, (P,T) ∈ A ∧ cover T ⊆ Z ∧ target P T = j) →
      ∀ x ∈ W, ((wordFiber W Z x).image (wordView j)).card < B

end Six
