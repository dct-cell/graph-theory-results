module

public import LPTLCT.Upper.Physical.Network

@[expose] public section

section

/-! # Numeric inputs to the donor network

At the first missed block the actual line length determines the saving
`f - F`. The same plan applies to the original priced system. Its candidate
indices are the donor's surviving terminal list, and the return line remains
forbidden. -/

namespace LargeTransversals.Upper.Physical

open Finset

open SimpleGraph Search Filter

namespace Network

/-- A single choice rule for all triples of admissible exponents. -/
def Plans (ξ : ℝ) (k : ℕ) : Prop :=
  ∀ f δ μ : ℝ,
    0 ≤ μ → α₀ ξ ≤ δ - μ → ξ ≤ f - 2 * δ → f ≤ 4 / 7 →
    ∃ P : Plan,
      (k : ℝ) ^ (1 - f + δ - 31 * η ξ) ≤ P.K ∧
      (P.K : ℝ) ≤ (k : ℝ) ^ (1 - f + δ - 30 * η ξ) ∧
      (P.limit : ℝ) ≤ (k : ℝ) ^ (δ - μ) ∧
      (P.M : ℝ) ≤ (k : ℝ) ^ (f - δ + 15 * η ξ) ∧
      ∀ n b eligible weight length : ℕ,
        n ≤ k ^ 3 → b ≤ k →
        (k : ℝ) ^ (1 - 2 * η ξ) ≤ eligible →
        (weight : ℝ) ≤ (k : ℝ) ^ (1 + f + 12 * η ξ) →
        (length : ℝ) ≤ (k : ℝ) ^ ((f - μ) + 11 * η ξ) →
        P.Fits n b eligible weight length

theorem evtPlans (ξ : ℝ) (hξ : 0 < ξ) (sξ : ξ ≤ 1 / 1000) :
    ∀ᶠ k : ℕ in atTop, Plans ξ k := exists_plan ξ hξ sξ

end Network

namespace Donor

open Rate

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X : Finset V} {m s k M N r₀ Δ c B : ℕ}
    {ξ x p F v : ℝ}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

private theorem plan_supply (lev : Level ξ x p k m s R) : s / 10 ≤ k := by
  have pos : 0 < logK k := Nat.succ_pos _
  exact (Nat.div_le_self _ _).trans ((Nat.le_mul_of_pos_left _ pos).trans lev.small)

private theorem plan_order (gl : Global G Fm D X ξ x k) (g : Large ξ k) :
    Fintype.card V ≤ k ^ 3 := by
  have lower : LB k (k ^ 3) (1 * (3 : ℕ)) := g.own.2.power 3
  have upper : UB k (Fintype.card V) (2 + a ξ) := gl.order
  apply upper.le lower g
  unfold a
  norm_num
  linarith [g.pos]

/-- The region volume plus the full integer price budget of the row. -/
theorem plan_weight (lev : Level ξ x p k m s R)
    (g : Large ξ k) (phase : Phase ξ p) (i : Fin m) :
    UB k ((R.row i).C.card + s / 10 * maxLine ξ p k) (1 + f ξ p + 12 * η ξ) := by
  have row : UB k (R.row i).C.card (1 + f ξ p + 4 * η ξ) := by
    rw [f,← add_sub_assoc]
    exact lev.volume i
  have raw : UB k (s / 10) 1 := g.own.1.shrink (plan_supply lev)
  have cap : UB k (maxLine ξ p k) (f ξ p + 10 * η ξ + sl ξ) :=
    g.up_hi (show 0 ≤ f ξ p + 10 * η ξ by linarith only [phase.size.1,g.ηpos])
  exact row.add (raw.mul cap g) g (by unfold sl; linarith only [g.ηpos])
    (by unfold sl; linarith only [g.ηpos])

variable (d : Donor C)

/-- Actual candidate lengths, taking account of the dyadic bin. -/
theorem plan_length (q : Data ξ p F k d.W.card M N r₀ Δ C.low) :
    UB k (min (maxLine ξ p k) (2 * C.low - 1)) (F + 11 * η ξ) := by
  have bound := (q.large.constant 2 (by decide)).mul q.line_hi q.large
  exact (bound.mono q.large (by unfold sl; linarith only [q.large.ηpos])).shrink
    ((min_le_right _ _).trans (Nat.sub_le _ _))

/-- The plan uniformly guarantees all inequalities needed at the donor.
The observed block controls the length saving. -/
theorem plan_fits (gl : Global G Fm D X ξ x k) (lev : Level ξ x p k m s R)
    (q : Data ξ p F k d.W.card M N r₀ Δ C.low)
    (obs : AtBlock ξ v k c B) (ok : Fits ξ p F v)
    (hp : Network.Plans ξ k) :
    ∃ P : Network.Plan,
      LB k P.K (1 - f ξ p + δ ξ p - 31 * η ξ) ∧
      UB k P.K (1 - f ξ p + δ ξ p - 30 * η ξ) ∧
      UB k P.limit (δ ξ p - (f ξ p - F)) ∧
      UB k P.M (f ξ p - δ ξ p + 15 * η ξ) ∧
      P.Fits (Fintype.card V) (s/10) d.candidate.card
        ((R.row d.i).C.card + s/10 * maxLine ξ p k)
        (min (maxLine ξ p k) (2 * C.low - 1)) := by
  obtain ⟨nonneg,gap,slack,upper⟩ := (q.point obs).saving ok
  obtain ⟨P,low,hi,limit,cost,fit⟩ :=
    hp (f ξ p) (δ ξ p) (f ξ p - F) nonneg gap slack upper
  refine ⟨P,low,hi,limit,cost,fit _ _ _ _ _ (plan_order gl q.large)
    (plan_supply lev) ?_ (plan_weight lev q.large q.lines.toPhase d.i).val ?_⟩
  · rw [d.candidate_card]
    exact q.stock.val
  rw [sub_sub_cancel]
  exact (d.plan_length q).val

end Donor

end LargeTransversals.Upper.Physical

end

section

/-! # Installing the network on the donor row

Use the actual charged lines throughout, with their common upper bound
from the dyadic class. This keeps all contacts with the return line
excluded by the original choice of candidates. -/

namespace LargeTransversals.Upper.Physical.Donor

open Finset

open SimpleGraph Search Rate

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X : Finset V} {m s k M N r₀ Δ c B : ℕ}
    {ξ x p F v : ℝ}
    {R : Search.Field G Fm D m s (logK k)}
    {A : LineFamily R (s/10) (maxLine ξ p k)} {C : Class A}

/-- The four power estimates and the full grouping on the original system. -/
theorem plan (d : Donor C) (gl : Global G Fm D X ξ x k)
    (lev : Level ξ x p k m s R) (q : Data ξ p F k d.W.card M N r₀ Δ C.low)
    (obs : AtBlock ξ v k c B) (ok : Fits ξ p F v) (hp : Network.Plans ξ k) :
    ∃ P : Network.Plan,
      LB k P.K (1 - f ξ p + δ ξ p - 31 * η ξ) ∧
      UB k P.K (1 - f ξ p + δ ξ p - 30 * η ξ) ∧
      UB k P.limit (δ ξ p - (f ξ p - F)) ∧
      UB k P.M (f ξ p - δ ξ p + 15 * η ξ) ∧
      Nonempty (Network.Package A d.i d.candidate d.S₀ P) := by
  obtain ⟨P,lo,hi,limit,cost,fit⟩ := d.plan_fits gl lev q obs ok hp
  exact ⟨P,lo,hi,limit,cost,A.network d.i d.candidate d.S₀ P _
    (fun _ e => (gl.best _ e).connectedOn) d.candidate_short d.candidate_free fit⟩

end LargeTransversals.Upper.Physical.Donor

end

section

/-! # The two samples for the closing argument

The preliminary sample uses the actual length exponent of the donor lines.
After grouping we sample the leaves of the installed network. Both choices
use the same uniform sampling threshold. -/

namespace LargeTransversals.Upper.Physical

open Finset

open SimpleGraph Filter Search

/-- The sampling guarantee needed at one value of the search parameter. -/
def Samples (ξ : ℝ) (k : ℕ) : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D H Y : Finset V} {m s L b T r₀ Δ : ℕ}
    {R : Search.Field G Fm D m s L} {A : LineFamily R b T} {C : Class A}
    {x : ℝ}, Global G Fm D Y ξ x k → ∀ (X : Receivers C H r₀ Δ)
    (W : Finset V) (w : ℝ), 0 ≤ w → (k : ℝ) ^ (w + η ξ) ≤ W.card →
    ∃ U, X.Sampled W U k ((k : ℝ) ^ (-w)) (η ξ)

theorem evtSamples (ξ : ℝ) (pos : 0 < ξ) :
    ∀ᶠ k : ℕ in atTop, Samples ξ k := by
  have ep : 0 < η ξ := by unfold η; positivity
  filter_upwards [sample_power (η ξ) ep] with k choice
  intro V _ _ G Fm D H Y m s L b T r₀ Δ R A C x gl X W w lo many
  exact choice gl X W w lo many

namespace Donor

open Rate

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {Fm : Set (Finset V)} {D X : Finset V} {m s L b T k M N r₀ Δ j loss : ℕ}
    {ξ x p F : ℝ}
    {R : Search.Field G Fm D m s L}
    {A : LineFamily R b T} {C : Class A}
    (d : Donor C)

/-- Preliminary sample of labels reached by the full donor lines. -/
theorem sample₁ (gl : Global G Fm D X ξ x k)
    (q : Data ξ p F k d.W.card M N r₀ Δ C.low) (pruned : C.Pruned j loss)
    (hs : Samples ξ k) :
    ∃ U, (d.receivers pruned).Sampled d.W U k
      ((k : ℝ) ^ (-Rate.sample₁ ξ F)) (η ξ) := by
  have ep := q.large.ηpos
  have lo : 0 ≤ Rate.sample₁ ξ F := by
    unfold Rate.sample₁
    linarith only [q.lines.left,ep]
  have high : Rate.sample₁ ξ F + η ξ ≤ 1 - 2 * η ξ := by
    have maxF := q.lines.right.trans q.lines.toPhase.size.2
    unfold a at maxF
    unfold Rate.sample₁ η
    linarith only [maxF,gl.pos]
  exact hs gl (d.receivers pruned) d.W _ lo (q.stock.mono q.large high).val

/-- After grouping only the actual leaves of the package are sampled. -/
theorem sample₂ (gl : Global G Fm D X ξ x k)
    (q : Data ξ p F k d.W.card M N r₀ Δ C.low) (pruned : C.Pruned j loss)
    {P : Network.Plan} (pack : Network.Package A d.i d.candidate d.S₀ P)
    (stock : LB k P.K (1 - f ξ p + δ ξ p - 31 * η ξ)) (hs : Samples ξ k) :
    ∃ U, (d.receivers pruned).Sampled pack.leaves U k
      ((k : ℝ) ^ (-Rate.sample₂ ξ)) (η ξ) := by
  have lo : 0 ≤ Rate.sample₂ ξ := by unfold Rate.sample₂; linarith only [q.large.ηpos]
  have high : Rate.sample₂ ξ + η ξ ≤ 1 - f ξ p + δ ξ p - 31 * η ξ := by
    have upper := q.lines.toPhase.size.2
    have lower := Rate.Phase.δpos (ξ := ξ) (p := p)
    unfold a at upper
    unfold α₀ at lower
    unfold Rate.sample₂ η
    linarith only [upper,lower,gl.pos]
  apply hs gl (d.receivers pruned) pack.leaves _ lo
  rw [pack.leaves_card]
  exact (stock.mono q.large high).val

end Donor

end LargeTransversals.Upper.Physical

end
