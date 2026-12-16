module

public import LPTLCT.Upper.Physical.Endgame
public import LPTLCT.Upper.Arms
public import LPTLCT.Upper.Rail.ThreeContacts

@[expose] public section

section

namespace LargeTransversals.Upper
open Finset SimpleGraph
open scoped Sym2

/-!
# From the obstruction at large transversal number to bounds in terms of order

An edge on a longest cycle can be deleted to give a path with fixed ends,
so the search argument also works for cycles. All estimates apply to the
combined family whenever it is intersecting.
-/
open Filter Real Pairs

noncomputable section
def Exponent (α : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
    N ≤ Fintype.card V → ∀ (G : SimpleGraph V) (F : Set (Finset V)),
      Intersecting F → (∀ A ∈ F, Deficit G A 0) →
      (τ F:ℝ) < (Fintype.card V:ℝ)^α

private theorem power_transfer {k n t : ℕ} {α u : ℝ}
    (a : 1/3 ≤ α) (pos : 0 < u) (margin : 1 ≤ α*u)
    (size : max 2 (t^3) ≤ n) (high : (n:ℝ)^α ≤ k) :
    t ≤ k ∧ (n:ℝ) ≤ (k:ℝ)^u := by
  obtain ⟨large,threshold⟩ := max_le_iff.mp size
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have real : 0 < (n:ℝ) := zero_lt_one.trans_le h
  have rise : (n:ℝ) ≤ (k:ℝ)^u := by
    calc
      _ = (n:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (n:ℝ)^(α*u) := rpow_le_rpow_of_exponent_le h margin
      _ = ((n:ℝ)^α)^u := rpow_mul real.le _ _
      _ ≤ _ := rpow_le_rpow (rpow_nonneg real.le _) high pos.le
  have top : (t:ℝ)^3 ≤ n := by exact_mod_cast threshold
  have bottom : (t:ℝ) ≤ (n:ℝ)^α := by
    calc
      _ = ((t:ℝ)^3)^(1/3:ℝ) := by
        rw [← rpow_natCast_mul (by positivity : (0:ℝ) ≤ t)]
        norm_num
      _ ≤ (n:ℝ)^(1/3:ℝ) := rpow_le_rpow (by positivity) top (by norm_num)
      _ ≤ _ := rpow_le_rpow_of_exponent_le h a
  exact ⟨by exact_mod_cast bottom.trans high,rise⟩

theorem exponent_of_no_arms
    (detours : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ Rail.Three ε c)
    (no : Search.NoArms.{0}) (ε : ℝ) (small : 0 < ε) :
    Exponent (7/18 + ε) := by
  let ξ : ℝ := min ε (1/1000)
  have pos : 0 < ξ := lt_min small (by norm_num)
  have tiny : ξ ≤ 1/1000 := min_le_right _ _
  have large : ξ ≤ ε := min_le_left _ _
  have rise : 0 < 2 + Search.a ξ := by unfold Search.a; linarith
  have margin : 1 ≤ (7/18 + ε)*(2+Search.a ξ) := by
    unfold Search.a
    nlinarith only [tiny,large,pos,small]
  obtain ⟨N,order⟩ := eventually_atTop.mp (no_small detours no ξ pos tiny)
  refine ⟨max 2 (N^3),?_⟩
  intro V _ _ size G F inter optimal
  by_contra! high
  obtain ⟨kbig,enough⟩ := power_transfer (by linarith) rise margin size high
  exact order _ kbig G F rfl inter optimal enough

variable {V : Type} [DecidableEq V] [Fintype V]

def TwoConnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ 3 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected

abbrev LongPaths (G : SimpleGraph V) := Route.family Route.verts (Route.Path G)
abbrev LongCycles (G : SimpleGraph V) := Route.family Route.verts (Route.Cycle G)

/-- One hitting set for the longest paths and, when G is two-connected,
simultaneously for its longest cycles. -/
def BoundAt (G : SimpleGraph V) (x : ℝ) : Prop :=
  ∃ S : Finset V, (S.card:ℝ) ≤ x ∧ Hits 1 (LongPaths G) S ∧
    (TwoConnected G → Hits 1 (LongCycles G) S)

omit [Fintype V] [DecidableEq V] in
theorem Exponent.eventually_bound {α : ℝ} (theoremF : Exponent α) :
    ∃ N : ℕ, ∀ {U : Type} [DecidableEq U] [Fintype U],
      N ≤ Fintype.card U → ∀ G : SimpleGraph U, G.Connected →
        BoundAt G ((Fintype.card U:ℝ)^α) := by
  obtain ⟨N,number⟩ := theoremF
  refine ⟨N,?_⟩
  intro U dec fin big G conn
  by_cases two : TwoConnected G
  · have int := longestBoth_intersecting two
    have bound := number big G _ int (fun _ => longestBoth_deficit)
    obtain ⟨S,meet,eq,_⟩ := τ_minimum int.empty_notMem
    refine ⟨S,?_,fun A hA => meet A (Or.inl hA), fun _ A hA => meet A (Or.inr hA)⟩
    rw [eq]
    exact bound.le
  have int := longestPaths_intersecting conn
  have bound := number big G _ int (fun _ hA => longestBoth_deficit (Or.inl hA))
  obtain ⟨S,meet,eq,_⟩ := τ_minimum int.empty_notMem
  refine ⟨S,?_,meet,fun h => False.elim (two h)⟩
  rw [eq]
  exact bound.le

end

end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper
open Finset SimpleGraph
open scoped Sym2

/-!
## Combining the two ends of the argument

The physical endgame follows from the weighted three-contact theorem.
The remaining middle step is the exclusion of a system of starting
intervals by the ordered search.
-/

theorem physical_endgame : Search.Endgame.{0} :=
  Physical.endgame_of_three Rail.three

theorem family_of_search (search : Search.Endgame.{0} → Search.NoArms.{0})
    (ε : ℝ) (pos : 0 < ε) : Exponent (7/18 + ε) :=
  exponent_of_no_arms Rail.three (search physical_endgame) ε pos

theorem bound_of_search (search : Search.Endgame.{0} → Search.NoArms.{0})
    (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
        BoundAt G ((Fintype.card V:ℝ)^(7/18+ε)) :=
  (family_of_search search ε pos).eventually_bound

end LargeTransversals.Upper

end
