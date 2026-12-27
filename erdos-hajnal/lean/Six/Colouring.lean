module

public import Six.Main
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Positivity

/-! The same examples rule out polynomial colouring bounds for the
once-subdivided claw, even when all holes of length at least six are forbidden. -/

@[expose] public section
namespace Six
open Filter SimpleGraph Finset

/-- A polynomial bound for the chromatic number on the class excluding H. -/
def PolynomialChiBounded {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsEmpty (H ↪g G) →
    G.chromaticNumber ≤ ↑(C * (G.cliqueNum + 1)^d)

/-- The polynomial form of the Gyárfás–Sumner conjecture. -/
def PolynomialGyarfasSumner : Prop :=
  ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree → PolynomialChiBounded T

/-- Each colour class has size at most the independence number. -/
theorem card_le_colors {n b : ℕ} {G : SimpleGraph (Fin n)} (hb : G.Colorable b) :
    n ≤ b * G.indepNum := by
  obtain ⟨c⟩ := hb
  let S (i : Fin b) := univ.filter fun x => c x = i
  have sub : (univ : Finset (Fin n)) ⊆ univ.biUnion S := by
    intro x _
    exact mem_biUnion.mpr ⟨c x,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have each : ∀ i ∈ univ, (S i).card ≤ G.indepNum := by
    intro i _
    apply SimpleGraph.IsIndepSet.card_le_indepNum
    intro x hx y hy _ h
    exact c.valid h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  simpa only [card_univ,Fintype.card_fin] using
    (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ each)

/-- Evaluate the main theorem at orders m^(d+1). Its uniform bound on
independence leaves one full power of m to absorb the proposed coefficient. -/
theorem chromatic_counterexamples (C d N : ℕ) :
    ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
      (∀ ℓ : ℕ, 6 ≤ ℓ → IsEmpty (cycleGraph ℓ ↪g G)) ∧
      IsEmpty (S222 ↪g G) ∧ ↑(C * (G.cliqueNum + 1)^d) < G.chromaticNumber := by
  let ε := (((d+1 : ℕ) : ℝ))⁻¹
  have hd : 0 < ((d+1 : ℕ) : ℝ) := by positivity
  obtain ⟨K,hK⟩ := main_theorem ε (inv_pos.mpr hd)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hK
  let m := N + n₀ + C*K + 1
  have hm : 0 < m := by unfold m; omega
  have hl : m ≤ m^(d+1) := Nat.le_self_pow (Nat.succ_ne_zero d) _
  obtain ⟨G,hholes,hclaw,hi,hc⟩ := hn₀ (m^(d+1)) ((show n₀ ≤ m by unfold m; omega).trans hl)
  have hp : ((m^(d+1) : ℕ) : ℝ)^ε = (m : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      show ((d+1 : ℕ) : ℝ)*ε = 1 from mul_inv_cancel₀ hd.ne', Real.rpow_one]
  rw [hp] at hc
  have hω : G.cliqueNum + 1 ≤ m := Nat.cast_lt.mp hc
  refine ⟨m^(d+1),(show N ≤ m by unfold m; omega).trans hl,G,hholes,hclaw,?_⟩
  apply lt_of_not_ge
  intro hχ
  have hcard := card_le_colors (chromaticNumber_le_iff_colorable.mp hχ)
  exact (lt_irrefl (m^(d+1))) (calc
    m^(d+1) ≤ C * (G.cliqueNum + 1)^d * G.indepNum := hcard
    _ ≤ C * m^d * K := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hω d)) hi
    _ = C * K * m^d := by rw [Nat.mul_right_comm]
    _ < m * m^d := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (Nat.pow_pos hm)
    _ = m^(d+1) := (pow_succ' _ _).symm)

theorem S222_not_polynomial : ¬ PolynomialChiBounded S222 := by
  rintro ⟨C,d,h⟩
  obtain ⟨n,_,G,_,hfree,hlarge⟩ := chromatic_counterexamples C d 0
  exact hlarge.not_ge (h n G hfree)

theorem not_polynomial_gyarfas_sumner : ¬ PolynomialGyarfasSumner :=
  fun h => S222_not_polynomial (h _ S222_isTree)

end Six
