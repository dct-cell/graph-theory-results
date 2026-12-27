module

public import ErdosHajnal.MainTheorem
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Graph colouring (Section 1)

Scott and Seymour conjectured that for every tree `T` there is a polynomial `f` such that
`χ(G) ≤ f(ω(G))` for every `T`-free graph `G`. This fails for every tree `T` that admits a rotation:
Theorem 1.2 gives a `T`-free graph `G` on `n` vertices with `ω(G) = n^{o(1)}` and
`χ(G) ≥ n / α(G) ≥ n^{1 - o(1)}`. The argument does not use that `T` is a tree.
-/

@[expose] public section

open SimpleGraph Finset Filter

namespace ErdosHajnal

/-- Vertices of the same colour are pairwise nonadjacent, so `n ≤ α(G) c` if `G` has a colouring
with `c` colours. -/
private theorem card_le_of_colorable {n c : ℕ} {G : SimpleGraph (Fin n)} (h : G.Colorable c) :
    n ≤ G.indepNum * c := by
  classical
  obtain ⟨C⟩ := h
  have h1 : #(univ : Finset (Fin n)) ≤ G.indepNum * #(univ : Finset (Fin c)) :=
    card_le_mul_card_image_of_maps_to (f := C) (fun _ _ => mem_univ _) _ fun b _ =>
      IsIndepSet.card_le_indepNum fun x hx y hy _ hxy =>
        C.valid hxy ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  simpa using h1

/-- For `x ≥ 1` we have `f(x) ≤ C x^(deg f)`, where `C` is the sum of the absolute values of the
coefficients of `f`. -/
private theorem exists_eval_le (f : Polynomial ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≥ (1 : ℝ), f.eval x ≤ C * x ^ f.natDegree := by
  refine ⟨∑ i ∈ range (f.natDegree + 1), |f.coeff i|, sum_nonneg fun _ _ => abs_nonneg _,
    fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  exact pow_le_pow_right₀ hx (Nat.le_of_lt_succ (mem_range.1 hi))

/-- The bound `b = exp ((log n)^(99/100))` of Theorem 1.2 is `n^{o(1)}`: for all constants `C` and
`k` we have `C b^k < n` if `n` is large. -/
private theorem bound_lt (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (Real.log n ^ (99 / 100 : ℝ)) ^ k < n := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow {y : ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => Real.log n ^ y) atTop atTop :=
    (tendsto_rpow_atTop hy).comp hlog
  -- let `n` be so large that `(log n)^(1/100) ≥ k + 1` and `b > C`
  filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0,
    (hpow (y := 1 / 100) (by norm_num)).eventually_ge_atTop (k + 1 : ℝ),
    (Real.tendsto_exp_atTop.comp (hpow (y := 99 / 100) (by norm_num))).eventually_gt_atTop C]
    with n hn h0 hk hC
  calc
    C * Real.exp (Real.log n ^ (99 / 100 : ℝ)) ^ k
      < Real.exp (Real.log n ^ (99 / 100 : ℝ)) * Real.exp (Real.log n ^ (99 / 100 : ℝ)) ^ k :=
        mul_lt_mul_of_pos_right hC (by positivity)
    _ = Real.exp ((k + 1) * Real.log n ^ (99 / 100 : ℝ)) := by
        rw [← pow_succ', ← Real.exp_nat_mul, Nat.cast_succ]
    _ ≤ Real.exp (Real.log n ^ (1 / 100 : ℝ) * Real.log n ^ (99 / 100 : ℝ)) := by gcongr
    _ = n := by
        rw [← Real.rpow_add h0]
        norm_num [Real.exp_log (Nat.cast_pos.2 hn : (0 : ℝ) < n)]

universe u

/-- For every polynomial `f` there are `T`-free graphs `G` of arbitrarily large order with
`χ(G) > f(ω(G))`, if `T` admits a rotation. -/
theorem no_polynomial_bound {α : Type u} (T : SimpleGraph α) (h : AdmitsRotation T)
    (f : Polynomial ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), IsEmpty (T ↪g G) ∧
      ∃ χ : ℕ, G.chromaticNumber = χ ∧ f.eval (G.cliqueNum : ℝ) < χ := by
  obtain ⟨C, hC0, hC⟩ := exists_eval_le f
  filter_upwards [eventually_gt_atTop 0, theorem_1_2.{u}, bound_lt C (f.natDegree + 1)]
    with n hn ⟨G, hG, hT⟩ hb
  obtain ⟨χ, hχ⟩ := ENat.ne_top_iff_exists.1
    (chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩)
  refine ⟨G, hT α T h, χ, hχ.symm, ?_⟩
  have hb0 := Real.exp_pos (Real.log n ^ (99 / 100 : ℝ))
  generalize Real.exp (Real.log n ^ (99 / 100 : ℝ)) = b at hG hb hb0
  rw [Nat.cast_max, max_lt_iff] at hG
  obtain ⟨hω, hα⟩ := hG
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hω1 : (1 : ℝ) ≤ G.cliqueNum :=
    Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 G.cliqueNum_ne_zero_of_finite)
  by_contra! hf
  refine lt_irrefl (n : ℝ) ?_
  calc
    (n : ℝ) ≤ G.indepNum * χ := by
        exact_mod_cast card_le_of_colorable (chromaticNumber_le_iff_colorable.1 hχ.ge)
    _ ≤ G.indepNum * (C * G.cliqueNum ^ f.natDegree) := by
        gcongr
        exact hf.trans (hC _ hω1)
    _ ≤ b * (C * b ^ f.natDegree) := by gcongr
    _ = C * b ^ (f.natDegree + 1) := by ring
    _ < n := hb

end ErdosHajnal
