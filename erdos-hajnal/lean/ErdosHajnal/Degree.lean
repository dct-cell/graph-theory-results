module

public import ErdosHajnal.Neighbourhood
public import ErdosHajnal.Restriction
public import ErdosHajnal.TwoOrders

/-!
# The degree estimate for `G₁` (Section 4.4 and Proposition 3.3)
-/

@[expose] public section

open Finset

namespace ErdosHajnal

variable {a : ℕ}

/-- The degree estimate for a subset `W` of `[m]^d`, if the maps satisfy the conclusion `hc` of
Lemma 4.3. -/
theorem degree_estimate (ha : Large a) {c : Choice a}
    (hc : ∀ I A : Finset (Fin (dim a)), Disjoint I A → #I ≤ 3 * a → #A = a ^ 6 →
      ∀ U : Finset (Word (dim a) (len a)), Admissible c I A U →
      ∃ σ : Word (dim a) (len a) → Fin (dim a), (∀ x ∈ U, σ x ∉ I) ∧
        ∀ j, ∀ z : Word (dim a) (len a),
          #((U.filter fun x => σ x = j ∧ ∀ i ∈ A.erase j, x i = z i).image fun x => x j) < B a)
    (W : Finset (Word (dim a) (len a))) (hW : len a ^ (dim a - 2 * a) ≤ #W) :
    ∃ x ∈ W, #W ≤ len a ^ 11 * #(W.filter fun y => y ≠ x ∧ ¬ (G₀ a c.f).Adj x y) := by
  classical
  by_contra! hdeg
  obtain ⟨I, hI, W₀, -, W₁, hW₁, hsize, h34, hfix, hfreq, hadj⟩ :=
    proposition_4_1 ha c W hW hdeg
  -- the disjoint sets `A₁, …, A_t`
  obtain ⟨A, hdisj, hA⟩ := TwoOrders.exists_blocks (t := 100 * a ^ 2) (k := a ^ 6) I (by
    have h1 : 100 * a ^ 2 * a ^ 6 + 100 * a ^ 8 = dim a := by unfold dim; ring
    have h2 : a ≤ a ^ 8 := Nat.le_self_pow (by norm_num) a
    omega)
  -- Lemma 4.3 for `U = W₁`
  have hU : ∀ i, Admissible c I (A i) W₁ := by
    refine fun i => ⟨fun x hx y hy => hfix x (hW₁ hx) y (hW₁ hy), fun x hx y hy J hJA hJ he => ?_⟩
    refine hadj x hx y hy ?_
    rw [he, union_sdiff_left, sdiff_eq_self_of_disjoint ((hA i).1.symm.mono_left hJA), hJ]
  choose σ hσI hσ using fun i => hc I (A i) (hA i).1 hI (hA i).2 W₁ (hU i)
  exact (TwoOrders.card_sq_le hdisj hσI hσ hfreq hW₁ h34 (B_pos a) (B_cube_le ha.pos)
    (exceptional_le ha)).not_gt (final_lt ha hW hsize)

/-- **Proposition 3.3.** -/
theorem proposition_3_3 (ha : Large a) :
    ∃ (e : ℕ) (Q : Finset (Fin e → ℤ)) (f : Maps (dim a) (len a) Q),
      Q.Nonempty ∧ #Q ^ (3 * a + 1) < len a ∧
      ∀ V, IsLargest a f V → len a ^ (dim a - 1) ≤ #V ∧
        ∀ W : Finset ↥V, len a ^ (dim a - 2 * a) ≤ #W →
          ∃ x ∈ W, #W ≤ len a ^ 11 * #{y ∈ W | y ≠ x ∧ ¬ (G₁ a f V).Adj x y} := by
  classical
  obtain ⟨c, hc⟩ := lemma_4_3 ha
  refine ⟨_, box a, c.f, box_nonempty ha.pos, by rw [card_box]; exact q_pow_lt ha, fun V hV =>
    ⟨c.card_largest ha hV, fun W hW => ?_⟩⟩
  obtain ⟨x, hx, h⟩ := degree_estimate ha hc (W.map (Function.Embedding.subtype _))
    (by rwa [card_map])
  obtain ⟨x, hxW, rfl⟩ := mem_map.1 hx
  refine ⟨x, hxW, ?_⟩
  rw [card_map] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rw [filter_map, card_map]
  refine card_le_card fun y hy => ?_
  obtain ⟨hy, h1, h2⟩ := mem_filter.1 hy
  exact mem_filter.2 ⟨hy, fun e => h1 (congrArg _ e), h2⟩

end ErdosHajnal
