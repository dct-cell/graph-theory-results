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

/-- The degree estimate, for a subset `W` of `[m]^d`. -/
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
  have ha0 := ha.pos
  have hd := le_dim a
  obtain ⟨I, hI, W₀, hW₀, W₁, hW₁, hsize, h34, hfix, hfreq, hadj⟩ :=
    proposition_4_1 ha c W hW hdeg
  have hR : #Iᶜ = dim a - #I := by rw [card_compl, Fintype.card_fin]
  -- the disjoint sets `A₁, …, A_t`
  obtain ⟨𝒜, h𝒜t, hdisj, h𝒜⟩ := TwoOrders.exists_blocks Iᶜ (k := a ^ 6) (Nat.pow_pos ha0)
    (100 * a ^ 2) (by
      have h1 : a ^ 6 * (100 * a ^ 2) + 100 * a ^ 8 = dim a := by unfold dim; ring
      have h2 : a ≤ a ^ 8 := Nat.le_self_pow (by norm_num) a
      omega)
  -- Lemma 4.3 for `U = W₁`
  have hU : ∀ A ∈ 𝒜, Admissible c I A W₁ := by
    refine fun A hA => ⟨fun x hx y hy => hfix x (hW₁ hx) y (hW₁ hy), fun x hx y hy J hJA hJ he => ?_⟩
    refine hadj x hx y hy ?_
    have h1 : Disjoint J I := disjoint_left.2 fun i hi => mem_compl.1 ((h𝒜 A hA).1 (hJA hi))
    rw [he, union_sdiff_left, sdiff_eq_self_of_disjoint h1, hJ]
  have hσ : ∀ A, ∃ σ : Word (dim a) (len a) → Fin (dim a), A ∈ 𝒜 → (∀ x ∈ W₁, σ x ∉ I) ∧
      ∀ j, ∀ z : Word (dim a) (len a),
        #((W₁.filter fun x => σ x = j ∧ ∀ i ∈ A.erase j, x i = z i).image fun x => x j) < B a := by
    intro A
    by_cases hA : A ∈ 𝒜
    · obtain ⟨σ, hσ⟩ := hc I A
        (disjoint_left.2 fun i hi hi' => mem_compl.1 ((h𝒜 A hA).1 hi') hi) hI (h𝒜 A hA).2 W₁ (hU A hA)
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ => ⟨0, dim_pos ha0⟩, fun h => absurd h hA⟩
  choose σ hσ using hσ
  let H : TwoOrders.Lists (Fin (dim a)) (Fin (len a)) := fun A j z =>
    (W₁.filter fun x => σ A x = j ∧ TwoOrders.view (A.erase j) x = z).image fun x => x j
  have hH : ∀ A ∈ 𝒜, ∀ j ∈ Iᶜ, ∀ z, #(H A j z) ≤ B a := by
    intro A hA j _ z
    rcases (H A j z).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · rw [h]; exact Nat.zero_le _
    obtain ⟨y, hy, -⟩ := mem_image.1 hb
    obtain ⟨-, -, hyz⟩ := mem_filter.1 hy
    refine le_trans (card_le_card (image_subset_image fun x hx => ?_)) ((hσ A hA).2 j y).le
    obtain ⟨hxW, hxj, hxz⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hxW, hxj, TwoOrders.view_eq.1 (hxz.trans hyz.symm)⟩
  have hinj : Set.InjOn (TwoOrders.view (α := Fin (len a)) Iᶜ) (W₀ : Set (Word (dim a) (len a))) := by
    intro x hx y hy he
    refine funext fun i => ?_
    by_cases hi : i ∈ I
    · exact hfix x hx y hy i hi
    · exact TwoOrders.view_eq.1 he i (mem_compl.2 hi)
  have hfew := TwoOrders.few_hits_blocks H (W := W₀) (U := W₁) (R := Iᶜ) (𝒜 := 𝒜) (c := B a ^ 2)
    (B := B a) (D := B a ^ 4) hinj hdisj (fun A hA => (h𝒜 A hA).1)
    (fun j hj u => hfreq j (mem_compl.1 hj) u) hH
    (by rw [Fintype.card_fin]; exact B_cube_le ha0)
    (by rw [h𝒜t]; exact exceptional_le ha (by omega)) (Nat.pow_pos (B_pos a))
    (by rw [h𝒜t, Fintype.card_fin]; exact final_lt ha (by omega) hW hsize) hW₁
    (fun x hx A hA => ⟨σ A x, mem_compl.2 ((hσ A hA).1 x hx),
      mem_image.2 ⟨x, mem_filter.2 ⟨hx, rfl, rfl⟩, rfl⟩⟩)
  omega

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
