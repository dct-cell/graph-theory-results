module

public import ErdosHajnal.Classes

/-!
# A large common neighbourhood (Proposition 4.2)
-/

@[expose] public section

open Finset

namespace ErdosHajnal

section Fixing

variable {d m : ℕ}

theorem card_le_of_fixed (I : Finset (Fin d)) (U : Finset (Word d m))
    (h : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i) : #U ≤ m ^ (d - #I) := by
  let r : ↥U → ↥(Iᶜ) → Fin m := fun x i => x.1 i
  have hinj : Function.Injective r := by
    intro x y he
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ I
    · exact h x x.2 y y.2 i hi
    · exact congrFun he ⟨i, mem_compl.2 hi⟩
  have := Fintype.card_le_of_injective r hinj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin,
    Fintype.card_fin] at this

/-- Fix coordinates as long as some value occurs at a free coordinate on more than a fraction
`1 / b` of the current set. -/
theorem exists_fixed (W : Finset (Word d m)) (b : ℕ) :
    ∃ I : Finset (Fin d), ∃ W₀ ⊆ W, #W ≤ #W₀ * b ^ #I ∧
      (∀ x ∈ W₀, ∀ y ∈ W₀, ∀ j ∈ I, x j = y j) ∧
      ∀ j ∉ I, ∀ u, b * #(W₀.filter fun x => x j = u) ≤ #W₀ := by
  classical
  let good (I : Finset (Fin d)) := ∃ U ⊆ W, #W ≤ #U * b ^ #I ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i
  have h0 : (univ.filter good).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, W, Subset.rfl, by simp, by simp⟩⟩
  obtain ⟨I, hI, hmax⟩ := exists_max_image _ card h0
  obtain ⟨U, hU, hs, hf⟩ := (mem_filter.1 hI).2
  refine ⟨I, U, hU, hs, hf, fun j hj u => ?_⟩
  by_contra! hu
  have h1 : insert j I ∈ univ.filter good := by
    refine mem_filter.2 ⟨mem_univ _, U.filter fun x => x j = u, (filter_subset _ _).trans hU,
      hs.trans ?_, ?_⟩
    · rw [card_insert_of_notMem hj, pow_succ', ← mul_assoc, Nat.mul_comm _ b]
      exact Nat.mul_le_mul_right _ hu.le
    · intro x hx y hy i hi
      obtain ⟨hx, hxu⟩ := mem_filter.1 hx
      obtain ⟨hy, hyu⟩ := mem_filter.1 hy
      rcases mem_insert.1 hi with rfl | hi
      · exact hxu.trans hyu.symm
      · exact hf x hx y hy i hi
  have h2 := hmax _ h1
  rw [card_insert_of_notMem hj] at h2
  omega

/-- Choose one representative from each class. -/
theorem exists_representatives {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Finset α) (key : α → β) :
    ∃ R ⊆ s, #R ≤ Fintype.card β ∧ ∀ x ∈ s, ∃ r ∈ R, key r = key x := by
  have h : ∀ b ∈ s.image key, ∃ r ∈ s, key r = b := fun b hb => mem_image.1 hb
  choose g hg hkey using h
  refine ⟨(s.image key).attach.image fun b => g b.1 b.2, image_subset_iff.2 fun b _ => hg _ _,
    card_image_le.trans (card_attach.trans_le (card_le_univ _)), fun x hx => ?_⟩
  have hx' := mem_image_of_mem key hx
  exact ⟨_, mem_image_of_mem _ (mem_attach _ ⟨_, hx'⟩), hkey _ hx'⟩

end Fixing

variable {a : ℕ}

/-- At most `3a` coordinates are fixed. -/
theorem card_fixed_le (ha : 0 < a) {i w w₀ : ℕ} (hi : i ≤ dim a)
    (hw : len a ^ (dim a - 2 * a) ≤ w) (h1 : w ≤ w₀ * (B a ^ 4) ^ i)
    (h2 : w₀ ≤ len a ^ (dim a - i)) : i ≤ 3 * a := by
  have hd := le_dim a
  have h3 : len a ^ ((dim a - 2 * a) * (10 * a)) ≤ len a ^ ((dim a - i) * (10 * a) + i) := by
    calc
      _ = (len a ^ (dim a - 2 * a)) ^ (10 * a) := pow_mul _ _ _
      _ ≤ (len a ^ (dim a - i) * (B a ^ 4) ^ i) ^ (10 * a) :=
        Nat.pow_le_pow_left (hw.trans (h1.trans (Nat.mul_le_mul_right _ h2))) _
      _ = len a ^ ((dim a - i) * (10 * a)) * B a ^ (40 * a * i) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
      _ = _ := by rw [B_pow, ← pow_add]
  have h4 := (Nat.pow_le_pow_iff_right (two_le_len ha)).1 h3
  by_contra! hlarge
  rw [show dim a - 2 * a = dim a - i + (i - 2 * a) by omega, Nat.add_mul] at h4
  have h5 := Nat.mul_le_mul_left (i - 2 * a) (show 10 ≤ 10 * a by omega)
  omega

/-- **Proposition 4.2.** The set `V` plays no role in the proof, so `W` is any subset of
`[m]^d`. -/
theorem proposition_4_2 (ha : Large a) (c : Choice a) (W : Finset (Word (dim a) (len a)))
    (hW : len a ^ (dim a - 2 * a) ≤ #W)
    (hdeg : ∀ x ∈ W, len a ^ 11 * #(W.filter fun y => y ≠ x ∧ ¬ (G₀ a c.f).Adj x y) < #W) :
    ∃ I : Finset (Fin (dim a)), #I ≤ 3 * a ∧ ∃ W₀ ⊆ W, ∃ W₁ ⊆ W₀,
      #W ^ 2 ≤ len a * #W₀ ^ 2 ∧ 3 * #W₀ ≤ 4 * #W₁ ∧
      (∀ x ∈ W₀, ∀ y ∈ W₀, ∀ j ∈ I, x j = y j) ∧
      (∀ j ∉ I, ∀ u, B a ^ 4 * #(W₀.filter fun x => x j = u) ≤ #W₀) ∧
      ∀ x ∈ W₁, ∀ y ∈ W₁, #(agree x y \ I) = 9 → (G₀ a c.f).Adj x y := by
  classical
  have hm := len_pos a
  have hd := le_dim a
  have ha0 := ha.pos
  obtain ⟨I, W₀, hW₀, hsize, hfix, hfreq⟩ := exists_fixed W (B a ^ 4)
  have hI : #I ≤ 3 * a := card_fixed_le ha0 (by simpa using card_le_univ I) hW hsize
    (card_le_of_fixed I W₀ hfix)
  have hsqrt : #W ≤ 2 ^ (20 * a ^ 92) * #W₀ := by
    refine hsize.trans ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ ?_))
    calc
      (B a ^ 4) ^ #I ≤ (B a ^ 4) ^ (3 * a) := Nat.pow_le_pow_right (Nat.pow_pos (B_pos a)) hI
      _ = 2 ^ (12 * a ^ 92) := by unfold B; rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by norm_num))
  -- the representatives
  let 𝒥 := (Iᶜ).powersetCard 9
  let key (J : Finset (Fin (dim a))) (x : Word (dim a) (len a)) :
      (↥J → Fin (len a)) × Choice.Tuples (I ∪ J) := (fun j => x j, c.tuple (I ∪ J) x)
  choose R hRW hRcard hR using fun J => exists_representatives W₀ (key J)
  let W₁ := W₀.filter fun y => ∀ J ∈ 𝒥, ∀ r ∈ R J, (G₀ a c.f).Adj r y
  have hJ : ∀ J ∈ 𝒥, #(I ∪ J) = #I + 9 := by
    intro J hJ
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
    rw [card_union_of_disjoint (disjoint_left.2 fun i hi hi' => mem_compl.1 (h1 hi') hi), h2]
  have hloss : 4 * #(W₀ \ W₁) ≤ #W₀ := by
    have h11 : len a ^ 11 ≤ #W :=
      (Nat.pow_le_pow_right hm (by have := ha.le (n := 11); omega)).trans hW
    -- the vertices outside the neighbourhood of one representative
    have hone : ∀ J, ∀ r ∈ R J,
        len a ^ 11 * #(W₀.filter fun y => ¬ (G₀ a c.f).Adj r y) ≤ 2 * #W := by
      intro J r hr
      have h1 : W₀.filter (fun y => ¬ (G₀ a c.f).Adj r y) ⊆
          insert r (W.filter fun y => y ≠ r ∧ ¬ (G₀ a c.f).Adj r y) := by
        intro y hy
        obtain ⟨hy, hr⟩ := mem_filter.1 hy
        by_cases h : y = r
        · exact mem_insert.2 (Or.inl h)
        · exact mem_insert.2 (Or.inr (mem_filter.2 ⟨hW₀ hy, h, hr⟩))
      have h2 := Nat.mul_le_mul_left (len a ^ 11) ((card_le_card h1).trans (card_insert_le _ _))
      have h3 := hdeg r (hW₀ (hRW J hr))
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hsub : W₀ \ W₁ ⊆ 𝒥.biUnion fun J => (R J).biUnion fun r =>
        W₀.filter fun y => ¬ (G₀ a c.f).Adj r y := by
      intro y hy
      obtain ⟨hy, hy'⟩ := mem_sdiff.1 hy
      by_contra hcon
      refine hy' (mem_filter.2 ⟨hy, fun J hJ r hr => ?_⟩)
      by_contra hadj
      exact hcon (mem_biUnion.2 ⟨J, hJ, mem_biUnion.2 ⟨r, hr, mem_filter.2 ⟨hy, hadj⟩⟩⟩)
    have h𝒥 : #𝒥 ≤ dim a ^ 9 := by
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by simpa using card_le_univ Iᶜ) 9)
    have hRJ : ∀ J ∈ 𝒥, #(R J) ≤ len a ^ 9 * B a := by
      intro J hJ'
      refine (hRcard J).trans ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
        (mem_powersetCard.1 hJ').2]
      refine Nat.mul_le_mul_left _ (le_trans ?_ (Choice.card_tuples ha (S := I ∪ J) (by
        rw [hJ J hJ']; omega)).le)
      exact Nat.le_mul_of_pos_right _ (q_pos ha0)
    have h1 : len a ^ 11 * #(W₀ \ W₁) ≤ dim a ^ 9 * (len a ^ 9 * B a * (2 * #W)) := by
      calc
        _ ≤ len a ^ 11 * ∑ J ∈ 𝒥, ∑ r ∈ R J, #(W₀.filter fun y => ¬ (G₀ a c.f).Adj r y) := by
          refine Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_biUnion_le.trans ?_))
          exact sum_le_sum fun J _ => card_biUnion_le
        _ = ∑ J ∈ 𝒥, ∑ r ∈ R J, len a ^ 11 * #(W₀.filter fun y => ¬ (G₀ a c.f).Adj r y) := by
          simp_rw [mul_sum]
        _ ≤ ∑ J ∈ 𝒥, len a ^ 9 * B a * (2 * #W) := by
          refine sum_le_sum fun J hJ' => (sum_le_card_nsmul _ _ _ (hone J)).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hRJ J hJ')
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ h𝒥
    refine Nat.le_of_mul_le_mul_left (c := len a ^ 11) ?_ (Nat.pow_pos hm)
    calc
      len a ^ 11 * (4 * #(W₀ \ W₁)) = 4 * (len a ^ 11 * #(W₀ \ W₁)) := by ring
      _ ≤ 4 * (dim a ^ 9 * (len a ^ 9 * B a * (2 * (2 ^ (20 * a ^ 92) * #W₀)))) := by
        refine Nat.mul_le_mul_left _ (h1.trans ?_)
        gcongr
      _ = 8 * dim a ^ 9 * B a * 2 ^ (20 * a ^ 92) * (len a ^ 9 * #W₀) := by ring
      _ ≤ len a ^ 2 * (len a ^ 9 * #W₀) := Nat.mul_le_mul_right _ (loss_le ha)
      _ = _ := by ring
  refine ⟨I, hI, W₀, hW₀, W₁, filter_subset _ _, ?_, ?_, hfix, hfreq, ?_⟩
  · calc
      #W ^ 2 ≤ (2 ^ (20 * a ^ 92) * #W₀) ^ 2 := Nat.pow_le_pow_left hsqrt 2
      _ = _ := by rw [mul_pow, sqrt_len]
  · have : #(W₀ \ W₁) + #W₁ = #W₀ := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  · -- (c)
    intro x hx y hy h9
    by_contra hadj
    obtain ⟨hx, -⟩ := mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    have hne : x ≠ y := by
      rintro rfl
      have h1 : agree x x = univ := by ext j; simp
      have h2 : #(univ : Finset (Fin (dim a))) ≤ #(univ \ I) + #I := by
        rw [← card_sdiff_add_card_inter univ I]
        exact Nat.add_le_add_left (card_le_card inter_subset_right) _
      rw [card_univ, Fintype.card_fin, ← h1, h9] at h2
      have := ha.le (n := 9)
      omega
    obtain ⟨J, hJdef⟩ : ∃ J, J = agree x y \ I := ⟨_, rfl⟩
    obtain ⟨S, hSdef⟩ : ∃ S, S = agree x y := ⟨_, rfl⟩
    have hIS : I ⊆ S := fun i hi => hSdef ▸ mem_agree.2 (hfix x hx y hy i hi)
    have hSJ : I ∪ J = S := by rw [hJdef, ← hSdef]; exact union_sdiff_of_subset hIS
    have hJ𝒥 : J ∈ 𝒥 := mem_powersetCard.2
      ⟨fun i hi => mem_compl.2 (mem_sdiff.1 (hJdef ▸ hi)).2, by rw [hJdef, h9]⟩
    obtain ⟨r, hr, hkey⟩ := hR J x hx
    obtain ⟨⟨h1, h2⟩, h3, w, hw, h4⟩ := (not_adj_iff hne).1 hadj
    rw [← hSdef] at h1 h2 h3 h4
    -- `r` and `x` agree on `S` and have the same images
    have hrS : ∀ j ∈ S, r j = x j := by
      intro j hj
      by_cases hjI : j ∈ I
      · exact hfix r (hRW J hr) x hx j hjI
      · have hjJ : j ∈ J := hJdef ▸ mem_sdiff.2 ⟨hSdef ▸ hj, hjI⟩
        exact congrFun (congrArg Prod.fst hkey) ⟨j, hjJ⟩
    have himg : ∀ T ⊆ S, 9 ≤ #T → c.f.app T r = c.f.app T x := fun T hT h =>
      c.app_eq_of_tuple_eq (S := I ∪ J) (hSJ ▸ hT) h (hSJ ▸ h2) (congrArg Prod.snd hkey)
    have h5 : ∀ j ∉ S, (c.f.app S y j : Fin (dim a ^ 9) → ℤ) - c.f.app S r j = w := fun j hj => by
      rw [himg S Subset.rfl h1]; exact h4 j hj
    have hry : agree r y = S := by
      ext j
      refine ⟨fun hj => ?_, fun hj => mem_agree.2 ((hrS j hj).trans (mem_agree.1 (hSdef ▸ hj)))⟩
      by_contra hjS
      refine hw ((h5 j hjS).symm.trans ?_)
      simp only [Maps.app, mem_agree.1 hj, sub_self]
    refine (hy' J hJ𝒥 r hr).2 ⟨hry ▸ ⟨h1, h2⟩, ?_, w, hw, hry ▸ h5⟩
    rw [hry]
    exact fun T hT h => (himg T hT.1 h).trans (h3 T hT h)

end ErdosHajnal
