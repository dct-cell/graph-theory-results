module

public import Six.MaskStepPick
public import Six.MaskStepDefs

@[expose] public section
open Finset

namespace Six.MaskStep

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
  {P C : Pattern Ω} {n w W : ℕ}

lemma grow_cost (hn : 100 ≤ n) (lc : Layer C (n^20) w)
    (Y : Pattern Ω) (hy : Y ⊆ C) (hys : Y.card ≤ 2*n^8) :
    ((cover Y).card : ℝ) + 2 * (1 / ((n^20 : ℕ) : ℝ)^2) * Fintype.card Ω ≤
      3 / (n:ℝ)^12 * Fintype.card Ω := by
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hw : (0:ℝ) < w := by exact_mod_cast lc.pos
  have hyc : (Y.card:ℝ) ≤ 2 * (n:ℝ)^8 := by exact_mod_cast hys
  have hpow : 2 ≤ (n:ℝ)^28 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hn' 28
    linarith
  rw [cover, sample_card lc Y hy, lc.size]
  push_cast
  calc
    _ ≤ 2 * (n:ℝ)^8 * w + 2 * (1 / ((n:ℝ)^20)^2) * ((n:ℝ)^20 * w) :=
      add_le_add (mul_le_mul_of_nonneg_right hyc hw.le) le_rfl
    _ ≤ _ := by field_simp; linarith

lemma omit_cost (hn : 100 ≤ n) (lc : Layer C (n^20) w) :
    2 * (1 / ((n^20 : ℕ) : ℝ)^2) * Fintype.card Ω < (w:ℝ) / (4 * (n:ℝ)^4) := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hw : (0:ℝ) < w := by exact_mod_cast lc.pos
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hn' 16
  rw [lc.size]
  push_cast
  field_simp
  linarith

lemma make_lift {f : Rank Ω} (hn : 100 ≤ n) (lp : Layer P n W) (lc : Layer C (n^20) w)
    {Z T L : Node Ω} (hz : Good f P (1 / (n:ℝ)^2) Z)
    (Y : Pattern Ω) (hy : Y ⊆ C) (hys : Y.card ≤ 2*n^8) (hl : L ⊆ cover Y)
    (ht : Z ∪ L ⊆ T) (hg : Good f C (1 / ((n^20 : ℕ) : ℝ)^2) T)
    (hf : f.cond T (Z ∪ L) ≤ 2 * (1 / ((n^20 : ℕ) : ℝ)^2) * Fintype.card Ω) :
    MaskLift f P C n Z T := by
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hw : (0:ℝ) < W := by exact_mod_cast lp.pos
  have hsub : Z ⊆ T := subset_union_left.trans ht
  have hcost : f.cond T Z ≤ 3 / (n:ℝ)^12 * Fintype.card Ω := by
    calc
      _ ≤ f.cond (L ∪ T) Z := f.cond_mono subset_union_right _
      _ = f.cond L Z + f.cond T (Z ∪ L) := f.chain L T Z
      _ ≤ ((cover Y).card : ℝ) + 2 * (1 / ((n^20 : ℕ) : ℝ)^2) * Fintype.card Ω :=
        add_le_add ((f.cond_mono hl Z).trans (f.cond_le_card _ _)) hf
      _ ≤ _ := grow_cost hn lc Y hy hys
  have hadded : ((T \ Z).card : ℝ) ≤ 3 / (n:ℝ)^10 * Fintype.card Ω := by
    have ht' := (hz.lower T).trans hcost
    field_simp at ht' ⊢
    exact ht'
  refine ⟨hsub,hg,hcost,hadded,?_⟩
  intro u hu
  refine ⟨fun hu' => ?_,fun h => h.trans hsub⟩
  by_contra h
  have hle := hz.gap u hu h
  rw [lp.width u hu] at hle
  have hc : ((u \ Z).card : ℝ) ≤ ((T \ Z).card : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff hu' (Subset.refl Z))
  have hlt : 3 / (n:ℝ)^10 * Fintype.card Ω < 1 / (n:ℝ)^2 * W := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hn' 7
    rw [lp.size]
    push_cast
    field_simp
    linarith
  exact (not_le_of_gt hlt) (hle.trans (hc.trans hadded))

omit [Fintype Ω] in
lemma next_card {M Y : Pattern Ω} (star : Node Ω → Node Ω) (discard : Node Ω → Node Ω → Node Ω)
    (hn : 100 ≤ n) (hm : M.card ≤ n^2) (hy : Y.card ≤ n^20) :
    (M.biUnion fun Z => insert (star Z) (Y.image (discard Z))).card ≤ (n^20)^2 := by
  have hp : 0 < n := by omega
  have hp' : 1 ≤ n^20 := pow_pos hp 20
  have ht : 2 ≤ n^18 := by
    have h := Nat.pow_le_pow_left hn 18
    exact le_trans (by decide : 2 ≤ 100^18) h
  calc
    _ ≤ ∑ Z ∈ M, (insert (star Z) (Y.image (discard Z))).card := card_biUnion_le
    _ ≤ ∑ _Z ∈ M, (n^20 + 1) := by
      refine sum_le_sum fun Z _ => ?_
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hy) _)
    _ = M.card * (n^20+1) := by rw [sum_const, smul_eq_mul]
    _ ≤ n^2 * (2 * n^20) := Nat.mul_le_mul hm (by omega)
    _ ≤ n^2 * (n^18 * n^20) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = _ := by ring

end Six.MaskStep

