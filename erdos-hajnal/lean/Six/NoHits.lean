module

public import Six.NoHitsRealize
public import Six.MaskTower
public import Six.RootMasksFinal
public import Six.HitEntropy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Count the admissible labels witnessed by the common terminal masks. -/

@[expose] public section
namespace Six
open Finset

/-- Each legal label yields an affordable micro-pattern with one common hit.
A terminal mask witnesses positive remaining entropy at that hit. The possible
mask and target pairs are too few to accommodate all the labels. -/
theorem noHits {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] [Fintype α]
    {ε : ℝ} (p : Outer ε) (T : Tree Ω p.d p.R) (dec : Decoder Ω)
    {W W₀ X : Finset (Ω → α)} {F : Node Ω} {l : ℕ}
    {target : Pattern Ω → Pattern Ω → Node Ω}
    (hw : ∀ j < p.R, Control.Works (T.layer j) (T.layer (j+1)) (T.labels p.h)
      (2*p.c) (dec j))
    (hN : 1 < Fintype.card α) (hl : 0 < l)
    (hlog : Real.logb (Fintype.card α) l < 1 / (p.D:ℝ)^2)
    (hclean : CleanWords W W₀ (T.layer 0) F p.a p.B)
    (hsize : (Fintype.card α ^ p.B) ^ (p.d - 2*p.a) ≤ W.card)
    (hsub : X ⊆ W₀) (hX : X.Nonempty) (hloss : W₀.card ≤ Fintype.card α * X.card)
    (ht : ∀ P L, (P,L) ∈ affordablePairs T p.h p.B dec F → target P L ∈ T.pos p.h P \ L)
    (hb : HitBound l p.M p.s X (affordablePairs T p.h p.B dec F) target) :
    False := by
  have hcl : CleanWords W W₀ (T.layer 0) F p.a (wt p.d p.R 0) := by
    rwa [← p.B_eq]
  have hsz : (Fintype.card α ^ wt p.d p.R 0) ^ (p.d - 2*p.a) ≤ W.card := by
    rwa [← p.B_eq]
  obtain ⟨C,hC,hcard,first,hroot⟩ := CleanWords.rootMasks T hcl p.d_eq p.R_pos p.a_pos
    p.k_big hN hX hsub hsz hloss
  let I := kids (T.layer 0) F
  have hi : I.card ≤ 3*p.a := hcl.rows_card (T.layers 0 (Nat.zero_le _))
  obtain ⟨t,j,ht₀,htR,_,hj,he,hcount⟩ := p.pick_depth hi
  obtain ⟨last,htower⟩ := maskTower p.d_ge htR (p.enough_slots le_rfl) hw
    hroot.count hroot.good
  have hs : t*p.h ≤ p.s := by
    rw [p.s_eq]
    exact Nat.mul_le_mul_right _ htR
  have hD : num p.d t ≤ p.D := by
    rw [p.D_eq]
    exact Nat.pow_le_pow_right p.d_pos (Nat.pow_le_pow_right (by decide) htR)
  have hn : 0 < num p.d t := Nat.pow_pos p.d_pos
  have hlog' : Real.logb (Fintype.card α) l < 1/(num p.d t:ℝ)^2 :=
    hlog.trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left hD 2))
  have hwitness := HitLabels.realize p T hC hroot htower ht₀ htR hj he ht
  have hbound := hb.card_labels_le hX hN hl hs hlog' last (insert univ (T.layer t))
    htower.good (HitLabels.labels I C j) hwitness
  have hdisj : Disjoint I C := disjoint_left.mpr fun _ hi' hv => (mem_sdiff.mp (hC hv)).2 hi'
  rw [HitLabels.card_labels I C j hdisj,hcard] at hbound
  have htargets : (insert univ (T.layer t)).card ≤ p.D+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((T.layers t htR).count.trans_le hD) _)
  have hlast : last.card ≤ p.D^2 := htower.count.trans (Nat.pow_le_pow_left hD 2)
  apply hcount.not_ge
  calc
    _ ≤ _ := hbound
    _ ≤ p.D^2 * (p.D+1) * p.M :=
      Nat.mul_le_mul (Nat.mul_le_mul hlast htargets) (Nat.sub_le _ _)
    _ = _ := by ring

end Six

