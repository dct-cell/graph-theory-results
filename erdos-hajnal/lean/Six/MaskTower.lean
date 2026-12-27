module

public import Six.MaskTowerStep
public import Six.MaskTowerTrace
public import Six.MaskTowerVolume
public import Six.MaskStep
import Mathlib.Tactic.Positivity

/-!
# Simultaneous refinement of a family of masks

At each depth only one update is made to the full family. The choice of a
subfamily is made separately for each initial request. At the last depth this
gives one micro-pattern for every admissible request, with a witness in the
same global family for each position not covered.
-/

@[expose] public section
namespace Six
open Finset

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {d R h t c : ℕ}
    {T : Tree Ω d R} {f : Rank Ω} {dec : Decoder Ω}
    {initial masks : Pattern Ω} {labels : Finset (Pattern Ω)}

namespace MaskTower

/-- Strengthened induction statement. The reserve D/n shrinks at each step.
The target label is fixed by the rows, independently of the current depth. -/
structure Stage (T : Tree Ω d R) (f : Rank Ω) (labels : Finset (Pattern Ω))
    (dec : Decoder Ω) (initial masks : Pattern Ω) (t : ℕ) : Prop where
  count : masks.card ≤ (num d t)^2
  good : ∀ Z ∈ masks, Good f (T.layer t) (1 / (num d t : ℝ)^2) Z
  survives : initial.Nonempty → masks.Nonempty
  subfamily : ∀ (A P : Pattern Ω), A ⊆ initial → A.Nonempty →
    kids (T.layer 0) (maskInter A) = P → P ∈ labels →
    ∃ B ⊆ masks, B.Nonempty ∧ kids (T.layer 0) (maskInter B) = P ∧
      T.Reads dec P t (maskInter B) ∧
      ((maskInter B \ maskInter A).card : ℝ) +
        Fintype.card Ω / (num d t : ℝ) ≤ wt d R 0

theorem num_zero (d : ℕ) : num d 0 = d := by simp [num]

theorem num_next (d t : ℕ) : num d (t+1) = (num d t)^20 := by
  unfold num
  rw [Nat.pow_succ, Nat.pow_mul]

theorem num_ge (hd : 100 ≤ d) (t : ℕ) : d ≤ num d t := by
  have hd' : 0 < d := by omega
  have hq : 1 ≤ 20 ^ t := Nat.pow_pos (by decide)
  exact (Nat.pow_one d).symm.trans_le (Nat.pow_le_pow_right hd' hq)

theorem start (hd : 100 ≤ d)
    (hcnt : initial.card ≤ d^2)
    (hgood : ∀ Z ∈ initial, Good f (T.layer 0) (1 / (d:ℝ)^2) Z) :
    Stage T f labels dec initial initial 0 := by
  refine ⟨by rwa [num_zero],by rwa [num_zero],id,?_⟩
  intro A P ha hne hr _
  refine ⟨A,ha,hne,hr,?_,?_⟩
  · exact fun _ hl => (Nat.not_lt_zero _ hl).elim
  · have hp : (0:ℝ) < num d 0 := by
      rw [num_zero]
      exact_mod_cast (show 0 < d by omega)
    rw [Finset.sdiff_self, card_empty, Nat.cast_zero, zero_add, (T.layers 0 (Nat.zero_le R)).size,
      Nat.cast_mul]
    exact (mul_div_cancel_left₀ _ hp.ne').le

theorem advance (prev : Stage T f labels dec initial masks t)
    (hd : 100 ≤ d) (ht : t < R)
    (m : MaskUpdate f (T.layer t) (T.layer (t+1)) masks (num d t) c)
    (hw : Control.Works (T.layer t) (T.layer (t+1)) labels c (dec t)) :
    Stage T f labels dec initial m.fresh (t+1) := by
  have hn := hd.trans (num_ge hd t)
  have lc := T.layers (t+1) ht
  rw [num_next] at lc
  refine ⟨by rw [num_next]; exact m.count,by rw [num_next]; exact m.fresh_good,?_,?_⟩
  · intro h
    obtain ⟨Z,hZ⟩ := prev.survives h
    exact ⟨_,m.star_mem Z hZ⟩
  · intro A P ha hne hr hP
    obtain ⟨B,hB,hb,hrow,hread,hvol⟩ := prev.subfamily A P ha hne hr hP
    obtain ⟨E,hE,he,hstar,hkeeps,hquery⟩ := step m (T.layers t ht.le) lc hw hP hB hb
    refine ⟨E,hE,he,(rows_same ht.le hkeeps).trans hrow,
      reads_next ht hkeeps hread hquery,?_⟩
    rw [num_next]
    exact (growth (maskInter A) m hn prev.count hB hstar).trans hvol

theorem stages (hd : 100 ≤ d) (ht : t ≤ R)
    (hc : 8 * c ≤ d^5)
    (hw : ∀ j < R, Control.Works (T.layer j) (T.layer (j+1)) labels c (dec j))
    (hcnt : initial.card ≤ d^2)
    (hgood : ∀ Z ∈ initial, Good f (T.layer 0) (1 / (d:ℝ)^2) Z) :
    ∃ masks, Stage T f labels dec initial masks t := by
  induction t with
  | zero => exact ⟨_,start hd hcnt hgood⟩
  | succ t ih =>
    obtain ⟨masks,prev⟩ := ih (Nat.le_trans (Nat.le_succ _) ht)
    have hn := hd.trans (num_ge hd t)
    have hc' := hc.trans (Nat.pow_le_pow_left (num_ge hd t) 5)
    have lc := T.layers (t+1) ht
    rw [num_next] at lc
    obtain ⟨m⟩ := updateMasks f hn hc' (T.layers t (Nat.le_of_succ_le ht)) lc
      (T.splits t ht) prev.count prev.good
    exact ⟨m.fresh,advance prev hd ht m (hw t ht)⟩

theorem finish (prev : Stage T f (T.labels h) dec initial masks t)
    (ht : t ≤ R) : MaskTower T f h t dec initial masks := by
  classical
  refine ⟨prev.count,prev.good,?_⟩
  intro A P ha hne hr hp he hn
  have hP : P ∈ T.labels h := mem_filter.mpr ⟨mem_powerset.mpr hp.1,hp⟩
  obtain ⟨B,hB,_,hrow,hread,hvol⟩ := prev.subfamily A P ha hne hr hP
  have hc : ((maskInter B \ maskInter A).card : ℝ) ≤ wt d R 0 :=
    (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ Fintype.card Ω / (num d t : ℝ))).trans hvol
  exact finalize ht hp he hn hB hrow hread (by exact_mod_cast hc)

end MaskTower

/-- One final family handles all requests. Here c is the total number of
control children per parent, twice the split parameter of Control.budget. -/
theorem maskTower (hd : 100 ≤ d) (ht : t ≤ R)
    (hc : 8 * c ≤ d^5)
    (hw : ∀ j < R, Control.Works (T.layer j) (T.layer (j+1)) (T.labels h) c (dec j))
    (hcnt : initial.card ≤ d^2)
    (hgood : ∀ Z ∈ initial, Good f (T.layer 0) (1 / (d:ℝ)^2) Z) :
    ∃ final, MaskTower T f h t dec initial final := by
  obtain ⟨masks,m⟩ := MaskTower.stages hd ht hc hw hcnt hgood
  exact ⟨masks,MaskTower.finish m ht⟩

/-- A nonempty initial family has a nonempty final family. -/
theorem maskTower_nonempty (hd : 100 ≤ d) (ht : t ≤ R)
    (hc : 8 * c ≤ d^5)
    (hw : ∀ j < R, Control.Works (T.layer j) (T.layer (j+1)) (T.labels h) c (dec j))
    (hne : initial.Nonempty) (hcnt : initial.card ≤ d^2)
    (hgood : ∀ Z ∈ initial, Good f (T.layer 0) (1 / (d:ℝ)^2) Z) :
    ∃ final, final.Nonempty ∧ MaskTower T f h t dec initial final := by
  obtain ⟨masks,m⟩ := MaskTower.stages hd ht hc hw hcnt hgood
  exact ⟨masks,m.survives hne,MaskTower.finish m ht⟩

/-- The decoder can be chosen once, independently of all later ranks and
initial masks. The parameter c here is the half-size in Control.budget. -/
theorem Tree.exists_maskTower (T : Tree Ω d R) {D : ℕ}
    (hd : 100 ≤ d) (hc : 8 * (2*c) ≤ d^5) (hΩ : Fintype.card Ω ≤ D)
    (hL : (T.labels h).Nonempty) (hbig : Control.budget D c (T.labels h).card < 2^c) :
    ∃ dec : Decoder Ω, ∀ (f : Rank Ω) (t : ℕ), t ≤ R → ∀ initial : Pattern Ω,
      initial.card ≤ d^2 → (∀ Z ∈ initial, Good f (T.layer 0) (1 / (d:ℝ)^2) Z) →
      ∃ final, MaskTower T f h t dec initial final := by
  obtain ⟨dec,hw⟩ := T.exists_control_decoder (T.labels h) hΩ hL hbig
  exact ⟨dec,fun _ _ ht _ hcnt hgood => maskTower hd ht hc hw hcnt hgood⟩

end Six
