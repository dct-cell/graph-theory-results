module

public import Six.AlphabetDefs
public import Six.AlphabetBounds
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# The alphabet limit

Every bound depending only on the tree and on the fixed grid dimension
is imposed before picking the tables. A single choice of tables therefore
satisfies the bounds for all depths.
-/

@[expose] public section

namespace Six

open Filter

variable {ε : ℝ} (p : Outer ε) (T : Tree (Fin p.D) p.d p.R)
    {e E r : ℕ}

/-- Finite version with a sufficient explicit lower bound on each
alphabet parameter, before taking the eventual limit. -/
theorem alphabet_at (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hcost : 3 * 2 ^ p.d * (p.D + 1) ^ 2 ≤ E)
    (hpos : ∀ P, (T.pos p.h P).card ≤ p.D + 1)
    (hr : 1 < r) (her : E < r) (hu : (3 * p.D) ^ (E * p.D) ≤ r)
    (hd : p.d ^ 2 ≤ r) (hlarge : hitLoss p.D ≤ r)
    (hcert : ((p.s + 1) * 2 ^ p.D) * 2 ^ (2 * 2 ^ (2 ^ p.D)) < r) :
    Nonempty (Alphabet p T e E r) := by
  have hEpos : 0 < E := hE.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) p.D_pos) he
  have hq : r ≤ r ^ E := Nat.le_self_pow hEpos.ne' _
  have hq1 : 1 < r ^ E := hr.trans_le hq
  have hmupos : 0 < p.μ := Nat.pow_pos p.D_pos
  have hN : Fintype.card (Fin (p.N (r ^ E))) = p.N (r ^ E) := Fintype.card_fin _
  have hqN : r ^ E ≤ Fintype.card (Fin (p.N (r ^ E))) := by
    rw [hN]
    exact Nat.le_self_pow hmupos.ne' _
  have hNm : Fintype.card (Fin (p.N (r ^ E))) ≤ p.rowSize E r :=
    Nat.le_self_pow p.B_pos.ne' _
  have hQ : Fintype.card (Geo.Grid E r) = r ^ E := Geo.grid_card E r
  have hcert' : ((p.s + 1) * 2 ^ p.D) * 2 ^ (2 * 2 ^ (2 ^ p.D)) <
      (r ^ (1000 * p.D * e)) ^ (p.D ^ 4) := by
    rw [← hE]
    exact hcert.trans_le ((hq.trans hqN).trans_eq hN)
  have hN' : Fintype.card (Fin (p.N (r ^ E))) = (r ^ (1000 * p.D * e)) ^ (p.D ^ 4) := by
    rw [← hE]
    exact hN
  have hQ' : Fintype.card (Geo.Grid E r) = r ^ (1000 * p.D * e) := by
    rw [← hE]
    exact hQ
  obtain ⟨f, hloc, hlist⟩ := uniformMaps_standard p.D_pos (Nat.zero_lt_of_lt hr)
    p.uniform_width hcert' (Fintype.card_fin p.D) hN' hQ' (T.pos p.h) hpos
  rw [← hE] at hlist
  refine ⟨{
    f := f
    locality := hloc
    lists := hlist
    hlog := ?_
    hl := Nat.pow_pos (Nat.zero_lt_of_lt hq1)
    hlarge := hlarge.trans (hq.trans hqN)
    he := he
    hE := hE
    hEpos := hEpos
    hr := hr
    hu := hu
    ht := ?_
    ht1 := Nat.one_lt_pow (Nat.mul_pos (Nat.mul_pos (by decide) p.D_pos) he).ne' hr
    hQ := hQ
    hN := hN
    hN1 := hq1.trans_le hqN
    hm := hd.trans (hq.trans (hqN.trans hNm))
    hm1 := hq1.trans_le (hqN.trans hNm)
    hm_eq := ?_
    hsize := ?_
    hbudget := (alphabet_distance_le hr her hcost).trans (hqN.trans hNm)
  }⟩
  · rw [hN]
    exact alphabet_logb_lt p.D_pos hq1
  · unfold Outer.markerSize
    rw [← Nat.pow_mul, hE]
    congr 1
    ring
  · unfold Outer.rowSize
    rw [hN]
    unfold Outer.N
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc E]
  · unfold Outer.rowSize
    rw [Fintype.card_fin p.D, ← Nat.pow_mul, Nat.mul_comm p.B p.d, ← p.D_mul]

/-- A uniform alphabet and all associated estimates exist for every
sufficiently large integral base. -/
theorem alphabet_eventually (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hcost : 3 * 2 ^ p.d * (p.D + 1) ^ 2 ≤ E)
    (hpos : ∀ P, (T.pos p.h P).card ≤ p.D + 1) :
    ∀ᶠ r : ℕ in atTop, Nonempty (Alphabet p T e E r) := by
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop E,
    eventually_ge_atTop ((3 * p.D) ^ (E * p.D)), eventually_ge_atTop (p.d ^ 2),
    eventually_ge_atTop (hitLoss p.D),
    eventually_gt_atTop (((p.s + 1) * 2 ^ p.D) * 2 ^ (2 * 2 ^ (2 ^ p.D)))]
      with r hr her hu hd hlarge hcert
  exact alphabet_at p T he hE hcost hpos hr her hu hd hlarge hcert

end Six
