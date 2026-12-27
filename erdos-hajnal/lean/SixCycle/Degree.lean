module

public import Mathlib.Data.Finset.Powerset
public import SixCycle.Deletion
public import SixCycle.Families
public import SixCycle.Hits
public import SixCycle.Parameters
public import SixCycle.Rows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A vertex of large degree

Let `m = |α| ^ B` be the number of possible restrictions of a word to a row. The main result of this
file, `GraphData.exists_large_degree`, says that every set `W` of at least `m ^ (d - 2 * a)` words
contains a word that is adjacent to at least `|W| / m ^ (3 * h)` words in `W`.

Suppose that this is false. We fix the letters in a set `F` of few positions such that the remaining
words are spread out. By `GraphData.exists_common_hits` we can delete some of these words such that
the following holds: for every admissible pair `(P, L)` for which `L` adds only few positions to `F`
there is a block `u` that is not in `L`, such that for all remaining words `x` the value
`f_{P,u}(x)` lies in its list.

Now we use closed sets for the entropy of the remaining words. Let `I` be the set of the rows that
are contained in `F`. The first family of closed sets gives a set `C` of `k` rows such that for
every small set `J ⊆ C` the intersection of some of these closed sets contains exactly the rows in
`P = I ∪ J`. We choose `|J|` such that `|P|` is a multiple of `h`. Then the final family gives an
admissible pair `(P, L)` as above, and for every block `u` that is not in `L` it has a member `Z`
that contains all blocks in `L`, but not `u`.

There are many sets `J`, but only few blocks `u` and closed sets `Z`. So the same `u` and `Z` occur
for many sets `P`. By the property of the random maps `f_{P,u}` the letters on `Z` then leave only
few possibilities for the letters on `u`. This is impossible, since `Z` is closed and does not
contain `u`.
-/

@[expose] public section

open Finset

namespace SixCycle

variable {Ω : Type} [DecidableEq Ω]

/-! ### Adding rows -/

/-- The sets of rows that consist of `I` and of `j` rows in `C`. -/
def addRows (I C : Family Ω) (j : ℕ) : Finset (Family Ω) :=
  (C.powersetCard j).image (I ∪ ·)

theorem card_addRows {I C : Family Ω} (h : Disjoint I C) (j : ℕ) :
    #(addRows I C j) = (#C).choose j := by
  rw [addRows, card_image_of_injOn, card_powersetCard]
  intro J hJ J' hJ' he
  have hd {J : Family Ω} (hJ : J ∈ C.powersetCard j) : Disjoint I J :=
    h.mono_right (mem_powersetCard.mp hJ).1
  rw [← union_sdiff_cancel_left (hd hJ), ← union_sdiff_cancel_left (hd hJ')]
  exact congrArg (· \ I) he

variable [Fintype Ω] {ε : ℝ} (p : Params ε)

/-- The blocks of level `0` are `d` rows with `B` positions each. -/
theorem equalParts_rows (T : Partitions Ω p.d p.R) : EqualParts (T.blocks 0) p.d p.B := by
  have h := T.equal 0 (Nat.zero_le _)
  rwa [← p.B_eq, numBlocks, Nat.pow_zero, Nat.pow_one] at h

variable {T : Partitions Ω p.d p.R} {t : ℕ}

/-- Let `I` and `J` be disjoint sets of rows with `t * h` rows in total, where `1 ≤ t ≤ R`. Then
`I ∪ J` is a possible set of rows on which two adjacent words agree, and it does not contain all
rows. -/
theorem isRowSet_union {I J : Family Ω} (hI : I ⊆ T.blocks 0) (hJ : J ⊆ T.blocks 0 \ I)
    (ht₀ : 1 ≤ t) (ht : t ≤ p.R) (hcard : #I + #J = t * p.h) :
    #(I ∪ J) = t * p.h ∧ levelOf p.h (I ∪ J) = t ∧ T.IsRowSet p.h (I ∪ J) ∧
      I ∪ J ≠ T.blocks 0 := by
  have h : #(I ∪ J) = t * p.h := by
    rw [card_union_of_disjoint (disjoint_of_subset_right hJ disjoint_sdiff), hcard]
  have hlevel : levelOf p.h (I ∪ J) = t := by rw [levelOf, h, Nat.mul_div_cancel _ p.h_pos]
  refine ⟨h, hlevel, ⟨union_subset hI (hJ.trans sdiff_subset), ?_, ?_, ?_⟩, fun hall => ?_⟩
  · rwa [hlevel]
  · rwa [hlevel]
  · rwa [hlevel]
  · have hlt : t * p.h < p.d := (Nat.mul_le_mul_right _ ht).trans_lt (p.s_eq ▸ p.s_small)
    rw [← h, hall, (equalParts_rows p T).count] at hlt
    exact hlt.false

/-! ### The contradiction -/

variable {f : Rank Ω} {F : Finset Ω} {C first last : Family Ω} {dec : Decoder Ω} {j : ℕ}
  {target : Family Ω → Family Ω → Finset Ω}

/-- Suppose that for every pair `(P, L)` in `smallLabels` we have chosen a set `target P L` that is
not in `L` and is either a block of the level of `P` or the set of all positions. Let `I` be the set
of the rows that are contained in `F`, and let `P` consist of `I` and of `j` rows in `C`, where
`|P| = t * h`. Then there is a set `L` such that `(P, L)` belongs to `smallLabels` and some closed
set in the final family contains all blocks in `L`, but does not contain `target P L`. -/
theorem exists_label_of_mem_addRows (hC : C ⊆ T.blocks 0 \ inside (T.blocks 0) F)
    (hfirst : FirstFamily f (T.blocks 0) F C first p.d p.k p.B)
    (hlast : FinalFamily T f p.h t dec first last) (ht₀ : 1 ≤ t) (ht : t ≤ p.R)
    (hj : j < 2 * p.h) (hcard : #(inside (T.blocks 0) F) + j = t * p.h)
    (htarget : ∀ P L, (P, L) ∈ smallLabels T p.h p.B dec F → target P L ∈ T.indices p.h P \ L)
    {P : Family Ω} (hP : P ∈ addRows (inside (T.blocks 0) F) C j) :
    #P = t * p.h ∧ ∃ L, (P, L) ∈ smallLabels T p.h p.B dec F ∧
      target P L ∈ insert univ (T.blocks t) ∧ ∃ Z ∈ last, cover L ⊆ Z ∧ ¬ target P L ⊆ Z := by
  obtain ⟨J, hJ, rfl⟩ := mem_image.mp hP
  obtain ⟨hJC, rfl⟩ := mem_powersetCard.mp hJ
  have hI : inside (T.blocks 0) F ⊆ T.blocks 0 := filter_subset _ _
  obtain ⟨hcardP, hlevel, hset, hne⟩ := isRowSet_union p hI (hJC.trans hC) ht₀ ht hcard
  obtain ⟨S, hS, hSne, hrows, hsmall⟩ :=
    hfirst.realize J hJC (by have := p.h_small; omega)
  obtain ⟨L, hadm, hL, hZ⟩ := hlast.realize S _ hS hSne hrows hset hlevel hne
  have hPL : (inside (T.blocks 0) F ∪ J, L) ∈ smallLabels T p.h p.B dec F := by
    refine mem_smallLabels.mpr ⟨hadm, ?_⟩
    rw [← p.B_eq] at hL
    calc
      #(cover L \ F) ≤ #(cover L \ common S) + #(common S \ F) :=
        (card_le_card (sdiff_triangle _ _ _)).trans (card_union_le _ _)
      _ ≤ p.B + (#J + 1) * p.B := Nat.add_le_add hL hsmall
      _ = (#J + 2) * p.B := by ring
      _ ≤ (2 * p.h + 1) * p.B := Nat.mul_le_mul_right _ (by omega)
  have h := htarget _ L hPL
  refine ⟨hcardP, L, hPL, ?_, hZ _ h⟩
  have h₁ := (mem_sdiff.mp h).1
  rwa [Partitions.indices, hlevel] at h₁

variable {α : Type} [DecidableEq α] [Fintype α]

/-- Let `W₀` be a set of words that agree on `F` and are spread out on the other positions, let `X`
be a subset of at least `|W₀| / |α|` words, and for every pair `(P, L)` in `smallLabels` choose a
set `target P L` as above. Then `HitBound` does not hold. Indeed, the number of sets `P` in
`addRows` is more than `M` times the number of pairs of a closed set in the final family and a
possible set `target P L`. -/
theorem not_hitBound (T : Partitions Ω p.d p.R) (dec : Decoder Ω) {W W₀ X : Finset (Ω → α)} {l : ℕ}
    (hw : ∀ j < p.R, OmitData.Works (T.blocks j) (T.blocks (j + 1)) (T.rowSets p.h) (2 * p.c)
      (dec j))
    (hN : 1 < Fintype.card α) (hl : 0 < l)
    (hlog : Real.logb (Fintype.card α) l < 1 / (p.D : ℝ) ^ 2)
    (hspread : SpreadWords W W₀ (T.blocks 0) F p.a p.B)
    (hsize : Fintype.card α ^ (Fintype.card Ω - 2 * p.a * p.B) ≤ #W)
    (hX : X.Nonempty) (hsub : X ⊆ W₀) (hloss : #W₀ ≤ Fintype.card α * #X)
    (htarget : ∀ P L, (P, L) ∈ smallLabels T p.h p.B dec F → target P L ∈ T.indices p.h P \ L) :
    ¬ HitBound l p.M p.s X (smallLabels T p.h p.B dec F) target := by
  intro hhit
  obtain ⟨C, hC, hCk, first, hfirst⟩ := hspread.exists_firstFamily (equalParts_rows p T) p.d_eq
    p.a_pos p.k_big p.k_sq_le_B hN hX hsub hsize hloss
  obtain ⟨t, j, ht₀, ht, -, hj, hcard, hchoose⟩ :=
    p.exists_level (hspread.card_inside_le (equalParts_rows p T))
  obtain ⟨last, hlast⟩ := exists_finalFamily p.d_ge ht (p.enough_spare_blocks le_rfl) hw
    hfirst.count hfirst.closed
  have hs : t * p.h ≤ p.s := p.s_eq ▸ Nat.mul_le_mul_right _ ht
  have hD : numBlocks p.d t ≤ p.D :=
    p.D_eq ▸ Nat.pow_le_pow_right p.d_pos (Nat.pow_le_pow_right (by decide) ht)
  have hn : 0 < numBlocks p.d t := Nat.pow_pos p.d_pos
  have hlog' : Real.logb (Fintype.card α) l < 1 / (numBlocks p.d t : ℝ) ^ 2 :=
    hlog.trans_le (by gcongr)
  have hle := hhit.card_rowSets_le hX hN hl hs hlog' last (insert univ (T.blocks t)) hlast.closed _
    fun P => exists_label_of_mem_addRows p hC hfirst hlast ht₀ ht hj hcard htarget
  rw [card_addRows (disjoint_of_subset_right hC disjoint_sdiff), hCk] at hle
  refine hchoose.not_ge (hle.trans ?_)
  calc
    #last * #(insert univ (T.blocks t)) * (p.M - 1) ≤ p.D ^ 2 * (p.D + 1) * p.M := by
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (Nat.sub_le _ _)
      · exact hlast.count.trans (Nat.pow_le_pow_left hD 2)
      · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((T.equal t ht).count.trans_le hD))
    _ = p.M * (p.D + 1) * p.D ^ 2 := by ring

/-- Every set `W` of at least `m ^ (d - 2 * a)` words, where `m = |α| ^ B`, contains a word that is
adjacent to at least `|W| / m ^ (3 * h)` words in `W`. -/
theorem GraphData.exists_large_degree {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
    [DecidableEq α] [Fintype α] {ε : ℝ} {E r k t e l : ℕ}
    (p : Params ε) (G : GraphData Ω α p.d p.R p.D E r k (t ^ 19)) [DecidableRel G.graph.Adj]
    (hh : G.h = p.h) (hN : Fintype.card α = p.N (r ^ E)) (hbig : hitLoss p.D ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * p.D * e) (hu : (3 * p.D) ^ (E * p.D) ≤ r)
    (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    (hlists : ShortLists l p.M (r ^ E / r ^ e) p.s (G.parts.indices G.h) G.f)
    (hw : ∀ j < p.R, OmitData.Works (G.parts.blocks j) (G.parts.blocks (j + 1))
      (G.parts.rowSets p.h) (2 * p.c) (G.dec j))
    (hα : 1 < Fintype.card α) (hl : 0 < l)
    (hlog : Real.logb (Fintype.card α) l < 1 / (p.D : ℝ) ^ 2)
    (W : Finset (Ω → α)) (hsize : (Fintype.card α ^ p.B) ^ (p.d - 2 * p.a) ≤ #W) :
    ∃ x ∈ W, #W ≤ (Fintype.card α ^ p.B) ^ (3 * p.h) * #(W.filter (G.graph.Adj x)) := by
  by_contra! hdeg
  have hrows := equalParts_rows p G.parts
  have hsize' : Fintype.card α ^ (Fintype.card Ω - 2 * p.a * p.B) ≤ #W := by
    rwa [hrows.size, ← Nat.sub_mul, Nat.mul_comm, Nat.pow_mul]
  obtain ⟨W₀, F, hspread⟩ := exists_spreadWords hrows p.a_pos hα hsize'
  obtain ⟨X, hsub, hX, hloss, target, htarget, hhit⟩ :=
    G.exists_common_hits p hh hN hbig hr he hE hu ht hk hlists hspread hdeg
  rw [hh] at htarget hhit
  exact not_hitBound p G.parts G.dec hw hα hl hlog hspread hsize' hX hsub hloss htarget hhit

end SixCycle
