module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import SixCycle.Blocks
public import SixCycle.Entropy
public import SixCycle.Graph
public import SixCycle.Hits
public import SixCycle.Parameters
import ErdosHajnal.Neighbourhood
import Mathlib.Tactic.Ring
import SixCycle.Distances
import SixCycle.Verification

/-!
# Deleting the neighbours of representatives

Let `W` be a set of words such that every word in `W` has few neighbours in `W`, and let `W₀ ⊆ W` be
obtained by fixing the letters in a set `F` (see `SpreadWords`). We consider the admissible pairs
`(P, L)` for which `cover L` has at most `(2 * h + 1) * B` positions outside `F`. They form the set
`smallLabels`.

For every such pair we choose representatives in `W₀`: every word in `W₀` has the same letters on
`cover L` and the same values `f_{Q,i}`, `Q ⊆ P`, as one of them. We delete all neighbours of the
representatives. At least half of `W₀` remains, and no edge between the remaining words has its
label in `smallLabels` (`GraphData.exists_subset_no_edge`). If there are no edges with the label
`(P, L)`, then the vector of the values `f_{P,u}(x)`, `u ∈ indices P \ L`, takes few values on every
group (`GraphData.fewValues`), and we can apply the results on hits.

The main result is `GraphData.exists_common_hits`: some set `X ⊆ W₀` with `|X| ≥ |W₀| / |α|`
satisfies `HitBound` for the pairs in `smallLabels`.
-/

@[expose] public section

open Finset

namespace SixCycle

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω] {d R : ℕ}

/-- The set `indices h P` has at most `|Ω| + 1` elements, since every partition has at most `|Ω|`
blocks. -/
theorem Partitions.card_indices_le (T : Partitions Ω d R) {h : ℕ} {P : Family Ω}
    (hP : levelOf h P ≤ R) : (T.indices h P).card ≤ Fintype.card Ω + 1 := by
  have H := T.equal _ hP
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  rw [H.count, H.size]
  exact Nat.le_mul_of_pos_right _ H.pos

/-- The whole set `Ω` is not a block, since every partition has at least two blocks. -/
theorem Partitions.univ_notMem_blocks (T : Partitions Ω d R) (hd : 2 ≤ d) {j : ℕ} (hj : j ≤ R) :
    univ ∉ T.blocks j := by
  intro h
  have H := T.equal j hj
  have hn : d ≤ numBlocks d j := Nat.le_self_pow (Nat.pow_pos (by decide)).ne' d
  have hw := H.width univ h
  rw [card_univ, H.size] at hw
  have := Nat.mul_le_mul_right (blockSize d R j) (hd.trans hn)
  have := H.pos
  omega

/-- If there are at most `D` positions, then there are at most `2 ^ (2 * 2 ^ D)` pairs `(P, L)`. -/
theorem card_pairs_le {Ω : Type} [Fintype Ω] {D : ℕ} (hD : Fintype.card Ω ≤ D)
    (A : Finset (Family Ω × Family Ω)) : A.card ≤ 2 ^ (2 * 2 ^ D) := by
  refine (card_le_univ A).trans ?_
  rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset, ← Nat.pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hD))

namespace GraphData

open Geo

variable {D E r k kJ : ℕ} (G : GraphData Ω α d R D E r k kJ) {P L : Family Ω}

/-! ### Sets of words without edges of a given label -/

/-- If `P` is not the set of all rows, then some block is outside `L`. -/
theorem outside_nonempty (hv : G.parts.Admissible G.h G.dec P L) (hP : P ≠ G.parts.blocks 0) :
    (G.outside P L).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, outside, sdiff_eq_empty_iff_subset] at h
  apply hP
  rw [← hv.rows, hv.sub.antisymm h,
    show cover _ = univ from (G.parts.equal _ hv.isRowSet.2.2.1).cover]
  simp [inside]

theorem card_outside_le (hv : G.parts.Admissible G.h G.dec P L) :
    Fintype.card ↥(G.outside P L) ≤ D := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (G.coeff P L) (G.coeff_injective hv.isRowSet)

theorem indices_sdiff (hv : G.parts.Admissible G.h G.dec P L) (hd : 2 ≤ d) :
    G.parts.indices G.h P \ L = insert univ (G.outside P L) :=
  insert_sdiff_of_notMem _ fun h =>
    G.parts.univ_notMem_blocks hd hv.isRowSet.2.2.1 (hv.sub h)

theorem card_indices_sdiff (hv : G.parts.Admissible G.h G.dec P L) (hd : 2 ≤ d) :
    (G.parts.indices G.h P \ L).card = Fintype.card ↥(G.outside P L) + 1 := by
  rw [G.indices_sdiff hv hd, card_insert_of_notMem, Fintype.card_coe]
  exact fun h => G.parts.univ_notMem_blocks hd hv.isRowSet.2.2.1 (mem_sdiff.mp h).1

/-- Extend a vector indexed by the blocks outside `L` to all sets of positions by the value `q0`. -/
def fill (P L : Family Ω) (z : ↥(G.outside P L) → Grid E r) (u : Finset Ω) : Grid E r :=
  if h : u ∈ G.outside P L then z ⟨u, h⟩ else G.q0

theorem fill_values (P L : Family Ω) (x : Ω → α) :
    G.fill P L (G.values P L x) = G.extValues P L x := by
  funext u
  by_cases hu : u ∈ G.outside P L <;> simp [fill, extValues, values, hu]

/-- The values at the blocks outside `L` together with the vertex of `J` determine the vector
`groupValues`. -/
theorem card_image_groupValues_le (P L : Family Ω) (s : Finset (Ω → α)) :
    (s.image (groupValues G.f (G.parts.indices G.h) P L)).card ≤
      (s.image fun x => (G.values P L x, G.vertex P x)).card := by
  let join (z : (↥(G.outside P L) → Grid E r) × Grid E r) (u : ↥(G.parts.indices G.h P \ L)) :
      Grid E r := if h : u.1 ∈ G.outside P L then z.1 ⟨u.1, h⟩ else z.2
  have he : groupValues G.f (G.parts.indices G.h) P L =
      join ∘ fun x => (G.values P L x, G.vertex P x) := by
    funext x u
    dsimp only [groupValues, join, values, vertex, Function.comp]
    split
    · rfl
    · rename_i hn
      obtain ⟨hu, hL⟩ := mem_sdiff.mp u.2
      rcases mem_insert.mp hu with h | h
      · rw [h]
      · exact (hn (mem_sdiff.mpr ⟨h, hL⟩)).elim
  rw [he, ← image_image]
  exact card_image_le

/-- Suppose that `P` is not the set of all rows and that no two words in `W` are joined by an edge
with the label `(P, L)`. Then on every group the vector of the values `f_{P,u}(x)`,
`u ∈ indices P \ L`, takes fewer than `(r ^ E / r ^ e) ^ n` values, where `n` is the number of its
entries. Here `r ^ E / r ^ e = q ^ (1 - 1 / (1000 * D))` for `q = r ^ E`. -/
theorem fewValues {t e : ℕ} (G : GraphData Ω α d R D E r k (t ^ 19))
    (hv : G.parts.Admissible G.h G.dec P L) (hP : P ≠ G.parts.blocks 0) (hd : 2 ≤ d)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * D * e) (hu : (3 * D) ^ (E * D) ≤ r)
    (ht : t ^ 20 = r ^ E) (hk : k ≤ t) {W : Finset (Ω → α)}
    (hW : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Edge P L x y) :
    FewValues G.f (G.parts.indices G.h) (r ^ E / r ^ e) W P L := by
  obtain ⟨u, hu'⟩ := G.outside_nonempty hv hP
  intro x _
  rw [G.card_indices_sdiff hv hd]
  apply lt_of_le_of_lt (G.card_image_groupValues_le P L _)
  refine independent_lt (G.coeff P L) ⟨u, hu'⟩ G.allowed G.J P (G.record L x) L (G.fill P L) _ ?_
    hr (G.card_outside_le hv) he hE hu ht hk
  intro a ha b hb w hw halong hok hJ
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
  obtain ⟨hyW, hyL, hyP⟩ := mem_group.mp hy
  obtain ⟨hzW, hzL, hzP⟩ := mem_group.mp hz
  apply hW y hyW z hzW
  refine ⟨hv, fun i hi => (hyL i hi).symm.trans (hzL i hi),
    fun Q hQ i hi => (hyP Q hQ i hi).symm.trans (hzP Q hQ i hi), hJ, w, hw, halong, ?_⟩
  simp only [G.fill_values] at hok
  rwa [← G.record_eq hyL]

/-! ### Representatives -/

/-- The pairs `(Q, i)` with `Q ⊆ P` and `i ∈ indices Q`. -/
def valueIndices (P : Family Ω) : Finset (Σ _ : Family Ω, Finset Ω) :=
  P.powerset.sigma (G.parts.indices G.h)

theorem card_valueIndices_le (hP : levelOf G.h P ≤ R) :
    (G.valueIndices P).card ≤ (D + 1) * 2 ^ P.card := by
  rw [valueIndices, card_sigma, Nat.mul_comm, ← card_powerset, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun Q hQ =>
    (G.parts.card_indices_le ((levelOf_mono (mem_powerset.mp hQ)).trans hP)).trans
      (Nat.add_le_add_right G.card_le 1)

/-- The data that determine the representative of `x`: the letters of `x` in `cover L \ F` and all
values `f_{Q,i}(x)` with `Q ⊆ P` and `i ∈ indices Q`. -/
def profile (F : Finset Ω) (P L : Family Ω) (x : Ω → α) :
    (↥(cover L \ F) → α) × (↥(G.valueIndices P) → Grid E r) :=
  (fun i => x i, fun a => G.f a.1.1 a.1.2 x)

/-- If `x` and `z` agree on `F` and have the same profile, then for every edge `xy` with the label
`(P, L)` there is an edge `zy` with the same label. -/
theorem edge_of_profile_eq {F : Finset Ω} {x y z : Ω → α} (hF : ∀ i ∈ F, x i = z i)
    (hxz : G.profile F P L x = G.profile F P L z) (e : G.Edge P L x y) : G.Edge P L z y := by
  have hf {Q : Family Ω} (hQ : Q ⊆ P) {i : Finset Ω} (hi : i ∈ G.parts.indices G.h Q) :
      G.f Q i x = G.f Q i z :=
    congrFun (congrArg Prod.snd hxz) ⟨⟨Q, i⟩, mem_sigma.mpr ⟨mem_powerset.mpr hQ, hi⟩⟩
  refine e.replace_left (fun i hi => ?_) (fun Q hQ i => hf hQ.1) (funext fun u => ?_)
    (hf (Subset.refl _) (mem_insert_self _ _))
  · by_cases hi' : i ∈ F
    · exact hF i hi'
    · exact congrFun (congrArg Prod.fst hxz) ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩⟩
  · exact hf (Subset.refl _) (mem_insert_of_mem (mem_sdiff.mp u.2).1)

/-- Let `N = |α| = q ^ (D ^ 4)` with `q = r ^ E`. Suppose that the words in `W₀` agree on `F` and
that `cover L` has at most `(2 * h + 1) * B` positions outside `F`. Then there is a set of at most
`(N ^ B) ^ (2 * h + 1) * N` representatives in `W₀` such that every `x ∈ W₀` has a representative
`z` with the following property: for every edge `xy` with the label `(P, L)` there is an edge `zy`
with this label. -/
theorem exists_representatives [Fintype α] {W₀ : Finset (Ω → α)} {F : Finset Ω} {s B h : ℕ}
    (hN : Fintype.card α = (r ^ E) ^ D ^ 4) (hr : 0 < r) (hs : (D + 1) * 2 ^ s ≤ D ^ 4)
    (hF : ∀ x ∈ W₀, ∀ z ∈ W₀, ∀ i ∈ F, x i = z i) (hv : G.parts.Admissible G.h G.dec P L)
    (hP : P.card ≤ s) (hL : (cover L \ F).card ≤ (2 * h + 1) * B) :
    ∃ S ⊆ W₀, S.card ≤ (Fintype.card α ^ B) ^ (2 * h + 1) * Fintype.card α ∧
      ∀ x ∈ W₀, ∃ z ∈ S, ∀ y, G.Edge P L x y → G.Edge P L z y := by
  classical
  obtain ⟨S, hS, hcard, hrep⟩ := ErdosHajnal.exists_representatives W₀ (G.profile F P L)
  refine ⟨S, hS, hcard.trans ?_, fun x hx => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      card_grid]
    refine Nat.mul_le_mul ?_ ?_
    · rw [← Nat.pow_mul, Nat.mul_comm B]
      exact Nat.pow_le_pow_right (hN ▸ Nat.pow_pos (Nat.pow_pos hr)) hL
    · rw [hN]
      exact Nat.pow_le_pow_right (Nat.pow_pos hr) ((G.card_valueIndices_le hv.isRowSet.2.2.1).trans
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hP)).trans hs))
  · obtain ⟨z, hz, he⟩ := hrep x hx
    exact ⟨z, hz, fun y => G.edge_of_profile_eq (hF x hx z (hS hz)) he.symm⟩

end GraphData

/-! ### Deleting the neighbours -/

/-- Suppose that every element of `W` is adjacent to fewer than `|W| / K` elements of `W`, and let
`W₀ ⊆ W` have at least `|W| / m` elements. If `S ⊆ W₀` has at most `K / (2 * m)` elements, then at
least half of the elements of `W₀` have no neighbour in `S`. -/
theorem exists_subset_not_adj {X : Type} (adj : X → X → Prop) [DecidableRel adj]
    {W W₀ S : Finset X} {m K : ℕ} (hne : W₀.Nonempty) (hsub : W₀ ⊆ W) (hS : S ⊆ W₀)
    (hW : W.card ≤ W₀.card * m) (hcard : 2 * S.card * m ≤ K)
    (hdeg : ∀ x ∈ W, K * (W.filter (adj x)).card < W.card) :
    ∃ W₁ ⊆ W₀, W₁.Nonempty ∧ W₀.card ≤ 2 * W₁.card ∧ ∀ x ∈ S, ∀ y ∈ W₁, ¬ adj x y := by
  classical
  let bad := S.biUnion fun x => W.filter (adj x)
  obtain ⟨u, hu, hmax⟩ := exists_max_image W (fun x => (W.filter (adj x)).card) (hne.mono hsub)
  let Δ := (W.filter (adj u)).card
  have hbad : bad.card ≤ S.card * Δ :=
    card_biUnion_le_card_mul S _ Δ fun x hx => hmax x (hsub (hS hx))
  have hsmall : 2 * bad.card < W₀.card := by
    refine Nat.lt_of_mul_lt_mul_right (a := m) ?_
    calc
      _ ≤ 2 * (S.card * Δ) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbad)
      _ = 2 * S.card * m * Δ := by ring
      _ ≤ K * Δ := Nat.mul_le_mul_right _ hcard
      _ < W.card := hdeg u hu
      _ ≤ W₀.card * m := hW
  have hle : W₀.card ≤ (W₀ \ bad).card + bad.card := card_le_card_sdiff_add_card
  refine ⟨W₀ \ bad, sdiff_subset, card_pos.mp (by omega), by omega, fun x hx y hy hxy => ?_⟩
  obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
  exact hy' (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hsub hy, hxy⟩⟩)

/-- Let `m = N ^ B`. If there are at most `m ^ (2 * h + 1) * N` representatives for each of at most
`2 ^ (2 * 2 ^ D)` pairs, then their number is at most `m ^ (3 * h) / (2 * m)`. -/
theorem card_representatives_le {D N B h : ℕ} (hh : 4 ≤ h) (hN : 0 < N) (hB : 0 < B)
    (hbig : 2 * 2 ^ (2 * 2 ^ D) ≤ N) :
    2 * (2 ^ (2 * 2 ^ D) * ((N ^ B) ^ (2 * h + 1) * N)) * N ^ B ≤ (N ^ B) ^ (3 * h) := by
  have hn : N ≤ N ^ B := Nat.le_self_pow hB.ne' _
  have hm : 0 < N ^ B := Nat.pow_pos hN
  generalize N ^ B = m at hn hm ⊢
  calc
    _ = 2 * 2 ^ (2 * 2 ^ D) * (m ^ (2 * h + 1) * N) * m := by ring
    _ ≤ m * (m ^ (2 * h + 1) * m) * m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hbig.trans hn) (Nat.mul_le_mul_left _ hn))
    _ = m ^ (2 * h + 4) := by ring
    _ ≤ m ^ (3 * h) := Nat.pow_le_pow_right hm (by omega)

open scoped Classical in
/-- The admissible pairs `(P, L)` for which `cover L` has at most `(2 * h + 1) * B` positions
outside `F`. -/
noncomputable def smallLabels {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {d R : ℕ} (T : Partitions Ω d R) (h B : ℕ) (dec : Decoder Ω) (F : Finset Ω) :
    Finset (Family Ω × Family Ω) :=
  univ.filter fun a => T.Admissible h dec a.1 a.2 ∧
    (cover a.2 \ F).card ≤ (2 * h + 1) * B

theorem mem_smallLabels {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {d R h B : ℕ} {T : Partitions Ω d R} {dec : Decoder Ω} {F : Finset Ω} {P L : Family Ω} :
    (P, L) ∈ smallLabels T h B dec F ↔ T.Admissible h dec P L ∧
      (cover L \ F).card ≤ (2 * h + 1) * B := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- The factor that is lost in `GraphData.exists_common_hits`: at least half of the words remain
after the deletion, and then one of at most `D + 1` sets is fixed for each of at most
`2 ^ (2 * 2 ^ D)` pairs `(P, L)`. -/
def hitLoss (D : ℕ) : ℕ := 2 * (D + 1) ^ (2 ^ (2 * 2 ^ D))

theorem two_mul_pairs_le_hitLoss {D : ℕ} (hD : 0 < D) : 2 * 2 ^ (2 * 2 ^ D) ≤ hitLoss D :=
  Nat.mul_le_mul_left _
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hD) _))

namespace GraphData

/-- Let `N = |α|` and `m = N ^ B`. Suppose that every word in `W` is adjacent to fewer than
`m ^ (-3 * h) * |W|` words in `W`, and let `W₀ ⊆ W` be a nonempty set of at least `|W| / m` words
that agree on `F`. Then there is a set of at least `|W₀| / 2` words in `W₀` such that no edge
between them has its label in `smallLabels`. -/
theorem exists_subset_no_edge [Fintype α] {D E r k kJ B : ℕ} (G : GraphData Ω α d R D E r k kJ)
    [DecidableRel G.graph.Adj] {W W₀ : Finset (Ω → α)} {F : Finset Ω}
    (hN : Fintype.card α = (r ^ E) ^ D ^ 4) (hr : 0 < r)
    (hbig : 2 * 2 ^ (2 * 2 ^ D) ≤ Fintype.card α) (hD : (D + 1) * 2 ^ (R * G.h) ≤ D ^ 4)
    (hB : 0 < B) (hh : 4 ≤ G.h) (hne : W₀.Nonempty) (hsub : W₀ ⊆ W)
    (hF : ∀ x ∈ W₀, ∀ z ∈ W₀, ∀ i ∈ F, x i = z i)
    (hW : W.card ≤ W₀.card * Fintype.card α ^ B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ B) ^ (3 * G.h) *
      (W.filter (G.graph.Adj x)).card < W.card) :
    ∃ W₁ ⊆ W₀, W₁.Nonempty ∧ W₀.card ≤ 2 * W₁.card ∧
      ∀ P L, (P, L) ∈ smallLabels G.parts G.h B G.dec F →
        ∀ x ∈ W₁, ∀ y ∈ W₁, ¬ G.Edge P L x y := by
  classical
  have hrep : ∀ a ∈ smallLabels G.parts G.h B G.dec F, ∃ S ⊆ W₀,
      S.card ≤ (Fintype.card α ^ B) ^ (2 * G.h + 1) * Fintype.card α ∧
      ∀ x ∈ W₀, ∃ z ∈ S, ∀ y, G.Edge a.1 a.2 x y → G.Edge a.1 a.2 z y := by
    intro a ha
    obtain ⟨hv, hL⟩ := mem_smallLabels.mp ha
    exact G.exists_representatives hN hr hD hF hv
      (hv.isRowSet.2.2.2.trans_le (Nat.mul_le_mul_right _ hv.isRowSet.2.2.1)) hL
  choose! S hS hcard hedge using hrep
  have hcard := (card_biUnion_le_card_mul _ S _ hcard).trans
    (Nat.mul_le_mul_right _ (card_pairs_le G.card_le _))
  obtain ⟨W₁, hsub', hne', hhalf, hno⟩ := exists_subset_not_adj G.graph.Adj hne hsub
    (biUnion_subset.mpr hS) hW ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard)).trans
      (card_representatives_le hh (hN ▸ Nat.pow_pos (Nat.pow_pos hr)) hB hbig)) hdeg
  refine ⟨W₁, hsub', hne', hhalf, fun P L ha x hx y hy e => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hedge (P, L) ha x (hsub' hx)
  exact hno z (mem_biUnion.mpr ⟨_, ha, hz⟩) y hy (hzy y e).adj

/-- **Common hits.** Let `N = |α|` and `m = N ^ B`. Suppose that every word in `W` is adjacent to
fewer than `m ^ (-3 * h) * |W|` words in `W`, and let `W₀ ⊆ W` be obtained by fixing the letters in
`F`. If the maps have the property `ShortLists`, then there is a nonempty set `X` of at least
`|W₀| / N` words in `W₀`, and for every pair `(P, L)` in `smallLabels` there is a set
`target P L ∈ indices P \ L`, such that `HitBound` holds. -/
theorem exists_common_hits {Ω α : Type} [DecidableEq Ω] [Fintype Ω] [DecidableEq α] [Fintype α]
    {ε : ℝ} {E r k t e : ℕ} (p : Params ε) (G : GraphData Ω α p.d p.R p.D E r k (t ^ 19))
    [DecidableRel G.graph.Adj] {W W₀ : Finset (Ω → α)} {F : Finset Ω} {l : ℕ}
    (hh : G.h = p.h) (hN : Fintype.card α = p.N (r ^ E))
    (hbig : hitLoss p.D ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * p.D * e)
    (hu : (3 * p.D) ^ (E * p.D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    (hlists : ShortLists l p.M (r ^ E / r ^ e) p.s (G.parts.indices G.h) G.f)
    (hclean : SpreadWords W W₀ (G.parts.blocks 0) F p.a p.B)
    (hdeg : ∀ x ∈ W, (Fintype.card α ^ p.B) ^ (3 * p.h) *
      (W.filter (G.graph.Adj x)).card < W.card) :
    ∃ X ⊆ W₀, X.Nonempty ∧ W₀.card ≤ Fintype.card α * X.card ∧
      ∃ target : Family Ω → Family Ω → Finset Ω,
        (∀ P L, (P, L) ∈ smallLabels G.parts G.h p.B G.dec F →
          target P L ∈ G.parts.indices G.h P \ L) ∧
        HitBound l p.M p.s X (smallLabels G.parts G.h p.B G.dec F) target := by
  have hh4 : 4 ≤ G.h := by
    rw [hh, p.h_eq]
    exact (show 4 ≤ 100 by decide).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have hs : p.R * G.h = p.s := by rw [hh, p.s_eq]
  have hD : (p.D + 1) * 2 ^ (p.R * G.h) ≤ p.D ^ 4 := by
    rw [hs]
    exact ((Nat.le_succ _).trans p.uniform_width).trans
      ((Nat.div_le_self _ _).trans (Nat.pow_le_pow_right p.D_pos (by decide)))
  obtain ⟨W₁, hsub, hne, hhalf, hno⟩ := G.exists_subset_no_edge hN (Nat.zero_lt_of_lt hr)
    ((two_mul_pairs_le_hitLoss p.D_pos).trans hbig) hD p.B_pos hh4 hclean.nonempty hclean.subset
    hclean.fixed hclean.retained (by rwa [hh])
  -- a set of rows in an admissible pair has at most `s < d` elements
  have hrows : ∀ P L, G.parts.Admissible G.h G.dec P L → P ≠ G.parts.blocks 0 := by
    intro P L hv h
    have hlt := (hv.isRowSet.2.2.2.trans_le (Nat.mul_le_mul_right _ hv.isRowSet.2.2.1)).trans_lt
      (hs.trans_lt p.s_small)
    rw [h, (G.parts.equal 0 (Nat.zero_le _)).count] at hlt
    simp [numBlocks] at hlt
  obtain ⟨X, hX, hXne, hcard, htarget⟩ := exists_hits (U := p.D + 1) hlists
    (smallLabels G.parts G.h p.B G.dec F) hne
    (fun P L ha => (card_le_card sdiff_subset).trans
      ((G.parts.card_indices_le (mem_smallLabels.mp ha).1.isRowSet.2.2.1).trans
        (Nat.add_le_add_right G.card_le 1)))
    fun P L ha => G.fewValues (mem_smallLabels.mp ha).1 (hrows P L (mem_smallLabels.mp ha).1)
      ((by decide : 2 ≤ 100).trans p.d_ge) hr he hE hu ht hk (hno P L ha)
  refine ⟨X, hX.trans hsub, hXne, ?_, htarget⟩
  calc
    _ ≤ 2 * ((p.D + 1) ^ (smallLabels G.parts G.h p.B G.dec F).card * X.card) :=
      hhalf.trans (Nat.mul_le_mul_left _ hcard)
    _ ≤ hitLoss p.D * X.card := by
      rw [← Nat.mul_assoc, hitLoss]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (card_pairs_le G.card_le _)))
    _ ≤ _ := Nat.mul_le_mul_right _ hbig

end GraphData

end SixCycle
