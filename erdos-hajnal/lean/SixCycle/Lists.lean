module

public import ErdosHajnal.UnionBound
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.BigOperators
public import SixCycle.Graph

/-!
# Short lists

The maps `f_{P,j}` are chosen such that their values are hard to guess. Fix a number `s ≤ sMax` and
a set `j` of positions. For every `P` with `s` elements let a list of at most `k` values be given,
which may depend on the values `f_{T,i}(x)` for `T ⊂ P` and on the values `f_{P,i}(x)` for `i ≠ j`,
but not on `f_{P,j}(x)` itself. The list hits the word `x` if it contains `f_{P,j}(x)`. The property
`ShortLists B M k sMax indices f` says that the words which are hit by at least `M` of these lists
have fewer than `B` different restrictions to `j`.

The main result `exists_maps` provides local maps with this property. Here `D` is the number of
positions, `q = |Q| = r ^ (1000 * D * e)`, the alphabet has `q ^ (D ^ 4)` letters, and we have
`k = q / r ^ e`, `M = 4000 * D ^ 6` and `B = q ^ (D ^ 2 / 8)`. The proof counts all choices of the
maps by means of the union bound in `ErdosHajnal.UnionBound`. The property will be applied in the
form of `ShortLists.image_card_lt`.
-/

@[expose] public section

namespace SixCycle

variable {Ω α Q : Type} {B M k sMax : ℕ} {indices : Family Ω → Family Ω}

/-- The words `x` and `y` have the same values `f_{T,i}` for all `T ⊂ P` and `i ∈ indices T`, and
the same values `f_{P,i}` for all `i ∈ indices P` with `i ≠ j`. A list for `f_{P,j}` may only depend
on these values. -/
def SameEntries (indices : Family Ω → Family Ω) (f : Maps Ω α Q) (P : Family Ω) (j : Finset Ω)
    (x y : Ω → α) : Prop :=
  (∀ T ⊂ P, ∀ i ∈ indices T, f T i x = f T i y) ∧
    ∀ i ∈ indices P, i ≠ j → f P i x = f P i y

namespace SameEntries

variable {f : Maps Ω α Q} {P : Family Ω} {j : Finset Ω} {x y z : Ω → α}

theorem refl (x : Ω → α) : SameEntries indices f P j x x :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem symm (h : SameEntries indices f P j x y) : SameEntries indices f P j y x :=
  ⟨fun T hT i hi => (h.1 T hT i hi).symm, fun i hi hn => (h.2 i hi hn).symm⟩

theorem trans (h : SameEntries indices f P j x y) (h' : SameEntries indices f P j y z) :
    SameEntries indices f P j x z :=
  ⟨fun T hT i hi => (h.1 T hT i hi).trans (h'.1 T hT i hi),
    fun i hi hn => (h.2 i hi hn).trans (h'.2 i hi hn)⟩

end SameEntries

/-- The values of `f` cannot be guessed by means of short lists. Fix a size `s ≤ sMax` and a set `j`
of positions. For all `P` and `x` let `L P x` be a list of at most `k` values, and for `|P| = s` let
any two words that are related by `SameEntries` have the same list. Consider the words `x` such that
`f_{P,j}(x)` is in the list `L P x` for at least `M` sets `P` of size `s`. Then there are fewer than
`B` possibilities for the letters of these words in `j`. -/
def ShortLists (B M k sMax : ℕ) (indices : Family Ω → Family Ω) (f : Maps Ω α Q) : Prop :=
  ∀ s ≤ sMax, ∀ (j : Finset Ω) (L : Family Ω → (Ω → α) → Finset Q),
    (∀ P x, (L P x).card ≤ k) →
    (∀ P, P.card = s → ∀ x y, SameEntries indices f P j x y → L P x = L P y) →
    ∃ A : Finset (↥j → α), A.card < B ∧
      ∀ (x : Ω → α) (t : Finset (Family Ω)), M ≤ t.card →
        (∀ P ∈ t, P.card = s ∧ f P j x ∈ L P x) → (fun u : ↥j => x u) ∈ A

/-- Let `A` be a set of words, and let `t` be a collection of at least `M` families `P` with `s`
elements. Suppose that for every `P ∈ t` each word `x ∈ A` has a list of at most `k` values that
contains `f_{P,j}(x)`, and that two words related by `SameEntries` have the same list. Then the
words in `A` have fewer than `B` different restrictions to `j`. -/
theorem ShortLists.image_card_lt [DecidableEq α] {f : Maps Ω α Q}
    (hf : ShortLists B M k sMax indices f) {s : ℕ} (hs : s ≤ sMax) (j : Finset Ω)
    (A : Finset (Ω → α)) (t : Finset (Family Ω)) (ht : M ≤ t.card) (hcard : ∀ P ∈ t, P.card = s)
    (L : Family Ω → (Ω → α) → Finset Q) (hlen : ∀ P ∈ t, ∀ x ∈ A, (L P x).card ≤ k)
    (hread : ∀ P ∈ t, ∀ x ∈ A, ∀ y ∈ A, SameEntries indices f P j x y → L P x = L P y)
    (hhit : ∀ P ∈ t, ∀ x ∈ A, f P j x ∈ L P x) :
    (A.image fun x => fun u : ↥j => x u).card < B := by
  classical
  -- extend the lists to all words: `x` gets the common list of the words in `A` with its entries
  let same (P : Family Ω) (x : Ω → α) := A.filter fun y => P ∈ t ∧ SameEntries indices f P j x y
  let L' (P : Family Ω) (x : Ω → α) := (same P x).biUnion (L P)
  have hlen' : ∀ P x, (L' P x).card ≤ k := by
    intro P x
    by_cases h : (same P x).Nonempty
    · obtain ⟨y, hy⟩ := h
      obtain ⟨hyA, hP, hxy⟩ := Finset.mem_filter.mp hy
      refine (Finset.card_le_card fun v hv => ?_).trans (hlen P hP y hyA)
      obtain ⟨z, hz, hvz⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hzA, _, hxz⟩ := Finset.mem_filter.mp hz
      rwa [hread P hP y hyA z hzA (hxy.symm.trans hxz)]
    · simp [L', Finset.not_nonempty_iff_eq_empty.mp h]
  have hread' : ∀ P x y, SameEntries indices f P j x y → L' P x = L' P y := by
    intro P x y h
    have e : same P x = same P y := Finset.filter_congr fun z _ =>
      ⟨fun hz => ⟨hz.1, h.symm.trans hz.2⟩, fun hz => ⟨hz.1, h.trans hz.2⟩⟩
    unfold L'
    rw [e]
  obtain ⟨H, hH, hh⟩ := hf s hs j L' hlen' fun P _ => hread' P
  refine lt_of_le_of_lt (Finset.card_le_card fun v hv => ?_) hH
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  exact hh x t ht fun P hP => ⟨hcard P hP, Finset.mem_biUnion.mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hP, SameEntries.refl _⟩, hhit P hP x hx⟩⟩

/-! ### The numerical condition -/

/-- The numerical condition under which random maps satisfy `ShortLists` with positive probability,
if there are `D` positions, `N` letters, `q` possible values, and at most `W` sets in each family
`indices P`. The factor in front of `k ^ (B * M)` bounds the number of choices of `s` and `j`, of
all lists, of `B` words, and for each of these words of the sets `P` for which the value is in the
list. For given choices, `B * M` independent values have to lie in lists of `k` values, which
happens with probability at most `(k / q) ^ (B * M)`. -/
def ListCost (sMax D W N q B M k : ℕ) : Prop :=
  ((sMax + 1) * 2 ^ D) *
    (((2 ^ q) ^ (q ^ (W * 2 ^ sMax))) ^ (2 ^ (2 ^ D)) *
      ((N ^ D) ^ B * ((2 ^ (2 ^ (2 ^ D))) ^ B))) * k ^ (B * M) < q ^ (B * M)

/-- A bound for the number of choices in the union bound. There are `g` pairs `(s, j)` and `e`
families `P`, and for each family a list assigns a subset of `Q` to every one of its `q ^ L`
arguments. Moreover, `B` words of length `D` over an alphabet with `N` letters are chosen, and a set
of families for each of them. -/
theorem choices_lt {q N g e L D B : ℕ} (hD : 0 < D) (hq : 0 < q) (hB : q ^ (L + 1) ≤ B)
    (hN : g * 2 ^ (2 * e) < N) :
    g * (((2 ^ q) ^ q ^ L) ^ e * ((N ^ D) ^ B * (2 ^ e) ^ B)) < N ^ (D * B + D * B) := by
  have hB₀ : 0 < B := (Nat.pow_pos hq).trans_le hB
  have hN₀ : 0 < N := (Nat.zero_le _).trans_lt hN
  have hlists : ((2 ^ q) ^ q ^ L) ^ e ≤ (2 ^ e) ^ B := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm _ e,
      ← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hB)
  have hsmall : g * ((2 ^ e) ^ B * (2 ^ e) ^ B) < N ^ (D * B) := by
    calc
      _ = g * (2 ^ (2 * e)) ^ B := by rw [two_mul, Nat.pow_add, Nat.mul_pow]
      _ ≤ (g * 2 ^ (2 * e)) ^ B := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow hB₀.ne' _)
      _ < N ^ B := Nat.pow_lt_pow_left hN hB₀.ne'
      _ ≤ N ^ (D * B) := Nat.pow_le_pow_right hN₀ (Nat.le_mul_of_pos_left B hD)
  calc
    _ ≤ g * ((2 ^ e) ^ B * ((N ^ D) ^ B * (2 ^ e) ^ B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlists)
    _ = g * ((2 ^ e) ^ B * (2 ^ e) ^ B) * N ^ (D * B) := by
      rw [Nat.pow_mul N]
      ring
    _ < N ^ (D * B) * N ^ (D * B) := Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos hN₀)
    _ = _ := (Nat.pow_add _ _ _).symm

/-- The numerical condition `ListCost` holds for `q = r ^ (1000 * D * e)`, `N = q ^ (D ^ 4)` and
`M = 4000 * D ^ 6` if `k ≤ q / r ^ e`, `B ≥ q ^ (W * 2 ^ sMax + 1)` and `N` is larger than a number
that only depends on `D` and `sMax`. Indeed, there are fewer than
`N ^ (2 * D * B) = r ^ (2000 * e * D ^ 6 * B)` choices, and each of the `B * M` conditions gains a
factor `r ^ e`. -/
theorem listCost_of_le {D sMax W B k r e q : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hq : q = r ^ (1000 * D * e)) (hB : q ^ (W * 2 ^ sMax + 1) ≤ B)
    (hN : (sMax + 1) * 2 ^ D * 2 ^ (2 * 2 ^ 2 ^ D) < q ^ D ^ 4) (hk : r ^ e * k ≤ q) :
    ListCost sMax D W (q ^ D ^ 4) q B (4000 * D ^ 6) k := by
  have hq₀ : 0 < q := hq ▸ Nat.pow_pos hr
  have hgain : (q ^ D ^ 4) ^ (D * B + D * B) ≤ (r ^ e) ^ (B * (4000 * D ^ 6)) := by
    rw [hq, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right hr
    calc
      _ = e * (B * (2000 * D ^ 6)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))
  unfold ListCost
  rcases Nat.eq_zero_or_pos (k ^ (B * (4000 * D ^ 6))) with hz | hz
  · rw [hz, Nat.mul_zero]
    exact Nat.pow_pos hq₀
  refine (Nat.mul_lt_mul_of_pos_right (choices_lt hD hq₀ hB hN) hz).trans_le ?_
  refine (Nat.mul_le_mul_right _ hgain).trans ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left hk _

/-! ### The union bound -/

namespace MapChoice

open Function Fintype ErdosHajnal.UnionBound

/-- A set of positions together with a word on this set. -/
abbrev Subword (Ω α : Type) := Σ i : Finset Ω, ↥i → α

/-- The restriction of the word `x` to `i`. -/
def subword (i : Finset Ω) (x : Ω → α) : Subword Ω α := ⟨i, fun u => x u⟩

/-- All values of the maps form an array. The slot `(P, i, v)` contains the value of `f_{P,i}` for
the words with the restriction `v` to `i`. -/
abbrev Slot (Ω α : Type) := Family Ω × Finset Ω × Subword Ω α

/-- The maps given by an array. -/
def ofArray (F : Slot Ω α → Q) : Maps Ω α Q := fun P i x => F (P, i, subword i x)

theorem ofArray_isLocal (F : Slot Ω α → Q) : IsLocal (ofArray F) := by
  intro P i x y h
  have e : subword i x = subword i y := congrArg (Sigma.mk i) (funext fun u => h u u.2)
  unfold ofArray
  rw [e]

/-- An injection of a set with at most `n` elements into `Fin n`. -/
noncomputable def numbering {X : Type} {n : ℕ} (s : Finset X) (h : s.card ≤ n) : ↥s ↪ Fin n :=
  s.equivFin.toEmbedding.trans (Fin.castLEEmb h)

theorem card_powerset_le {P : Family Ω} (h : P.card ≤ sMax) : P.powerset.card ≤ 2 ^ sMax := by
  rw [Finset.card_powerset]
  exact Nat.pow_le_pow_right (by decide) h

/-- The possible arguments of a list for `f_{P,j}`: there are at most `2 ^ sMax` subsets `T` of `P`,
and at most `W` values `f_{T,i}(x)` for each of them. -/
abbrev Entries (sMax W : ℕ) (Q : Type) := Fin (2 ^ sMax) → Fin W → Q

variable {W : ℕ} (indices : Family Ω → Family Ω) (hW : ∀ P, (indices P).card ≤ W)

open scoped Classical in
/-- The values `f_{T,i}(x)` for `T ⊆ P` and `i ∈ indices T`, where `|P| ≤ sMax`. The value
`f_{P,j}(x)` is omitted: it is replaced by the fixed element `q₀`, which also fills the unused
places. -/
noncomputable def entries (sMax : ℕ) (q₀ : Q) (F : Slot Ω α → Q) (P : Family Ω) (j : Finset Ω)
    (x : Ω → α) : Entries sMax W Q :=
  if hs : P.card ≤ sMax then
    extend (numbering P.powerset (card_powerset_le hs))
      (fun T => extend (numbering (indices T) (hW T))
        (fun i => if T.1 = P ∧ i.1 = j then q₀ else ofArray F T i x) fun _ => q₀)
      fun _ _ => q₀
  else fun _ _ => q₀

theorem entries_apply (q₀ : Q) (F : Slot Ω α → Q) {P T : Family Ω} {i j : Finset Ω} (x : Ω → α)
    (hs : P.card ≤ sMax) (hT : T ⊆ P) (hi : i ∈ indices T) (hne : ¬ (T = P ∧ i = j)) :
    entries indices hW sMax q₀ F P j x
      (numbering P.powerset (card_powerset_le hs) ⟨T, Finset.mem_powerset.mpr hT⟩)
      (numbering (indices T) (hW T) ⟨i, hi⟩) = ofArray F T i x := by
  rw [entries, dite_eq_left hs, (numbering _ _).injective.extend_apply,
    (numbering _ _).injective.extend_apply]
  exact ite_eq_right hne

/-- The setting of the union bound. A group is a pair `(s, j)`, and its active indices are the
families `P` with `s` elements. The letter of a word is its restriction to `j`. For these `P` the
entries for `(P, j)` do not depend on the values of any map `f_{P',j}` with `|P'| = s`. -/
noncomputable def scheme (α : Type) (q₀ : Q) (sMax : ℕ) :
    Scheme (Slot Ω α) Q (Fin (sMax + 1) × Finset Ω) (Family Ω) (Subword Ω α)
      (Entries sMax W Q) (Ω → α) where
  letter g x := subword g.2 x
  active g P := P.card = g.1.val
  slot g P v := (P, g.2, v)
  separate _ _ _ _ _ e := ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
  view F g P x := entries indices hW sMax q₀ F P g.2 x
  invariant := by
    classical
    intro g P x hP F F' he
    have hs : P.card ≤ sMax := hP.trans_le (Nat.le_of_lt_succ g.1.isLt)
    rw [entries, entries, dite_eq_left hs, dite_eq_left hs]
    refine congrArg (fun h => extend _ h _) (funext fun T => ?_)
    refine congrArg (fun h => extend _ h _) (funext fun i => ?_)
    by_cases hij : T.1 = P ∧ i.1 = g.2
    · rw [ite_eq_left hij, ite_eq_left hij]
    rw [ite_eq_right hij, ite_eq_right hij]
    refine he _ ?_
    rintro ⟨P', v, hP', e⟩
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact hij ⟨Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp T.2)
      (hP.trans hP'.symm).le, (Prod.mk.inj e').1.symm⟩

/-- The union bound gives an array with the property `Uniform`. This property implies that the maps
given by the array have short lists. -/
theorem shortLists_of_uniform [Fintype α] (q₀ : Q) (F : Slot Ω α → Q)
    (hF : Uniform (scheme indices hW α q₀ sMax) B M k F) :
    ShortLists B M k sMax indices (ofArray F) := by
  classical
  intro s hs j L hlen hread
  -- the lists as functions of the entries
  let ent (P : Family Ω) := entries indices hW sMax q₀ F P j
  let L' (P : Family Ω) := extend (ent P) (L P) fun _ => ∅
  have hlen' (P z) : (L' P z).card ≤ k := by
    rw [show L' P z = _ from extend_def _ _ _ _]
    split
    · exact hlen _ _
    · exact Nat.zero_le _
  obtain ⟨H, hH, he⟩ := hF (⟨s, Nat.lt_succ_of_le hs⟩, j) L' hlen'
  refine ⟨Finset.univ.filter fun v : ↥j → α => Sigma.mk j v ∈ H, lt_of_le_of_lt ?_ hH, ?_⟩
  · apply Finset.card_le_card_of_injOn (Sigma.mk j)
    · exact fun v hv => (Finset.mem_filter.mp hv).2
    · exact sigma_mk_injective.injOn
  intro x t hM ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he x ⟨t, hM, fun P hP => ?_⟩⟩
  obtain ⟨hc, hhit⟩ := ht P hP
  refine ⟨hc, ?_⟩
  have hfac : FactorsThrough (L P) (ent P) := by
    intro y z hyz
    have hval {T : Family Ω} (hT : T ⊆ P) {i : Finset Ω} (hi : i ∈ indices T)
        (hne : ¬ (T = P ∧ i = j)) : ofArray F T i y = ofArray F T i z := by
      rw [← entries_apply indices hW q₀ F y (hc.trans_le hs) hT hi hne,
        ← entries_apply indices hW q₀ F z (hc.trans_le hs) hT hi hne]
      exact congrFun (congrFun hyz _) _
    exact hread P hc y z ⟨fun T hT i hi => hval hT.1 hi fun h => hT.ne h.1,
      fun i hi hne => hval (Finset.Subset.refl P) hi fun h => hne h.2⟩
  change ofArray F P j x ∈ extend (ent P) (L P) (fun _ => ∅) (ent P x)
  rw [hfac.extend_apply]
  exact hhit

include hW in
/-- Under the condition `ListCost` some local maps have the property `ShortLists`. -/
theorem exists_maps_of_listCost [Fintype Ω] [Fintype α] [Fintype Q] [Nonempty Q]
    (cost : ListCost sMax (card Ω) W (card α) (card Q) B M k) :
    ∃ f : Maps Ω α Q, IsLocal f ∧ ShortLists B M k sMax indices f := by
  classical
  let q₀ : Q := Classical.choice inferInstance
  obtain ⟨F, hF⟩ := uniformLists (scheme indices hW α q₀ sMax) B M k (by
    simp only [card_prod, card_fun, card_finset, card_fin, ← Nat.pow_mul (card Q) W (2 ^ sMax)]
    exact cost)
  exact ⟨_, ofArray_isLocal F, shortLists_of_uniform indices hW q₀ F hF⟩

end MapChoice

/-- **Existence of the maps.** Let `D` be the number of positions, let
`|Q| = q = r ^ (1000 * D * e)` and `|α| = q ^ (D ^ 4)`, and suppose that `|α|` is sufficiently large
in terms of `D` and `sMax`. If every set `indices P` has at most `W` elements and
`W * 2 ^ sMax + 1 ≤ D ^ 2 / 8`, then there are local maps with the property `ShortLists` for lists
of at most `q / r ^ e` values, `M = 4000 * D ^ 6` and `B = q ^ (D ^ 2 / 8)`. -/
theorem exists_maps [Fintype Ω] [Fintype α] [Fintype Q] {D W r e q : ℕ} (hD : 0 < D) (hr : 0 < r)
    (hq : q = r ^ (1000 * D * e)) (hwidth : W * 2 ^ sMax + 1 ≤ D ^ 2 / 8)
    (hN : (sMax + 1) * 2 ^ D * 2 ^ (2 * 2 ^ 2 ^ D) < q ^ D ^ 4) (hΩ : Fintype.card Ω = D)
    (hα : Fintype.card α = q ^ D ^ 4) (hQ : Fintype.card Q = q)
    (indices : Family Ω → Family Ω) (hW : ∀ P, (indices P).card ≤ W) :
    ∃ f : Maps Ω α Q, IsLocal f ∧
      ShortLists (q ^ (D ^ 2 / 8)) (4000 * D ^ 6) (q / r ^ e) sMax indices f := by
  have hq₀ : 0 < q := hq ▸ Nat.pow_pos hr
  have : Nonempty Q := Fintype.card_pos_iff.mp (hQ.symm ▸ hq₀)
  apply MapChoice.exists_maps_of_listCost indices hW
  rw [hΩ, hα, hQ]
  exact listCost_of_le hD hr hq (Nat.pow_le_pow_right hq₀ hwidth) hN (Nat.mul_div_le _ _)

end SixCycle
