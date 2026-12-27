module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import SixCycle.Graph
import ErdosHajnal.UnionBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The allowed pairs

The main result `exists_allowedPairs` says that for every large `r` the allowed pairs can be defined
such that the properties `cross` and `rich` in the structure `AllowedPairs` hold.

For every set of rows and every direction up to sign we prescribe a *key*. It consists of two
indices `a` and `b` and of the images of a record under two maps `h₁ a` and `h₂ b`. An edge with
this set of rows and this direction is only allowed if its record has these images. So `h₁ a` and
`h₂ b` do not distinguish the records of two such edges. The maps belong to two families `h₁` and
`h₂` in which any two different elements have the same image under only few of the maps. The indices
of `h₂` are sets of indices of `h₁`, and two further conditions in the definition `Keys.Allows` give
the property `cross`, see `Keys.Allows.cross`.

For the property `rich` we use the union bound. A large set of vectors contains two sets `L` and `R`
such that the differences `y - x` with `x ∈ L` and `y ∈ R` are all different, even up to sign
(`Keys.exists_distinctDifferences`). So the keys of these directions can be chosen independently.
Since every pair is allowed by at least one key, there are only few choices of the keys for which
none of the pairs between `L` and `R` is allowed (`Keys.exists_keys`).
-/

@[expose] public section

open Finset Filter

namespace SixCycle

open Geo

namespace Keys

variable {P I J Q B : Type} {E k : ℕ}

/-! ### Maps with few collisions -/

/-- A family of maps `h a` such that for any two different elements `x` and `y` at most `k` of the
maps have the same value at `x` and `y`. -/
def FewCollisions {A : Type} (h : A → Q → B) (k : ℕ) : Prop :=
  ∀ x y, x ≠ y → ∃ s : Finset A, #s ≤ k ∧ ∀ a, h a x = h a y → a ∈ s

/-- There is a family with few collisions if `|Q| ^ 2 * 2 ^ |A| < |B| ^ k`. This follows from the
union bound over all pairs of elements of `Q` and all sets of `k` elements of `A`. -/
theorem exists_fewCollisions {A : Type} [Fintype A] [Fintype Q] [Fintype B] [Nonempty B]
    (hcost : Fintype.card Q ^ 2 * 2 ^ Fintype.card A < Fintype.card B ^ k) :
    ∃ h : A → Q → B, FewCollisions h k := by
  classical
  let C := (Q × Q) × {s : Finset A // #s = k}
  let elt (c : C) (i : Fin k) : A := (c.2.1.equivFinOfCardEq c.2.2).symm i
  have hC : Fintype.card C * 1 ^ Fintype.card (Fin k) <
      Fintype.card B ^ Fintype.card (Fin k) := by
    rw [one_pow, mul_one, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, ← sq]
    exact (Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq
      (Fintype.card_finset))).trans_lt hcost
  obtain ⟨f, hf⟩ := ErdosHajnal.UnionBound.exists_avoiding 1
    (fun (c : C) i => (elt c i, c.1.1)) (fun c f i => {f (elt c i, c.1.2)}) hC
  refine ⟨fun a x => f (a, x), fun x y hxy => ⟨univ.filter fun a => f (a, x) = f (a, y), ?_,
    fun a ha => mem_filter.mpr ⟨mem_univ a, ha⟩⟩⟩
  by_contra! hk
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq hk.le
  refine hf ((x, y), ⟨s, hcard⟩) ⟨fun i j hij => ?_, fun g hg => funext fun i => ?_,
    fun i => (card_singleton _).le, fun i => ?_⟩
  · exact (s.equivFinOfCardEq hcard).symm.injective (Subtype.ext (congrArg Prod.fst hij))
  · refine congrArg _ (hg _ ?_)
    rintro ⟨j, hj⟩
    exact hxy (congrArg Prod.snd hj)
  · exact mem_singleton.mpr (mem_filter.mp (hs (Subtype.prop _))).2

/-- The map `h a` identifies a changed value of `x` and `y`: for some `j` the entries `x j` and
`y j` are different, but they have the same image. -/
def Identifies {A : Type} (h : A → Q → B) (x y : J → Q) (a : A) : Prop :=
  ∃ j, x j ≠ y j ∧ h a (x j) = h a (y j)

/-- At most `|J| * k` of the maps identify a changed value of `x` and `y`. -/
theorem FewCollisions.identifies {A : Type} [Fintype J] {h : A → Q → B} (hh : FewCollisions h k)
    (x y : J → Q) :
    ∃ s : Finset A, #s ≤ Fintype.card J * k ∧ ∀ a, Identifies h x y a → a ∈ s := by
  classical
  have hj (j : J) : ∃ s : Finset A, #s ≤ k ∧
      (x j ≠ y j → ∀ a, h a (x j) = h a (y j) → a ∈ s) := by
    by_cases e : x j = y j
    · exact ⟨∅, Nat.zero_le _, fun ne => (ne e).elim⟩
    · obtain ⟨s, hs, hs'⟩ := hh _ _ e
      exact ⟨s, hs, fun _ => hs'⟩
  choose s hs hmem using hj
  exact ⟨univ.biUnion s, card_biUnion_le_card_mul univ s k fun j _ => hs j,
    fun a ⟨j, hne, he⟩ => mem_biUnion.mpr ⟨j, mem_univ j, hmem j hne a he⟩⟩

/-! ### Keys -/

/-- The indices of the first family of maps. -/
abbrev FirstIndex (k : ℕ) := Fin (k * k + 1)

/-- The indices of the second family of maps: all sets of at most `k` indices of the first
family. -/
abbrev SecondIndex (k : ℕ) := {s : Finset (FirstIndex k) // #s ≤ k}

instance (k : ℕ) : Nonempty (SecondIndex k) := ⟨⟨∅, Nat.zero_le _⟩⟩

/-- For at most `k` indices of the second family there is an index of the first family that is in
none of them. -/
theorem exists_firstIndex_notMem {S : Finset (SecondIndex k)} (hS : #S ≤ k) :
    ∃ a : FirstIndex k, ∀ b ∈ S, a ∉ b.1 := by
  classical
  have hcard : #(S.biUnion Subtype.val) < #(univ : Finset (FirstIndex k)) := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le ((card_biUnion_le_card_mul S _ k fun b _ => b.2).trans
      (Nat.mul_le_mul_right k hS))
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨a, fun b hb hab => ha (mem_biUnion.mpr ⟨b, hb, hab⟩)⟩

/-- A key consists of an index of each of the two families of maps and of the images of a record
under the two maps with these indices. -/
abbrev Key (I B : Type) (k : ℕ) := FirstIndex k × SecondIndex k × (I → B) × (I → B)

/-- The key `(a, b, z₁, z₂)` allows the pair with the record `s` and the vectors `x` and `y` if the
images of `s` under `h₁ a` and `h₂ b` are `z₁` and `z₂`, and if the following holds: `b` contains
the index of every map of the first family that identifies a changed value of `x` and `y`, and no
index of a map of the second family with this property contains `a`. -/
def Allows (h₁ : FirstIndex k → Q → B) (h₂ : SecondIndex k → Q → B) :
    Key I B k → (I → Q) → (J → Q) → (J → Q) → Prop
  | (a, b, z₁, z₂), s, x, y => (∀ i, h₁ a (s i) = z₁ i) ∧ (∀ i, h₂ b (s i) = z₂ i) ∧
    (∀ a', Identifies h₁ x y a' → a' ∈ b.1) ∧ ∀ b', Identifies h₂ x y b' → a ∉ b'.1

section Allows

variable {h₁ : FirstIndex k → Q → B} {h₂ : SecondIndex k → Q → B} {κ κ' : Key I B k}
  {s s' r r' : I → Q} {x y x' y' v w v' w' : J → Q}

theorem Allows.symm (h : Allows h₁ h₂ κ s x y) : Allows h₁ h₂ κ s y x :=
  ⟨h.1, h.2.1, fun a ⟨j, hne, he⟩ => h.2.2.1 a ⟨j, hne.symm, he.symm⟩,
    fun b ⟨j, hne, he⟩ => h.2.2.2 b ⟨j, hne.symm, he.symm⟩⟩

/-- The property `cross`. Consider two pairs allowed by the key `κ` and two pairs allowed by the key
`κ'`. It is impossible that the records of the first two pairs contain the ends of a changed value
of the third pair, and that the records of the last two pairs contain the ends of a changed value of
the first pair. Otherwise let `a` be the first index in `κ` and `b` the second index in `κ'`. The
records of the first two pairs have the same image under `h₁ a`. So this map identifies a changed
value of the third pair, and hence `a ∈ b`. In the same way `h₂ b` identifies a changed value of the
first pair, and hence `a ∉ b`. -/
theorem Allows.cross (h : Allows h₁ h₂ κ s x y) (h' : Allows h₁ h₂ κ s' x' y')
    (g : Allows h₁ h₂ κ' r v w) (g' : Allows h₁ h₂ κ' r' v' w')
    (hs : Meet s s' v w) (hr : Meet r r' x y) : False := by
  obtain ⟨i, j, hi, hi', hj⟩ := hs
  obtain ⟨l, m, hl, hl', hm⟩ := hr
  refine h.2.2.2 κ'.2.1 ⟨m, hm, ?_⟩ (g.2.2.1 κ.1 ⟨j, hj, ?_⟩)
  · rw [← hl, ← hl']
    exact (g.2.1 l).trans (g'.2.1 l).symm
  · rw [← hi, ← hi']
    exact (h.1 i).trans (h'.1 i).symm

end Allows

/-- If the two families of maps have few collisions, then every pair is allowed by some key. -/
theorem exists_allows [Fintype J] {m : ℕ} {h₁ : FirstIndex (Fintype.card J * m) → Q → B}
    {h₂ : SecondIndex (Fintype.card J * m) → Q → B} (hh₁ : FewCollisions h₁ m)
    (hh₂ : FewCollisions h₂ m) (s : I → Q) (x y : J → Q) : ∃ κ, Allows h₁ h₂ κ s x y := by
  obtain ⟨S₁, hS₁, hmem₁⟩ := hh₁.identifies x y
  obtain ⟨S₂, hS₂, hmem₂⟩ := hh₂.identifies x y
  obtain ⟨a, ha⟩ := exists_firstIndex_notMem hS₂
  exact ⟨(a, ⟨S₁, hS₁⟩, fun i => h₁ a (s i), fun i => h₂ ⟨S₁, hS₁⟩ (s i)),
    fun _ => rfl, fun _ => rfl, hmem₁, fun b hb => ha b (hmem₂ b hb)⟩

/-! ### Two sets with different differences -/

/-- The sets `L` and `R` are disjoint, and the differences `y - x` with `x ∈ L` and `y ∈ R` are all
different, even up to sign. -/
def DistinctDifferences (L R : Finset (Dir E)) : Prop :=
  Disjoint L R ∧ ∀ x ∈ L, ∀ y ∈ R, ∀ u ∈ L, ∀ v ∈ R,
    y - x = v - u ∨ y - x = -(v - u) → x = u ∧ y = v

/-- We can add an element of `X` to `R` if `X` is large. The new element only has to avoid the
elements of `L` and `R` and all vectors `(x + u) / 2`, `x + y - u` and `x + u - y` with `x, u ∈ L`
and `y ∈ R`. -/
theorem DistinctDifferences.exists_insert {X L R : Finset (Dir E)} (h : DistinctDifferences L R)
    (hR : R ⊆ X) (hX : #L + #R + #L * #L + #L * #L * #R + #L * #L * #R < #X) :
    ∃ R' ⊆ X, #R' = #R + 1 ∧ DistinctDifferences L R' := by
  classical
  let M : Finset (Dir E) := (L ×ˢ L).image fun p i => (p.1 i + p.2 i) / 2
  let S : Finset (Dir E) := ((L ×ˢ L) ×ˢ R).image fun p => p.1.1 + p.2 - p.1.2
  let S' : Finset (Dir E) := ((L ×ˢ L) ×ˢ R).image fun p => p.1.1 + p.1.2 - p.2
  have hM : #M ≤ #L * #L := card_image_le.trans_eq (card_product ..)
  have hS : #S ≤ #L * #L * #R := card_image_le.trans_eq (by rw [card_product, card_product])
  have hS' : #S' ≤ #L * #L * #R := card_image_le.trans_eq (by rw [card_product, card_product])
  have hcard : #(L ∪ R ∪ M ∪ S ∪ S') < #X := by
    have h₁ := card_union_le (L ∪ R ∪ M ∪ S) S'
    have h₂ := card_union_le (L ∪ R ∪ M) S
    have h₃ := card_union_le (L ∪ R) M
    have h₄ := card_union_le L R
    omega
  obtain ⟨z, hz, hbad⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [mem_union, not_or] at hbad
  obtain ⟨⟨⟨⟨hzL, hzR⟩, hzM⟩, hzS⟩, hzS'⟩ := hbad
  have hne : ∀ x ∈ L, ∀ u ∈ L, ∀ y ∈ R, ¬ (z - x = y - u ∨ z - x = -(y - u)) := by
    rintro x hx u hu y hy (e | e)
    · refine hzS (mem_image.mpr ⟨((x, u), y), by simp [hx, hu, hy], ?_⟩)
      rw [add_sub_assoc, ← e, add_sub_cancel]
    · refine hzS' (mem_image.mpr ⟨((x, u), y), by simp [hx, hu, hy], ?_⟩)
      rw [add_sub_assoc, ← neg_sub y u, ← e, add_sub_cancel]
  refine ⟨insert z R, insert_subset hz hR, card_insert_of_notMem hzR,
    disjoint_insert_right.mpr ⟨hzL, h.1⟩, fun x hx y hy u hu v hv e => ?_⟩
  rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hv with rfl | hv'
  · rcases e with e | e
    · exact ⟨sub_right_inj.mp e, rfl⟩
    · refine (hzM (mem_image.mpr ⟨(x, u), by simp [hx, hu], funext fun i => ?_⟩)).elim
      have := congrFun e i
      simp only [Pi.sub_apply, Pi.neg_apply] at this ⊢
      linarith
  · exact (hne x hx u hu v hv' e).elim
  · refine (hne u hu x hx y hy' (e.imp Eq.symm fun e => ?_)).elim
    rw [e, neg_neg]
  · exact h.2 x hx y hy' u hu v hv' e

/-- A set of more than `2 * n + n ^ 2 + 2 * n ^ 3` vectors contains two sets `L` and `R` of `n`
elements with `DistinctDifferences L R`. We take an arbitrary set `L` and choose the elements of `R`
one after another. -/
theorem exists_distinctDifferences {X : Finset (Dir E)} {n : ℕ}
    (hX : 2 * n + n ^ 2 + 2 * n ^ 3 < #X) :
    ∃ L ⊆ X, ∃ R ⊆ X, #L = n ∧ #R = n ∧ DistinctDifferences L R := by
  obtain ⟨L, hL, hLn⟩ := exists_subset_card_eq (show n ≤ #X by omega)
  have h : ∀ j ≤ n, ∃ R ⊆ X, #R = j ∧ DistinctDifferences L R := by
    intro j hj
    induction j with
    | zero => exact ⟨∅, empty_subset _, card_empty, by simp [DistinctDifferences]⟩
    | succ j ih =>
      obtain ⟨R, hR, rfl, hLR⟩ := ih (Nat.le_of_succ_le hj)
      refine hLR.exists_insert hR (lt_of_le_of_lt ?_ hX)
      rw [hLn]
      have := Nat.mul_le_mul_left (n * n) (Nat.le_of_succ_le hj)
      calc
        _ ≤ n + n + n * n + n * n * n + n * n * n := by omega
        _ = _ := by ring
  obtain ⟨R, hR, hRn, hLR⟩ := h n le_rfl
  exact ⟨L, hL, R, hR, hLn, hRn, hLR⟩

/-! ### The choice of the keys -/

/-- The pairs of elements of `U` with the difference `w` or `-w`. We assign the keys to these sets
instead of the vectors `w`, since there are only finitely many of them. -/
noncomputable def parallelPairs (U : Finset (Dir E)) (w : Dir E) : Finset (↥U × ↥U) := by
  classical
  exact univ.filter fun z => z.2.1 - z.1.1 = w ∨ z.2.1 - z.1.1 = -w

theorem parallelPairs_neg (U : Finset (Dir E)) (w : Dir E) :
    parallelPairs U (-w) = parallelPairs U w := by
  simp only [parallelPairs, neg_neg, or_comm]

theorem eq_or_eq_neg_of_parallelPairs_eq {U : Finset (Dir E)} {x y w : Dir E} (hx : x ∈ U)
    (hy : y ∈ U) (h : parallelPairs U (y - x) = parallelPairs U w) :
    y - x = w ∨ y - x = -w := by
  classical
  have hxy : (⟨x, hx⟩, ⟨y, hy⟩) ∈ parallelPairs U (y - x) :=
    mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  rw [h] at hxy
  exact (mem_filter.mp hxy).2

/-- The data in the union bound for the keys: a set of rows, a record, and two sequences of `n`
elements of `U` together with a vector of values for each of these elements. -/
abbrev Config (P I J Q : Type) (U : Finset (Dir E)) (n : ℕ) :=
  P × (I → Q) × (Fin n → ↥U × (J → Q)) × (Fin n → ↥U × (J → Q))

theorem exists_enumeration {X : Finset (Dir E)} {n : ℕ} (hX : #X = n) :
    ∃ g : Fin n → Dir E, Function.Injective g ∧ ∀ i, g i ∈ X :=
  ⟨fun i => (X.equivFinOfCardEq hX).symm i, Subtype.val_injective.comp (Equiv.injective _),
    fun _ => Subtype.prop _⟩

/-- **The choice of the keys.** Let `K` be the set of keys, and suppose that every pair is allowed
by at least one key. If there are fewer than `(1 - 1 / |K|) ^ (-n ^ 2)` choices of the data in
`Config`, then we can choose a key for every `p` and every direction, the same one for `w` and `-w`,
such that the property `rich` holds. -/
theorem exists_keys {K : Type} [Fintype P] [Fintype I] [Fintype J] [Fintype Q] [Fintype K]
    [Nonempty K] [DecidableEq I] [DecidableEq J] {U : Finset (Dir E)} {n : ℕ}
    {allow : K → (I → Q) → (J → Q) → (J → Q) → Prop} (hallow : ∀ s x y, ∃ κ, allow κ s x y)
    (hk : 2 * n + n ^ 2 + 2 * n ^ 3 < k)
    (hcost : Fintype.card (Config P I J Q U n) * (Fintype.card K - 1) ^ (n * n) <
      Fintype.card K ^ (n * n)) :
    ∃ key : P → Dir E → K, (∀ p w, key p (-w) = key p w) ∧
      ∀ (p : P) (s : I → Q) (X : Finset (Dir E)) (f : Dir E → J → Q), X ⊆ U → k ≤ #X →
        ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ allow (key p (y - x)) s (f x) (f y) := by
  classical
  choose good hgood using hallow
  obtain ⟨g, hg⟩ := ErdosHajnal.UnionBound.exists_avoiding (Fintype.card K - 1)
    (fun (c : Config P I J Q U n) (i : Fin n × Fin n) =>
      (c.1, parallelPairs U ((c.2.2.2 i.2).1.1 - (c.2.2.1 i.1).1.1)))
    (fun c _ i => univ.erase (good c.2.1 (c.2.2.1 i.1).2 (c.2.2.2 i.2).2))
    (by rwa [Fintype.card_prod (Fin n), Fintype.card_fin])
  refine ⟨fun p w => g (p, parallelPairs U w),
    fun p w => congrArg (fun z => g (p, z)) (parallelPairs_neg U w), ?_⟩
  intro p s X f hX hcard
  obtain ⟨L, hL, R, hR, hLn, hRn, hdisj, hdiff⟩ := exists_distinctDifferences (hk.trans_le hcard)
  obtain ⟨l, hl, hlL⟩ := exists_enumeration hLn
  obtain ⟨m, hm, hmR⟩ := exists_enumeration hRn
  by_contra! hno
  refine hg (p, s, fun i => (⟨l i, hX (hL (hlL i))⟩, f (l i)),
    fun i => (⟨m i, hX (hR (hmR i))⟩, f (m i))) ⟨?_, fun _ _ => rfl, fun i => ?_, fun i => ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hij
    obtain ⟨h, h'⟩ := hdiff _ (hlL i) _ (hmR j) _ (hlL i') _ (hmR j')
      (eq_or_eq_neg_of_parallelPairs_eq (hX (hL (hlL i))) (hX (hR (hmR j)))
        (congrArg Prod.snd hij))
    exact Prod.ext (hl h) (hm h')
  · rw [card_erase_of_mem (mem_univ _), card_univ]
  · refine mem_erase.mpr ⟨fun he => ?_, mem_univ _⟩
    refine hno _ (hL (hlL i.1)) _ (hR (hmR i.2))
      (fun e => disjoint_left.mp hdisj (hlL i.1) (e ▸ hmR i.2)) ?_
    exact he ▸ hgood s (f (l i.1)) (f (m i.2))

/-- The construction of the allowed pairs from two families of maps with few collisions and from the
choice of the keys. -/
theorem nonempty_allowedPairs [Fintype P] [Fintype I] [Fintype J] [Fintype Q] [Fintype B]
    [Nonempty B] [DecidableEq I] [DecidableEq J] {U : Finset (Dir E)} {m n : ℕ}
    (h₁ : Fintype.card Q ^ 2 * 2 ^ Fintype.card (FirstIndex (Fintype.card J * m)) <
      Fintype.card B ^ m)
    (h₂ : Fintype.card Q ^ 2 * 2 ^ Fintype.card (SecondIndex (Fintype.card J * m)) <
      Fintype.card B ^ m)
    (hk : 2 * n + n ^ 2 + 2 * n ^ 3 < k)
    (hcost : Fintype.card (Config P I J Q U n) *
      (Fintype.card (Key I B (Fintype.card J * m)) - 1) ^ (n * n) <
        Fintype.card (Key I B (Fintype.card J * m)) ^ (n * n)) :
    Nonempty (AllowedPairs P I J (Dir E) Q U k) := by
  obtain ⟨f₁, hf₁⟩ := exists_fewCollisions h₁
  obtain ⟨f₂, hf₂⟩ := exists_fewCollisions h₂
  obtain ⟨key, hneg, hrich⟩ := exists_keys (exists_allows hf₁ hf₂) hk hcost
  exact ⟨{
    ok := fun p w => Allows f₁ f₂ (key p w)
    symm := fun h => by
      rw [hneg]
      exact h.symm
    cross := Allows.cross
    rich := hrich }⟩

/-! ### Estimates -/

/-- If `|P| ≤ q` and `|U| ≤ q ^ 2`, where `q = |Q|`, then there are at most `q ^ (c * n)` choices of
the data in `Config`, where `c = |I| + 2 * |J| + 5`. -/
theorem card_config_le [Fintype P] [Fintype I] [Fintype J] [Fintype Q] [DecidableEq I]
    [DecidableEq J] {U : Finset (Dir E)} {n : ℕ} (hQ : 0 < Fintype.card Q) (hn : 0 < n)
    (hP : Fintype.card P ≤ Fintype.card Q) (hU : #U ≤ Fintype.card Q ^ 2) :
    Fintype.card (Config P I J Q U n) ≤
      Fintype.card Q ^ ((Fintype.card I + 2 * Fintype.card J + 5) * n) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  generalize Fintype.card Q = q at *
  generalize Fintype.card I = i
  generalize Fintype.card J = j
  calc
    _ ≤ q * (q ^ i * ((q ^ 2 * q ^ j) ^ n * (q ^ 2 * q ^ j) ^ n)) := by gcongr
    _ = q ^ (i + 1 + 2 * (2 + j) * n) := by ring
    _ ≤ _ := Nat.pow_le_pow_right hQ (by linarith [Nat.le_mul_of_pos_right (i + 1) hn])

/-- The inequality `m * (1 - 1 / z) ^ (m * z) < 1`. -/
theorem mul_pred_pow_lt {z : ℕ} (hz : 0 < z) (m : ℕ) :
    m * (z - 1) ^ (m * z) < z ^ (m * z) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one.mpr hz
  have h (n : ℕ) : n * x ^ n ≤ x * (x + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = n * x ^ n * x + x ^ n * x := by ring
        _ ≤ x * (x + 1) ^ n * x + (x + 1) ^ n * x := by gcongr; exact Nat.le_succ x
        _ = _ := by ring
  refine Nat.lt_of_mul_lt_mul_left (a := x + 1) ?_
  calc
    _ = m * (x + 1) * x ^ (m * (x + 1)) := by rw [Nat.add_sub_cancel]; ring
    _ ≤ x * (x + 1) ^ (m * (x + 1)) := h _
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self x) (Nat.pow_pos (Nat.succ_pos x))

/-- If `r * z * s ≤ m` and `s > 0`, then `r ^ s * (1 - 1 / z) ^ m < 1`. -/
theorem pow_mul_pred_pow_lt {r z s m : ℕ} (hz : 0 < z) (hs : 0 < s) (h : r * z * s ≤ m) :
    r ^ s * (z - 1) ^ m < z ^ m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_add z, ← mul_assoc, pow_mul, pow_mul z, ← mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (mul_pred_pow_lt hz r) hs.ne')
    (Nat.pow_le_pow_left (Nat.sub_le z 1) _) (Nat.pow_pos hz)

theorem sq_mul_two_pow_lt {r m : ℕ} (hE : 0 < E) (hr : 2 ^ m < r) :
    (r ^ E) ^ 2 * 2 ^ m < r ^ (3 * E) := by
  have hr₀ : 0 < r := Nat.zero_lt_of_lt hr
  calc
    _ < (r ^ E) ^ 2 * r ^ E :=
      Nat.mul_lt_mul_of_pos_left (hr.trans_le (Nat.le_self_pow hE.ne' r)) (by positivity)
    _ = _ := by ring

theorem lt_pow_five {n : ℕ} (hn : 2 ≤ n) : 2 * n + n ^ 2 + 2 * n ^ 3 < n ^ 5 := by
  have h (i : ℕ) : 2 * n ^ i ≤ n ^ (i + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hn
  have h₁ : 2 * n ≤ n ^ 2 := by simpa only [pow_one] using h 1
  have h₂ : 2 * n ^ 2 ≤ n ^ 3 := h 2
  have h₃ : 2 * n ^ 3 ≤ n ^ 4 := h 3
  have h₄ : 2 * n ^ 4 ≤ n ^ 5 := h 4
  omega

end Keys

/-- **Existence of the allowed pairs.** Let `E = 1000 * D * e` and `q = r ^ E`. If `D * e` is larger
than the number of entries of a record, then for every sufficiently large `r` there are allowed
pairs with the properties `cross` and `rich`, where `rich` holds for all sets of at least
`r ^ (50 * D * e) = q ^ (1 / 20)` elements of `Geo.pivots D E r`. -/
theorem exists_allowedPairs (P I J : Type) [Fintype P] [Fintype I] [Fintype J] {D E e : ℕ}
    (hE : E = 1000 * D * e) (hi : Fintype.card I + 1 ≤ D * e) :
    ∀ᶠ r : ℕ in atTop, Nonempty (AllowedPairs P I J (Dir E) (Grid E r) (pivots D E r)
      (r ^ (50 * D * e))) := by
  classical
  have hE₀ : 0 < E := by rw [hE, Nat.mul_assoc]; omega
  -- the constants that do not depend on `r`
  let k := Fintype.card J * (3 * E)
  let a := Fintype.card (Keys.FirstIndex k)
  let b := Fintype.card (Keys.SecondIndex k)
  let c := E * (Fintype.card I + 2 * Fintype.card J + 5)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop D,
    eventually_ge_atTop (Fintype.card P), eventually_gt_atTop (2 ^ a),
    eventually_gt_atTop (2 ^ b), eventually_ge_atTop (a * b * c)] with r hr hD hP ha hb hc
  have hr₀ : 0 < r := Nat.zero_lt_of_lt hr
  have hrE : r ≤ r ^ E := Nat.le_self_pow hE₀.ne' r
  have : Nonempty (Fin r) := ⟨⟨0, hr₀⟩⟩
  -- the number of elements of the sets `L` and `R`
  let n := r ^ (10 * (D * e))
  have hn : 2 ≤ n := hr.trans (Nat.le_self_pow (by omega) r)
  refine Keys.nonempty_allowedPairs (B := Fin r) (m := 3 * E) (n := n) ?_ ?_ ?_ ?_
  · rw [card_grid, Fintype.card_fin r]
    exact Keys.sq_mul_two_pow_lt hE₀ ha
  · rw [card_grid, Fintype.card_fin r]
    exact Keys.sq_mul_two_pow_lt hE₀ hb
  · have hk : r ^ (50 * D * e) = n ^ 5 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hk]
    exact Keys.lt_pow_five hn
  · have hU : #(pivots D E r) ≤ Fintype.card (Grid E r) ^ 2 := by
      rw [card_grid, sq]
      exact (card_pivots_le D E r).trans (Nat.mul_le_mul_right _ (hD.trans hrE))
    have hconfig := Keys.card_config_le (P := P) (I := I) (J := J) (by rw [card_grid]; positivity)
      (Nat.zero_lt_of_lt hn) (by rw [card_grid]; exact hP.trans hrE) hU
    refine (Nat.mul_le_mul_right _ hconfig).trans_lt ?_
    rw [card_grid, ← pow_mul, ← Nat.mul_assoc]
    refine Keys.pow_mul_pred_pow_lt Fintype.card_pos (by positivity) ?_
    rw [← Nat.mul_assoc]
    refine Nat.mul_le_mul_right n ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin r]
    calc
      _ = r * (a * b * c) * (r ^ Fintype.card I * r ^ Fintype.card I) := by ring
      _ ≤ r * r * (r ^ Fintype.card I * r ^ Fintype.card I) := by gcongr
      _ = r ^ (2 + 2 * Fintype.card I) := by ring
      _ ≤ n := Nat.pow_le_pow_right hr₀ (by omega)

end SixCycle
