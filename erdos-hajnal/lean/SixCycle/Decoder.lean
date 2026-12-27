module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Function.DependsOn
public import SixCycle.Blocks
import Mathlib.Algebra.Order.Chebyshev
import SixCycle.Entropy

/-!
# The choice of the maps `π_u`

The map `π_u` of a block `u` assigns a set of rows to every set of blocks of the next level in `u`.
Let `P` and `C` be two consecutive levels. Suppose that some blocks `u ∈ P` contain `n` blocks
`v_{u,i} ∈ C` each, and that sets `Z_{u,i}` of positions are given such that `v_{u,i}` is contained
in a set `S₀` and in all of these sets except `Z_{u,i}` (`OmitData`). We show that one choice of the
maps `π_u` serves all such data and all sets of rows `Q`: one can intersect `S₀` with some of the
sets `Z_{u,i}` such that `π_u ({v ∈ C | v ⊆ S ∩ u}) = Q` holds for the intersection `S` and all the
given blocks `u` (`OmitData.Works`, `Partitions.exists_decoder`).

Since `v_{u,i} ⊆ S` if and only if `Z_{u,i}` was not used, different choices of these sets give
different arguments of the maps. By a second moment estimate, at least half of all maps admit a good
choice in a given batch of choices. There are many batches, which read different values of the maps,
so very few maps fail in all of them, and a union bound over all data finishes the proof.
-/

@[expose] public section

open Finset

namespace SixCycle

/-! ### Counting maps -/

namespace MapCount

open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

/-- The number of maps `I → V` with the property `f`. -/
noncomputable def count (f : (I → V) → Prop) : ℕ := #{d | f d}

theorem count_eq_card {f : (I → V) → Prop} {s : Finset (I → V)} (h : ∀ d, d ∈ s ↔ f d) :
    count f = #s := by
  rw [count]
  congr 1
  ext d
  simp [h]

theorem count_eq_sum (f : (I → V) → Prop) [DecidablePred f] :
    count f = ∑ d, if f d then 1 else 0 := by
  rw [count_eq_card (s := {d | f d}) (by simp), card_filter]

theorem count_mono {f g : (I → V) → Prop} (h : ∀ d, f d → g d) : count f ≤ count g :=
  card_le_card fun d hd => mem_filter.mpr ⟨mem_univ d, h d (mem_filter.mp hd).2⟩

theorem count_add_count_not (f : (I → V) → Prop) :
    count f + count (fun d => ¬ f d) = Fintype.card (I → V) := by
  rw [count_eq_card (f := fun d => ¬ f d) (s := {d | ¬ f d}) (by simp)]
  exact card_filter_add_card_filter_not _

theorem card_le_sum_count {S : Type} [Fintype S] {f : S → (I → V) → Prop} (h : ∀ d, ∃ s, f s d) :
    Fintype.card (I → V) ≤ ∑ s, count (f s) := by
  refine (card_le_card fun d _ => ?_).trans card_biUnion_le
  obtain ⟨s, hs⟩ := h d
  exact mem_biUnion.mpr ⟨s, mem_univ _, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

/-- Two properties of maps that depend on the values on disjoint sets are independent: the numbers
of maps with the first, with the second and with both properties satisfy the product formula. -/
theorem count_and_mul {A B : Finset I} {f g : (I → V) → Prop} (hf : DependsOn f A)
    (hg : DependsOn g B) (hAB : Disjoint A B) :
    count (fun d => f d ∧ g d) * Fintype.card (I → V) = count f * count g := by
  let swap (z : (I → V) × (I → V)) := (B.piecewise z.2 z.1, B.piecewise z.1 z.2)
  have hswap : Function.Involutive swap := fun z => by
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ B <;> simp [swap, h]
  rw [count, count, count, ← card_univ, ← card_product, ← card_product]
  refine card_equiv hswap.toPerm fun z => ?_
  have h₁ : f z.1 = f (swap z).1 := hf fun i hi =>
    (B.piecewise_eq_of_notMem _ _ (disjoint_left.mp hAB hi)).symm
  have h₂ : g z.1 = g (swap z).2 := hg fun i hi => (B.piecewise_eq_of_mem _ _ hi).symm
  simp [h₁, h₂]

/-- The maps with the value `p` on all of `A` are a proportion `|V| ^ (-|A|)` of all maps. -/
theorem count_prescribed_mul (A : Finset I) (p : V) :
    count (fun d : I → V => ∀ i ∈ A, d i = p) * Fintype.card V ^ #A = Fintype.card (I → V) := by
  have h : ({d | ∀ i ∈ A, d i = p} : Finset (I → V)) =
      Fintype.piFinset fun i => if i ∈ A then {p} else univ := by
    ext d
    simp only [mem_filter_univ, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    split <;> simp [*]
  calc
    _ = (∏ i, #(if i ∈ A then {p} else (univ : Finset V))) *
        ∏ i, if i ∈ A then Fintype.card V else 1 := by simp [count, h]
    _ = ∏ _i : I, Fintype.card V := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by split <;> simp
    _ = _ := by simp

/-- Suppose that every property `bad b` holds for at most half of all maps, and that these
properties depend on the values on pairwise disjoint sets. Then at most a proportion `2 ^ (-|t|)` of
all maps has the property `bad b` for every `b ∈ t`. -/
theorem two_pow_mul_count_le [Nonempty V] {B : Type} (t : Finset B)
    {bad : B → (I → V) → Prop} {keys : B → Finset I} (hbad : ∀ b, DependsOn (bad b) (keys b))
    (hkeys : ∀ b b', b ≠ b' → Disjoint (keys b) (keys b'))
    (hhalf : ∀ b, 2 * count (bad b) ≤ Fintype.card (I → V)) :
    2 ^ #t * count (fun d => ∀ b ∈ t, bad b d) ≤ Fintype.card (I → V) := by
  induction t using Finset.induction_on with
  | empty => simp [count]
  | @insert b t hbt ih =>
    have hdep : DependsOn (fun d => ∀ i ∈ t, bad i d) (t.biUnion keys) := fun x y h =>
      forall_congr fun i => forall_congr fun hi =>
        hbad i fun j hj => h j (mem_biUnion.mpr ⟨i, hi, hj⟩)
    have hdisj : Disjoint (keys b) (t.biUnion keys) :=
      (disjoint_biUnion_right _ _ _).mpr fun i hi => hkeys b i fun he => hbt (he ▸ hi)
    have h : count (fun d => ∀ i ∈ insert b t, bad i d) * Fintype.card (I → V) =
        count (bad b) * count (fun d => ∀ i ∈ t, bad i d) := by
      simpa only [forall_mem_insert] using count_and_mul (hbad b) hdep hdisj
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I → V))
    rw [card_insert_of_notMem hbt, pow_succ, mul_assoc, h]
    calc
      _ = 2 * count (bad b) * (2 ^ #t * count fun d => ∀ i ∈ t, bad i d) := by ring
      _ ≤ _ := Nat.mul_le_mul (hhalf b) ih

theorem pow_le_double {c p n : ℕ} (hc : 4 * p * (n + 1) < c) : (c + p) ^ n ≤ 2 * c ^ n := by
  have hp : 2 * p * n ≤ c := by
    rw [Nat.mul_add, Nat.mul_one] at hc
    have : 4 * p * n = 2 * (2 * p * n) := by ring
    omega
  have h (t : ℕ) (ht : t ≤ n) : c * (c + p) ^ t ≤ (c + 2 * p * t) * c ^ t := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht' : 2 * p * t ≤ c := (Nat.mul_le_mul_left _ (Nat.le_of_succ_le ht)).trans hp
      calc
        _ = c * (c + p) ^ t * (c + p) := by ring
        _ ≤ (c + 2 * p * t) * c ^ t * (c + p) :=
          Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le ht))
        _ = (c * c + 2 * p * t * c + c * p + p * (2 * p * t)) * c ^ t := by ring
        _ ≤ (c * c + 2 * p * t * c + c * p + p * c) * c ^ t :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left p ht') _)
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt hc)
  calc
    _ ≤ _ := h n le_rfl
    _ ≤ (c + c) * c ^ n := Nat.mul_le_mul_right _ (Nat.add_le_add_left hp _)
    _ = _ := by ring

/-! ### The second moment

A *choice* is a map `x : A → C`. It reads a map `d : I → V` at the arguments `k x u` with `u ∈ A`,
and it is good for `d` if all the values that it reads are equal to a given value `p`. -/

variable {A C : Type} [Fintype A] {k : (A → C) → A → I}

/-- The argument `k x u` determines `u` and the value `x u` of the choice. -/
def Separates (k : (A → C) → A → I) : Prop :=
  ∀ x y u v, k x u = k y v → u = v ∧ x u = y v

/-- The arguments at which the choice `x` reads a map. -/
def args (k : (A → C) → A → I) (x : A → C) : Finset I := univ.image (k x)

/-- The choice `x` is good for the map `d`: all the values that it reads are equal to `p`. -/
def Good (k : (A → C) → A → I) (p : V) (x : A → C) (d : I → V) : Prop :=
  ∀ i ∈ args k x, d i = p

omit [Fintype I] in
theorem card_args (hk : Separates k) (x : A → C) : #(args k x) = Fintype.card A := by
  rw [args, card_image_of_injective, card_univ]
  exact fun u v h => (hk x x u v h).1

omit [Fintype I] in
/-- Two choices `x` and `y` read a common argument only at an element `u` with `x u = y u`. -/
theorem card_args_inter_le (hk : Separates k) (x y : A → C) :
    #(args k x ∩ args k y) ≤ #{u | x u = y u} := by
  refine le_trans (card_le_card fun i hi => ?_) (card_image_le (f := k x))
  obtain ⟨hx, hy⟩ := mem_inter.mp hi
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  obtain ⟨v, _, hv⟩ := mem_image.mp hy
  obtain ⟨rfl, he⟩ := hk x y u v hv.symm
  exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

/-- Every choice is good for a proportion `|V| ^ (-|A|)` of all maps. -/
theorem count_good_mul (hk : Separates k) (p : V) (x : A → C) :
    count (Good k p x) * Fintype.card V ^ Fintype.card A = Fintype.card (I → V) := by
  rw [← card_args hk x]
  exact count_prescribed_mul (args k x) p

/-- Two choices `x` and `y` are both good for at most a proportion `|V| ^ (m - 2 * |A|)` of all
maps, where `m` is the number of elements `u` with `x u = y u`. -/
theorem count_good_and_good_mul_le (hk : Separates k) (p : V) (x y : A → C) :
    count (fun d => Good k p x d ∧ Good k p y d) * (Fintype.card V ^ Fintype.card A) ^ 2 ≤
      Fintype.card (I → V) * Fintype.card V ^ #{u | x u = y u} := by
  have : Nonempty V := ⟨p⟩
  have hc := card_union_add_card_inter (args k x) (args k y)
  rw [card_args hk, card_args hk] at hc
  have h : count (fun d => Good k p x d ∧ Good k p y d) *
      Fintype.card V ^ #(args k x ∪ args k y) = Fintype.card (I → V) := by
    simpa only [Good, forall_mem_union] using count_prescribed_mul (args k x ∪ args k y) p
  rw [sq, ← pow_add, ← hc, pow_add, ← mul_assoc, h]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (card_args_inter_le hk x y))

variable [Fintype C]

theorem sum_pow_card_eq_le (x : A → C) (p : ℕ) :
    ∑ y : A → C, p ^ #{u | x u = y u} ≤ (Fintype.card C + p) ^ Fintype.card A := by
  let g (u : A) (c : C) := 1 + if x u = c then p else 0
  calc
    _ ≤ ∑ y : A → C, ∏ u : A, g u (y u) := by
      refine sum_le_sum fun y _ => ?_
      rw [← prod_const, prod_filter]
      refine prod_le_prod fun u _ => ?_
      by_cases h : x u = y u <;> simp [g, h]
    _ = ∏ u : A, ∑ c : C, g u c := (Fintype.prod_sum g).symm
    _ = _ := by simp [g, sum_add_distrib]

/-- The first moment: the average number of good choices is `|C| ^ |A| * |V| ^ (-|A|)`. -/
theorem sum_card_good_mul (hk : Separates k) (p : V) :
    (∑ d : I → V, #{x | Good k p x d}) * Fintype.card V ^ Fintype.card A =
      Fintype.card (A → C) * Fintype.card (I → V) := by
  simp_rw [card_filter]
  rw [sum_comm, sum_mul]
  simp_rw [← count_eq_sum]
  exact (sum_congr rfl fun x _ => count_good_mul hk p x).trans (by simp)

/-- The second moment: the average of the square of the number of good choices is at most twice the
square of the average number, if `C` is large. -/
theorem sum_card_good_sq_mul_le (hk : Separates k) (p : V)
    (hC : 4 * Fintype.card V * (Fintype.card A + 1) < Fintype.card C) :
    (∑ d : I → V, #{x | Good k p x d} ^ 2) * (Fintype.card V ^ Fintype.card A) ^ 2 ≤
      2 * Fintype.card (A → C) ^ 2 * Fintype.card (I → V) := by
  have h (d : I → V) : #{x | Good k p x d} ^ 2 =
      ∑ x : A → C, ∑ y : A → C, if Good k p x d ∧ Good k p y d then 1 else 0 := by
    rw [sq, card_filter, sum_mul_sum]
    simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp_rw [h]
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _x : A → C, Fintype.card (I → V) * (2 * Fintype.card C ^ Fintype.card A) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm, sum_mul]
      simp_rw [← count_eq_sum]
      calc
        _ ≤ ∑ y : A → C, Fintype.card (I → V) * Fintype.card V ^ #{u | x u = y u} :=
          sum_le_sum fun y _ => count_good_and_good_mul_le hk p x y
        _ ≤ _ := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ ((sum_pow_card_eq_le x _).trans (pow_le_double hC))
    _ = _ := by rw [sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun (α := A)]; ring

/-- If `C` is large, then at most half of all maps have no good choice. This follows from the first
two moments by the Cauchy–Schwarz inequality. -/
theorem two_mul_count_no_good_le (hk : Separates k) (p : V)
    (hC : 4 * Fintype.card V * (Fintype.card A + 1) < Fintype.card C) :
    2 * count (fun d : I → V => ¬ ∃ x, Good k p x d) ≤ Fintype.card (I → V) := by
  have : Nonempty V := ⟨p⟩
  have : Nonempty C := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hC)
  let N (d : I → V) := #{x | Good k p x d}
  have hcs : (∑ d, N d) ^ 2 ≤ count (fun d => ∃ x, Good k p x d) * ∑ d, N d ^ 2 := by
    let s : Finset (I → V) := {d | ∃ x, Good k p x d}
    have h : ∑ d ∈ s, N d = ∑ d, N d := sum_subset (subset_univ s) fun d _ hd => by
      have hd' : ∀ x, ¬ Good k p x d := by simpa [s] using hd
      simp [N, hd']
    rw [count_eq_card (s := s) (by simp [s]), ← h]
    exact sq_sum_le_card_mul_sum_sq.trans
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ s)))
  have h : Fintype.card (I → V) ≤ 2 * count fun d => ∃ x, Good k p x d := by
    have hpos : 0 < Fintype.card (A → C) ^ 2 * Fintype.card (I → V) :=
      Nat.mul_pos (Nat.pow_pos Fintype.card_pos) Fintype.card_pos
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      _ = (Fintype.card (A → C) * Fintype.card (I → V)) ^ 2 := by ring
      _ = (∑ d, N d) ^ 2 * (Fintype.card V ^ Fintype.card A) ^ 2 := by
        rw [← sum_card_good_mul hk p, mul_pow]
      _ ≤ (count (fun d => ∃ x, Good k p x d) * ∑ d, N d ^ 2) *
          (Fintype.card V ^ Fintype.card A) ^ 2 := Nat.mul_le_mul_right _ hcs
      _ ≤ count (fun d => ∃ x, Good k p x d) *
          (2 * Fintype.card (A → C) ^ 2 * Fintype.card (I → V)) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (sum_card_good_sq_mul_le hk p hC)
      _ = _ := by ring
  have := count_add_count_not fun d => ∃ x, Good k p x d
  omega

/-! ### Many batches and the union bound

Now a choice is a map `x : U → B × C`. Its first component is a *batch* `b`, and we only use choices
with the same batch for all `u`. The map `d` is read at the arguments `(u, arg x u)`. -/

variable {U K B : Type} [Fintype U] [Fintype K] [Fintype B]

/-- Let `arg x u` determine `x u` for every `u` in the set `active`. If `C` is large, then for all
but a proportion `2 ^ (-|B|)` of the maps `d` some choice `x` satisfies `d (u, arg x u) = p` for all
active `u`. -/
theorem two_pow_mul_count_fail_le (active : Finset U) (p : V) (arg : (U → B × C) → U → K)
    (harg : ∀ u ∈ active, ∀ x y, arg x u = arg y u → x u = y u)
    (hC : 4 * Fintype.card V * (Fintype.card U + 1) < Fintype.card C) :
    2 ^ Fintype.card B * count (fun d : U × K → V => ¬ ∃ x, ∀ u ∈ active, d (u, arg x u) = p) ≤
      Fintype.card (U × K → V) := by
  have : Nonempty V := ⟨p⟩
  have : Nonempty C := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hC)
  let extend (b : B) (x : active → C) (u : U) : B × C :=
    (b, if hu : u ∈ active then x ⟨u, hu⟩ else Classical.arbitrary C)
  let k (b : B) (x : active → C) (u : active) : U × K := (u, arg (extend b x) u)
  have hk {b b' : B} {x y : active → C} {u v : active} (h : k b x u = k b' y v) :
      b = b' ∧ u = v ∧ x u = y v := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain rfl : u = v := Subtype.ext h₁
    simpa [extend, u.property] using harg u u.property (extend b x) (extend b' y) h₂
  let keys (b : B) := univ.biUnion (args (k b))
  have hdep (b : B) : DependsOn (fun d => ¬ ∃ x, Good (k b) p x d) (keys b) := fun d e h =>
    congrArg Not <| propext <| exists_congr fun x => forall₂_congr fun i hi => by
      rw [h i (mem_biUnion.mpr ⟨x, mem_univ _, hi⟩)]
  have hdisj (b b' : B) (hne : b ≠ b') : Disjoint (keys b) (keys b') := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hi
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp hi'
    obtain ⟨u, _, hu⟩ := mem_image.mp hx
    obtain ⟨v, _, hv⟩ := mem_image.mp hy
    exact hne (hk (hu.trans hv.symm)).1
  have hhalf (b : B) : 2 * count (fun d => ¬ ∃ x, Good (k b) p x d) ≤
      Fintype.card (U × K → V) := by
    refine two_mul_count_no_good_le (k := k b) (fun _ _ _ _ h => (hk h).2) p ?_
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) 1)) hC
  have h := two_pow_mul_count_le univ hdep hdisj hhalf
  rw [card_univ] at h
  refine le_trans (Nat.mul_le_mul_left _ (count_mono fun d hd b _ ⟨x, hx⟩ => hd ?_)) h
  exact ⟨extend b x, fun u hu => hx _ (mem_image.mpr ⟨⟨u, hu⟩, mem_univ _, rfl⟩)⟩

/-- Let fewer than `2 ^ |B|` tasks `s` be given, each with a set `active s`, a value `target s` and
arguments `arg s x u` that determine `x u` for `u` in `active s`. If `C` is large, then there are
maps `π_u` that solve all tasks: for every `s` some choice `x` satisfies
`π_u (arg s x u) = target s` for all `u` in `active s`. -/
theorem exists_maps {S : Type} [Fintype S] [Nonempty V] (active : S → Finset U) (target : S → V)
    (arg : S → (U → B × C) → U → K)
    (harg : ∀ s, ∀ u ∈ active s, ∀ x y, arg s x u = arg s y u → x u = y u)
    (hC : 4 * Fintype.card V * (Fintype.card U + 1) < Fintype.card C)
    (hS : Fintype.card S < 2 ^ Fintype.card B) :
    ∃ π : U → K → V, ∀ s, ∃ x, ∀ u ∈ active s, π u (arg s x u) = target s := by
  by_contra! hn
  let fail (s : S) (d : U × K → V) := ¬ ∃ x, ∀ u ∈ active s, d (u, arg s x u) = target s
  have hall : Fintype.card (U × K → V) ≤ ∑ s, count (fail s) := card_le_sum_count fun d => by
    obtain ⟨s, hs⟩ := hn fun u i => d (u, i)
    refine ⟨s, fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨u, hu, hne⟩ := hs x
    exact hne (hx u hu)
  have h : 2 ^ Fintype.card B * Fintype.card (U × K → V) ≤
      Fintype.card S * Fintype.card (U × K → V) := by
    refine (Nat.mul_le_mul_left _ hall).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun s _ =>
      two_pow_mul_count_fail_le (active s) (target s) (arg s) (harg s) hC).trans_eq ?_
    rw [card_univ, Nat.nsmul_eq_mul]
  exact hS.not_ge (Nat.le_of_mul_le_mul_right h Fintype.card_pos)

end MapCount

/-! ### Systems of omitted blocks -/

variable {Ω : Type} [DecidableEq Ω]

/-- Let `P` and `C` be two consecutive levels. For every block `u` in a subset `active` of `P` there
are `n` *spare blocks* `spare u i ∈ C` contained in `u` and `n` sets `without u i` of positions.
Every spare block is contained in the set `base` and in all of these sets except its own one. -/
structure OmitData (P C : Family Ω) (n : ℕ) where
  /-- The set that will be intersected with some of the sets `without u i`. -/
  base : Finset Ω
  /-- The blocks `u` for which the map `π_u` has to take a given value. -/
  active : Finset ↥P
  /-- The set that belongs to the `i`-th spare block of `u`. It does not contain this block. -/
  without : ↥P → Fin n → Finset Ω
  /-- The `i`-th spare block of `u`. -/
  spare : ↥P → Fin n → Finset Ω
  spare_mem : ∀ u ∈ active, ∀ i, spare u i ∈ inside C u.val
  spare_subset_base : ∀ u ∈ active, ∀ i, spare u i ⊆ base
  not_subset_without : ∀ u ∈ active, ∀ i, ¬ spare u i ⊆ without u i
  subset_without : ∀ u ∈ active, ∀ i, ∀ v ∈ active, ∀ j,
    (u, i) ≠ (v, j) → spare u i ⊆ without v j

namespace OmitData

variable {P C : Family Ω} {n : ℕ}

/-- The sets `without u i` with an active block `u` and `i ∈ σ u`. -/
def chosen (a : OmitData P C n) (σ : ↥P → Finset (Fin n)) : Family Ω :=
  a.active.biUnion fun u => (σ u).image (a.without u)

/-- The intersection of the set `base` and of the sets `without u i` with an active block `u` and
`i ∈ σ u`. -/
def meet (a : OmitData P C n) (σ : ↥P → Finset (Fin n)) : Finset Ω :=
  a.base.filter fun i => ∀ Z ∈ a.chosen σ, i ∈ Z

/-- The maps `dec u = π_u` serve all data: for every set of rows `Q` in `rowSets` and all data `a`
there are sets `σ u` such that for every active block `u` the map `π_u` takes the value `Q` at the
set of those blocks of `C` in `u` that are contained in the intersection `a.meet σ`. -/
def Works (P C : Family Ω) (rowSets : Finset (Family Ω)) (n : ℕ)
    (dec : Finset Ω → Family Ω → Family Ω) : Prop :=
  ∀ Q ∈ rowSets, ∀ a : OmitData P C n, ∃ σ : ↥P → Finset (Fin n),
    ∀ u ∈ a.active, dec u.val (inside (inside C u.val) (a.meet σ)) = Q

/-- If `cost D c L < 2 ^ c`, then there are maps that serve all data with `2 * c` spare blocks in
every active block. Here `D` is a bound for the number of positions and for the number of blocks of
`P`, and `L` is the number of sets of rows. The first summand is needed for the second moment
estimate. The second one bounds the binary logarithm of the number of all data together with a set
of rows. -/
def cost (D c L : ℕ) : ℕ :=
  4 * L * (D + 1) + (L + (D + (D + (D * (2 * c) * D + D * (2 * c) * D))))

/-- A simpler bound for `cost D c L`, if `c ≤ D`. -/
theorem cost_le {D c : ℕ} (hc : c ≤ D) (L : ℕ) :
    cost D c L ≤ 12 * (D + 1) ^ 3 * (L + 1) := by
  have h := Nat.mul_le_mul_right D (Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 hc))
  calc
    _ ≤ 4 * L * (D + 1) + (L + (D + (D + (D * (2 * D) * D + D * (2 * D) * D)))) := by
      unfold cost
      omega
    _ ≤ _ := Nat.le.intro (k := 12 * D ^ 3 * L + 8 * D ^ 3 + 36 * D ^ 2 * L + 36 * D ^ 2 +
      32 * D * L + 34 * D + 7 * L + 12) (by ring)

theorem mem_chosen {a : OmitData P C n} {σ : ↥P → Finset (Fin n)} {Z : Finset Ω} :
    Z ∈ a.chosen σ ↔ ∃ u ∈ a.active, ∃ i ∈ σ u, a.without u i = Z := by
  simp only [chosen, mem_biUnion, mem_image]

theorem mem_meet {a : OmitData P C n} {σ : ↥P → Finset (Fin n)} {i : Ω} :
    i ∈ a.meet σ ↔ i ∈ a.base ∧ ∀ Z ∈ a.chosen σ, i ∈ Z :=
  mem_filter

/-- A spare block is contained in the intersection if and only if its own set was not chosen. -/
theorem spare_subset_meet_iff (a : OmitData P C n) (σ : ↥P → Finset (Fin n)) {u : ↥P}
    (hu : u ∈ a.active) (i : Fin n) : a.spare u i ⊆ a.meet σ ↔ i ∉ σ u := by
  constructor
  · intro h hi
    exact a.not_subset_without u hu i fun j hj =>
      (mem_meet.mp (h hj)).2 _ (mem_chosen.mpr ⟨u, hu, i, hi, rfl⟩)
  · intro hi j hj
    refine mem_meet.mpr ⟨a.spare_subset_base u hu i hj, fun Z hZ => ?_⟩
    obtain ⟨v, hv, k, hk, rfl⟩ := mem_chosen.mp hZ
    refine a.subset_without u hu i v hv k (fun he => ?_) hj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hi hk

/-- The blocks of `C` in `u` that are contained in the intersection determine the set `σ u`. -/
theorem eq_of_inside_meet_eq (a : OmitData P C n) {σ τ : ↥P → Finset (Fin n)} {u : ↥P}
    (hu : u ∈ a.active)
    (h : inside (inside C u.val) (a.meet σ) = inside (inside C u.val) (a.meet τ)) :
    σ u = τ u := by
  have hmem (ρ : ↥P → Finset (Fin n)) (i : Fin n) :
      a.spare u i ∈ inside (inside C u.val) (a.meet ρ) ↔ i ∉ ρ u := by
    rw [inside, mem_filter, and_iff_right (a.spare_mem u hu i)]
    exact a.spare_subset_meet_iff ρ hu i
  ext i
  rw [← not_iff_not, ← hmem, ← hmem, h]

/-- A subset of a set with `2 * c` elements corresponds to a pair of numbers smaller than `2 ^ c`,
the batch and the choice in this batch. -/
noncomputable def pairEquiv (c : ℕ) : Fin (2 ^ c) × Fin (2 ^ c) ≃ Finset (Fin (2 * c)) :=
  Fintype.equivOfCardEq (by simp [two_mul, pow_add])

/-- The sets that make up an `OmitData`. -/
def toProd (a : OmitData P C n) :
    Finset Ω × Finset ↥P × (↥P → Fin n → Finset Ω) × (↥P → Fin n → Finset Ω) :=
  (a.base, a.active, a.without, a.spare)

theorem toProd_injective : Function.Injective (toProd (P := P) (C := C) (n := n)) := by
  rintro ⟨⟩ ⟨⟩ h
  simpa [toProd] using h

variable [Fintype Ω]

noncomputable instance : Fintype (OmitData P C n) := Fintype.ofInjective toProd toProd_injective

theorem card_le {D : ℕ} (hΩ : Fintype.card Ω ≤ D) (hP : P.card ≤ D) :
    Fintype.card (OmitData P C n) ≤ 2 ^ (D + (D + (D * n * D + D * n * D))) := by
  refine (Fintype.card_le_of_injective toProd toProd_injective).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_coe, ← Nat.pow_mul, ← Nat.pow_add]
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right n hΩ) hP
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add hΩ (Nat.add_le_add hP (Nat.add_le_add h h)))

/-- If `cost D c |rowSets| < 2 ^ c`, then there are maps `π_u` for the blocks `u ∈ P` that serve
all data with `2 * c` spare blocks in every active block. -/
theorem exists_works (P C : Family Ω) (rowSets : Finset (Family Ω)) {D c : ℕ}
    (hΩ : Fintype.card Ω ≤ D) (hP : P.card ≤ D) (hne : rowSets.Nonempty)
    (hbig : cost D c rowSets.card < 2 ^ c) : ∃ dec, Works P C rowSets (2 * c) dec := by
  have : Nonempty ↥rowSets := hne.to_subtype
  have hC : 4 * Fintype.card ↥rowSets * (Fintype.card ↥P + 1) < Fintype.card (Fin (2 ^ c)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hP 1)).trans
      (Nat.le_add_right ..)) hbig
  have hS : Fintype.card (↥rowSets × OmitData P C (2 * c)) < 2 ^ Fintype.card (Fin (2 ^ c)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe]
    refine lt_of_le_of_lt (Nat.mul_le_mul Nat.lt_two_pow_self.le (card_le hΩ hP)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt (Nat.le_add_left ..) hbig)
  obtain ⟨π, hπ⟩ := MapCount.exists_maps (fun s => s.2.active) (fun s => s.1)
    (fun s x u => inside (inside C u.val) (s.2.meet fun v => pairEquiv c (x v)))
    (fun s u hu x y h => (pairEquiv c).injective (s.2.eq_of_inside_meet_eq hu h)) hC hS
  refine ⟨fun u t => if hu : u ∈ P then (π ⟨u, hu⟩ t).val else ∅, fun Q hQ a => ?_⟩
  obtain ⟨x, hx⟩ := hπ (⟨Q, hQ⟩, a)
  refine ⟨fun u => pairEquiv c (x u), fun u hu => ?_⟩
  simpa [u.property] using congrArg Subtype.val (hx u hu)

end OmitData

/-- If `OmitData.cost D c |rowSets| < 2 ^ c`, where `D` is a bound for the number of positions,
then the maps `π_u` can be chosen such that for any two consecutive levels they serve all data with
`2 * c` spare blocks in every active block. -/
theorem Partitions.exists_decoder [Fintype Ω] {d R : ℕ} (T : Partitions Ω d R)
    (rowSets : Finset (Family Ω)) {D c : ℕ} (hΩ : Fintype.card Ω ≤ D)
    (hL : rowSets.Nonempty) (hbig : OmitData.cost D c rowSets.card < 2 ^ c) :
    ∃ dec : Decoder Ω, ∀ j < R, OmitData.Works (T.blocks j) (T.blocks (j + 1))
      rowSets (2 * c) (dec j) := by
  have h (j : ℕ) : ∃ dec : Finset Ω → Family Ω → Family Ω,
      j < R → OmitData.Works (T.blocks j) (T.blocks (j + 1)) rowSets (2 * c) dec := by
    by_cases hj : j < R
    · have hl := T.equal j hj.le
      have hP : (T.blocks j).card ≤ D := by
        rw [hl.count]
        exact (Nat.le_mul_of_pos_right _ hl.pos).trans (hl.size.symm.trans_le hΩ)
      obtain ⟨dec, hdec⟩ := OmitData.exists_works (T.blocks j) (T.blocks (j + 1)) rowSets hΩ hP
        hL hbig
      exact ⟨dec, fun _ => hdec⟩
    · exact ⟨fun _ _ => ∅, fun h => (hj h).elim⟩
  choose dec hdec using h
  exact ⟨dec, hdec⟩

end SixCycle
