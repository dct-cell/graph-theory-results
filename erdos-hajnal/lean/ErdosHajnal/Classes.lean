module

public import ErdosHajnal.Construction
public import ErdosHajnal.Parameters
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Int.Interval

/-!
# The maps and the order of `G₁` (Section 4.1)
-/

@[expose] public section

open Finset

namespace ErdosHajnal

/-- `Q = [d^5]^(d^9)`, a set of integer vectors. -/
def box (a : ℕ) : Finset (Fin (dim a ^ 9) → ℤ) :=
  Fintype.piFinset fun _ => Icc 1 ((dim a ^ 5 : ℕ) : ℤ)

theorem card_box (a : ℕ) : #(box a) = q a := by
  rw [box, Fintype.card_piFinset_const, Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast, q]

theorem box_nonempty {a : ℕ} (ha : 0 < a) : (box a).Nonempty := by
  rw [← card_pos, card_box]
  exact q_pos ha

/-- The choices of Section 4.1: a nine-element subset `K(S)` of every set `S` with at least nine
elements, and maps depending only on the pair `(|S|, K(S))`, see (8). -/
structure Choice (a : ℕ) where
  K : Finset (Fin (dim a)) → Finset (Fin (dim a))
  K_mem : ∀ S, 9 ≤ #S → K S ∈ S.powersetCard 9
  g : ℕ → Finset (Fin (dim a)) → Fin (dim a) → Fin (len a) → ↥(box a)

namespace Choice

variable {a : ℕ} (c : Choice a)

/-- The maps `f_S`. -/
def f : Maps (dim a) (len a) (box a) := fun S => c.g #S (c.K S)

/-- Condition (8). -/
theorem f_eq {S S' : Finset (Fin (dim a))} (h : #S = #S') (h' : c.K S = c.K S') :
    c.f S = c.f S' := by unfold f; rw [h, h']

/-- The pairs `(s, T)` with `9 ≤ s ≤ 3 a + 9` and a nine-element set `T ⊆ S`. The pairs
`(|R|, K(R))` with `R ⊆ S` are among them. -/
def pairs (S : Finset (Fin (dim a))) : Finset (ℕ × Finset (Fin (dim a))) :=
  Icc 9 (3 * a + 9) ×ˢ S.powersetCard 9

/-- The possible values of `Choice.tuple`. -/
abbrev Tuples (S : Finset (Fin (dim a))) := ↥(pairs S) → Fin (dim a) → ↥(box a)

/-- The tuple (9), with one entry for each of the pairs above. By (8) it determines `f_R(x)` for
all `R ⊆ S` with at least nine elements. -/
def tuple (S : Finset (Fin (dim a))) (x : Word (dim a) (len a)) : Tuples S :=
  fun p j => c.g p.1.1 p.1.2 j (x j)

theorem pair_mem {R S : Finset (Fin (dim a))} (hR : R ⊆ S) (h9 : 9 ≤ #R) (hS : #R ≤ 3 * a + 9) :
    (#R, c.K R) ∈ pairs S :=
  mem_product.2 ⟨mem_Icc.2 ⟨h9, hS⟩, powersetCard_mono hR (c.K_mem R h9)⟩

theorem tuple_apply {R S : Finset (Fin (dim a))} (hR : R ⊆ S) (h9 : 9 ≤ #R)
    (hS : #R ≤ 3 * a + 9) (x : Word (dim a) (len a)) :
    c.f.app R x = c.tuple S x ⟨_, c.pair_mem hR h9 hS⟩ := rfl

theorem app_eq_of_tuple_eq {R S : Finset (Fin (dim a))} (hR : R ⊆ S) (h9 : 9 ≤ #R)
    (hS : #S ≤ 3 * a + 9) {x y : Word (dim a) (len a)} (h : c.tuple S x = c.tuple S y) :
    c.f.app R x = c.f.app R y := by
  have hR' := (card_le_card hR).trans hS
  rw [c.tuple_apply hR h9 hR', c.tuple_apply hR h9 hR', h]

/-- Lemma 4.1: the tuple (9) takes fewer than `B / q` values. -/
theorem card_tuples (ha : Large a) {S : Finset (Fin (dim a))} (hS : #S ≤ 3 * a + 9) :
    Fintype.card (Tuples S) * q a < B a := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin,
    card_box, ← pow_mul, ← pow_succ]
  refine lt_of_le_of_lt (Nat.pow_le_pow_right (q_pos ha.pos) ?_) (images_lt ha)
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1
  rw [pairs, card_product, Nat.card_Icc, card_powersetCard]
  exact Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ hS)

/-- The squared norms (5) are integers between `0` and `4 d^19`. -/
theorem normSq_mem (u v : ↥(box a)) :
    0 ≤ normSq (u + v : Fin (dim a ^ 9) → ℤ) ∧
      normSq (u + v : Fin (dim a ^ 9) → ℤ) ≤ ((4 * dim a ^ 19 : ℕ) : ℤ) := by
  refine ⟨sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  have h : ∀ i ∈ (univ : Finset (Fin (dim a ^ 9))),
      ((u.1 + v.1) i) ^ 2 ≤ (2 * (dim a : ℤ) ^ 5) ^ 2 := by
    intro i _
    have h1 := mem_Icc.1 (Fintype.mem_piFinset.1 u.2 i)
    have h2 := mem_Icc.1 (Fintype.mem_piFinset.1 v.2 i)
    push_cast at h1 h2
    rw [Pi.add_apply]
    exact pow_le_pow_left₀ (by omega) (by omega) 2
  refine (sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Lemma 4.1: a largest class in Step 2 of Construction 3.1 has size at least `m^(d-1)`, since
there are at most `m` classes. -/
theorem card_largest (ha : Large a) {V : Finset (Word (dim a) (len a))}
    (hV : IsLargest a c.f V) : len a ^ (dim a - 1) ≤ #V := by
  let κ := ↥(Icc 9 (3 * a + 9) ×ˢ (univ : Finset (Fin (dim a))).powersetCard 9) ×
    Fin (dim a) × Fin (dim a)
  -- the class of `x`
  let key : Word (dim a) (len a) → κ → Fin (4 * dim a ^ 19 + 1) := fun x p =>
    ⟨(normSq (c.g p.1.1.1 p.1.1.2 p.2.1 (x p.2.1) + c.g p.1.1.1 p.1.1.2 p.2.2 (x p.2.2) :
      Fin (dim a ^ 9) → ℤ)).toNat, by
      have := normSq_mem (c.g p.1.1.1 p.1.1.2 p.2.1 (x p.2.1)) (c.g p.1.1.1 p.1.1.2 p.2.2 (x p.2.2))
      omega⟩
  have hcard : Fintype.card (κ → Fin (4 * dim a ^ 19 + 1)) ≤ len a := by
    rw [Fintype.card_fun, Fintype.card_fin]
    refine (Nat.pow_le_pow_right (Nat.succ_pos _) ?_).trans (classes_le ha)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, card_product, Nat.card_Icc,
      card_powersetCard, card_univ, Fintype.card_fin, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _))
  have hne : Nonempty (κ → Fin (4 * dim a ^ 19 + 1)) := ⟨fun _ => 0⟩
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card key (n := len a ^ (dim a - 1)) (by
    rw [Fintype.card_fun (α := Fin (dim a)), Fintype.card_fin, Fintype.card_fin]
    calc
      _ ≤ len a * len a ^ (dim a - 1) := Nat.mul_le_mul_right _ hcard
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (dim_pos ha.pos)])
  refine hb.trans (hV.2 _ ?_)
  intro S h9 hS' j l _ x hx y hy
  have hxy : key x = key y := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
  have hmem : (#S, c.K S) ∈ Icc 9 (3 * a + 9) ×ˢ (univ : Finset (Fin (dim a))).powersetCard 9 :=
    c.pair_mem (subset_univ S) h9 hS'
  have h : (normSq (c.f.app S x j + c.f.app S x l : Fin (dim a ^ 9) → ℤ)).toNat =
      (normSq (c.f.app S y j + c.f.app S y l : Fin (dim a ^ 9) → ℤ)).toNat :=
    congrArg Fin.val (congrFun hxy (⟨_, hmem⟩, j, l))
  have h1 := (normSq_mem (c.f.app S x j) (c.f.app S x l)).1
  have h2 := (normSq_mem (c.f.app S y j) (c.f.app S y l)).1
  omega

end Choice

end ErdosHajnal
