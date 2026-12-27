module

public import LongHoles.Lists
public import LongHoles.Construction

/-!
# Short lists for the construction with nine-element sets

Fix a set `I` and a coordinate `j`, and let `J` run through the nine-element sets disjoint from `I`.
The value of the map with key `J` at level `|I| + 9` and coordinate `j` cannot be predicted, for many
sets `J` at once, from all other values that belong to the sets `I ∪ J`: a key contained in `I ∪ J`
and disjoint from `I` is equal to `J`, so none of the other values uses one of the hidden maps.
-/

@[expose] public section

namespace LongHoles.Nine

open Finset Function
open scoped Classical

variable {d s m ρ : ℕ} {Q : Type*} {B M k : ℕ}

/-- The hidden entry of the group `(I, j)` and the nine-element set `J`. -/
def Hidden (s : ℕ) (I : Finset (Fin d)) (j : Fin d) (J K : Key d) (i : Fin (s + 1)) (l : Fin d) :
    Prop := K = J ∧ i = level s (#I + 9) ∧ l = j

/-- For all sets `I`, all coordinates `j` and all families of lists of length at most `k`, the words
with at least `M` hits have fewer than `B` different letters in position `j`. The list for `J` may
depend on all values with a key in `I ∪ J` except the hidden one. -/
def KeyUniform (B M k : ℕ) (g : Key d → Fin (s + 1) → Fin d → Fin m → Q) : Prop :=
  ∀ I : Finset (Fin d), #I + 9 ≤ s → ∀ (j : Fin d) (L : Key d → (Fin d → Fin m) → Finset Q),
    (∀ J x, #(L J x) ≤ k) →
    (∀ J : Key d, Disjoint J.1 I → ∀ x y : Fin d → Fin m,
      (∀ K : Key d, K.1 ⊆ I ∪ J.1 → ∀ i l, ¬ Hidden s I j J K i l →
        g K i l (x l) = g K i l (y l)) → L J x = L J y) →
    ∃ H : Finset (Fin m), #H < B ∧ ∀ (x : Fin d → Fin m) (t : Finset (Key d)), M ≤ #t →
      (∀ J ∈ t, Disjoint J.1 I ∧ g J (level s (#I + 9)) j (x j) ∈ L J x) → x j ∈ H

abbrev Raw (d s m : ℕ) := Key d × Fin (s + 1) × Fin d × Fin m

/-- The data visible to a prediction, written into a table of fixed size. -/
abbrev Table (d s ρ : ℕ) (Q : Type*) := Fin ρ → Fin (s + 1) → Fin d → Q

theorem card_union_key (I : Finset (Fin d)) (J : Key d) (h : #I + 9 ≤ s) : #(I ∪ J.1) ≤ s :=
  (card_union_le _ _).trans (by rw [J.2]; exact h)

/-- Write all values with a key in `I ∪ J` into a table, except the hidden one. -/
noncomputable def observe (hρ : s.choose 9 ≤ ρ) (q₀ : Q) (f : Raw d s m → Q) (I : Finset (Fin d))
    (j : Fin d) (J : Key d) (x : Fin d → Fin m) : Table d s ρ Q :=
  if h : #I + 9 ≤ s then
    extend (label (I ∪ J.1) (card_union_key I J h) hρ)
      (fun K i l => if Hidden s I j J K.1 i l then q₀ else f (K.1, i, l, x l))
      (fun _ _ _ => q₀)
  else fun _ _ _ => q₀

theorem observe_at (hρ : s.choose 9 ≤ ρ) (q₀ : Q) (f : Raw d s m → Q) {I : Finset (Fin d)}
    (h : #I + 9 ≤ s) (j : Fin d) (J : Key d) (x : Fin d → Fin m) (K : Key d)
    (hK : K.1 ⊆ I ∪ J.1) (i : Fin (s + 1)) (l : Fin d) (hne : ¬ Hidden s I j J K i l) :
    observe hρ q₀ f I j J x (label (I ∪ J.1) (card_union_key I J h) hρ ⟨K, hK⟩) i l =
      f (K, i, l, x l) := by
  rw [observe, dite_eq_left h, (label _ _ hρ).injective.extend_apply]
  exact ite_eq_right hne

/-- A nine-element set contained in `I ∪ J` and disjoint from `I` is equal to `J`. -/
theorem key_eq_of_disjoint {I : Finset (Fin d)} {J K : Key d} (h : K.1 ⊆ I ∪ J.1)
    (hd : Disjoint K.1 I) : K = J := by
  apply Subtype.ext
  refine eq_of_subset_of_card_le ?_ (by rw [K.2, J.2])
  intro i hi
  exact (mem_union.mp (h hi)).resolve_left fun hI => disjoint_left.mp hd hi hI

noncomputable def scheme (hρ : s.choose 9 ≤ ρ) (q₀ : Q) :
    Lists.Scheme (Raw d s m) Q (Finset (Fin d) × Fin d) (Key d) (Fin m) (Table d s ρ Q)
      (Fin d → Fin m) where
  letter c x := x c.2
  active c J := Disjoint J.1 c.1
  slot c J v := (J, level s (#c.1 + 9), c.2, v)
  separate _ _ _ _ _ e :=
    ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e).2).2).2⟩
  view f c J x := observe hρ q₀ f c.1 c.2 J x
  invariant := by
    intro c J x _ f f' he
    unfold observe
    by_cases h : #c.1 + 9 ≤ s
    · rw [dite_eq_left h, dite_eq_left h]
      apply congrArg (fun z => extend (label (c.1 ∪ J.1) (card_union_key c.1 J h) hρ) z _)
      funext K i l
      by_cases hh : Hidden s c.1 c.2 J K.1 i l
      · rw [ite_eq_left hh, ite_eq_left hh]
      · rw [ite_eq_right hh, ite_eq_right hh]
        apply he
        rintro ⟨J', v, hJ', e⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj e
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        obtain ⟨h5, _⟩ := Prod.mk.inj h4
        subst h1
        exact hh ⟨key_eq_of_disjoint K.2 hJ', h3.symm, h5.symm⟩
    · rw [dite_eq_right h, dite_eq_right h]

theorem keyUniform_of_uniform (hρ : s.choose 9 ≤ ρ) (q₀ : Q) (f : Raw d s m → Q)
    (hu : Lists.Uniform (scheme (m := m) hρ q₀) B M k f) :
    KeyUniform B M k (fun K i l v => f (K, i, l, v)) := by
  intro I hI j L hlen hagree
  let obs (J : Key d) := observe hρ q₀ f I j J
  let L' (J : Key d) : Table d s ρ Q → Finset Q :=
    if Disjoint J.1 I then extend (obs J) (L J) (fun _ => ∅) else fun _ => ∅
  have hlen' (J z) : #(L' J z) ≤ k := by
    by_cases hJ : Disjoint J.1 I
    · simp only [L', ite_eq_left hJ]
      rw [extend_def]
      split
      · exact hlen _ _
      · exact Nat.zero_le _
    · simp only [L', ite_eq_right hJ, card_empty]
      exact Nat.zero_le _
  obtain ⟨H, hH, he⟩ := hu (I, j) L' hlen'
  refine ⟨H, hH, fun x t hM ht => he x ⟨t, hM, fun J hJ => ?_⟩⟩
  obtain ⟨hd, hit⟩ := ht J hJ
  refine ⟨hd, ?_⟩
  have hfac : FactorsThrough (L J) (obs J) := by
    intro y z hyz
    refine hagree J hd y z fun K hK i l hne => ?_
    change f (K, i, l, y l) = f (K, i, l, z l)
    rw [← observe_at hρ q₀ f hI j J y K hK i l hne, ← observe_at hρ q₀ f hI j J z K hK i l hne]
    exact congrFun (congrFun (congrFun hyz _) _) _
  change f (J, level s (#I + 9), j, x j) ∈ L' J (obs J x)
  simp only [L', ite_eq_left hd]
  rw [hfac.extend_apply]
  exact hit

/-- Count certificates using `q ^ (L + 1) ≤ B`. Here `e` bounds the number of nine-element sets and
`c` is the number of groups. -/
private theorem certificate_lt {q m c e L d B : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hB : q ^ (L + 1) ≤ B) (hm : c * 2 ^ (2 * e) < m) :
    c * (((2 ^ q) ^ (q ^ L)) ^ e * ((m ^ d) ^ B * ((2 ^ e) ^ B))) <
      m ^ (d * B + d * B) := by
  have hB₀ : 0 < B := Nat.lt_of_lt_of_le (Nat.pow_pos hq) hB
  have hm₀ : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  have hlists : ((2 ^ q) ^ (q ^ L)) ^ e ≤ (2 ^ e) ^ B := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [← Nat.mul_assoc, Nat.mul_comm _ e]
    apply Nat.mul_le_mul_left
    rwa [← Nat.pow_succ']
  have hsmall : c * ((2 ^ e) ^ B * (2 ^ e) ^ B) < m ^ (d * B) := by
    calc
      _ = c * (2 ^ (2 * e)) ^ B := by
        rw [two_mul, Nat.pow_add, Nat.mul_pow]
      _ ≤ (c * 2 ^ (2 * e)) ^ B := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow hB₀.ne' _)
      _ < m ^ B := Nat.pow_lt_pow_left hm hB₀.ne'
      _ ≤ m ^ (d * B) := Nat.pow_le_pow_right hm₀ (Nat.le_mul_of_pos_left B hd)
  calc
    _ ≤ c * ((2 ^ e) ^ B * ((m ^ d) ^ B * ((2 ^ e) ^ B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlists)
    _ = c * ((2 ^ e) ^ B * (2 ^ e) ^ B) * m ^ (d * B) := by
      rw [Nat.pow_mul m]
      ring
    _ < m ^ (d * B) * m ^ (d * B) :=
      Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos hm₀)
    _ = _ := (Nat.pow_add _ _ _).symm

/-- The numerical condition for the choice of the maps. The numbers `q` and `m` are the sizes of the
grid and of the alphabet, and `k` is the length of the lists. -/
theorem exists_keyUniform [Fintype Q] [Nonempty Q] {q : ℕ} (hQ : Fintype.card Q = q)
    (hρ : s.choose 9 ≤ ρ) (hd : 0 < d) (hB : q ^ (ρ * ((s + 1) * d) + 1) ≤ B)
    (hm : 2 ^ d * d * 2 ^ (2 * d ^ 9) < m)
    (hsave : m ^ (d * B + d * B) * k ^ (B * M) ≤ q ^ (B * M)) (hk : 0 < k) :
    ∃ g : Key d → Fin (s + 1) → Fin d → Fin m → Q, KeyUniform B M k g := by
  let q₀ : Q := Classical.choice inferInstance
  have hq : 0 < q := hQ ▸ Fintype.card_pos
  have h2 : 0 < 2 ^ q := Nat.pow_pos (by decide)
  obtain ⟨f, hf⟩ := Lists.uniformLists (scheme (d := d) (s := s) (m := m) hρ q₀) B M k (by
    have hZ : Fintype.card (Table d s ρ Q) = q ^ (ρ * ((s + 1) * d)) := by
      simp only [Fintype.card_fun, Fintype.card_fin, hQ, ← Nat.pow_mul]
      congr 1
      ring
    have hG : Fintype.card (Finset (Fin d) × Fin d) = 2 ^ d * d := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    rw [hZ, hG, hQ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.pow_pos h2) (card_key_le d))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by decide) (card_key_le d)) B))))) ?_
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (certificate_lt hd hq hB hm)
      (Nat.pow_pos hk)) hsave)
  exact ⟨_, keyUniform_of_uniform hρ q₀ f hf⟩

end LongHoles.Nine
