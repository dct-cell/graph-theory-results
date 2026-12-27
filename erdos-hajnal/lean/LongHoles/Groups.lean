module

public import LongHoles.ShortLists
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Groups of words

Fix a set `I` on which all words under consideration agree. For a nine-element set `J` disjoint from
`I`, two words are in the same group if they agree on `J`, all values with a key in `I ∪ J` are the
same except those with key `J` at level `|I| + 9`, and the remaining values differ by a multiple of
the vector `(1, 2, ..., d)`. The last condition is expressed by a linear projection. Two words of the
same group with different values are adjacent.
-/

@[expose] public section

namespace LongHoles.Nine

open Finset Function
open scoped Classical

variable {d s m p r ρ b : ℕ}

/-! ### A linear projection -/

section Projection

variable {ι : Type*}

abbrev Proj (d p r : ℕ) (e : ι) := {j : ι // j ≠ e} → Fin p → Fin (2 * d * r + 1)

theorem card_proj [Fintype ι] (d p r : ℕ) (e : ι) [DecidableEq {j : ι // j ≠ e}]
    [Fintype {j : ι // j ≠ e}] :
    Fintype.card (Proj d p r e) = (2 * d * r + 1) ^ (p * (Fintype.card ι - 1)) := by
  have hn : Fintype.card {j : ι // j ≠ e} = Fintype.card ι - 1 := by
    have h := Fintype.card_subtype_compl (fun j => j = e)
    rw [Fintype.card_subtype_eq] at h
    rw [← h]
  rw [Fintype.card_fun, Fintype.card_fun, hn, Fintype.card_fin, Fintype.card_fin, pow_mul]

theorem proj_bound (hd : 0 < d) (hbd : b ≤ d) (hb : 0 < b) (hp : 0 < p) (hdvd : 2 * d ∣ p)
    (hr : (3 * d) ^ (2 * d) ≤ r) :
    (2 * d * r + 1) ^ (p * (b - 1)) < (r ^ (p - p / (2 * d))) ^ b := by
  obtain ⟨c, rfl⟩ := hdvd
  have h2d : 0 < 2 * d := by omega
  have hc : 0 < c := Nat.pos_of_mul_pos_left (a := 2 * d) (by simpa [Nat.mul_comm] using hp)
  rw [Nat.mul_div_cancel_left c h2d]
  have hr0 : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by omega)) hr
  have hbase : 2 * d * r + 1 ≤ 3 * d * r := by
    have h := Nat.mul_pos hd hr0
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hsub : 2 * d * c * (b - 1) + d * c ≤ (2 * d * c - c) * b := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    have h1 : (2 * d * c - c) * (b + 1) + c * (b + 1) = 2 * d * c * (b + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c h2d)]
    have h2 : c * (b + 1) ≤ d * c := by
      rw [Nat.mul_comm d]
      exact Nat.mul_le_mul_left c hbd
    have h3 : 2 * d * c * (b + 1) = 2 * d * c * b + (d * c + d * c) := by ring
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    omega
  have hexp : 2 * d * c * (b - 1) < 2 * d * (d * c) := by
    calc
      2 * d * c * (b - 1) < 2 * d * c * d :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos h2d hc)
      _ = 2 * d * (d * c) := by ring
  calc
    _ ≤ (3 * d * r) ^ (2 * d * c * (b - 1)) := Nat.pow_le_pow_left hbase _
    _ = (3 * d) ^ (2 * d * c * (b - 1)) * r ^ (2 * d * c * (b - 1)) := mul_pow _ _ _
    _ < (3 * d) ^ (2 * d * (d * c)) * r ^ (2 * d * c * (b - 1)) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) hexp) (Nat.pow_pos hr0)
    _ ≤ r ^ (d * c) * r ^ (2 * d * c * (b - 1)) := by
      rw [pow_mul (3 * d)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
    _ = r ^ (2 * d * c * (b - 1) + d * c) := by rw [← pow_add, Nat.add_comm]
    _ ≤ r ^ ((2 * d * c - c) * b) := Nat.pow_le_pow_right hr0 hsub
    _ = _ := pow_mul _ _ _

private theorem entry_le (a : Fin d) (x : Fin r) :
    (a.val + 1) * x.val ≤ d * r := Nat.mul_le_mul a.isLt x.isLt.le

/-- A scalar difference, translated by `d * r`. -/
def entry (a b : Fin d) (x y : Fin r) : Fin (2 * d * r + 1) :=
  ⟨(a.val + 1) * x.val + d * r - (b.val + 1) * y.val, by
    have := entry_le a x
    rw [Nat.mul_assoc]
    omega⟩

def project (c : ι → Fin d) (e : ι) (x : ι → Fin p → Fin r) : Proj d p r e :=
  fun j i => entry (c e) (c j) (x j i) (x e i)

private theorem cast_entry (a b : Fin d) (x y : Fin r) :
    ((entry a b x y).val : ℝ) =
      (a.val + (1 : ℝ)) * x.val + (d : ℝ) * r - (b.val + (1 : ℝ)) * y.val := by
  have h : (b.val + 1) * y.val ≤ (a.val + 1) * x.val + d * r :=
    (entry_le b y).trans (Nat.le_add_left _ _)
  simp only [entry, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

/-- Two different vectors with the same projection differ by a multiple of `(c j + 1)`. -/
theorem direction_of_project (c : ι → Fin d) (e : ι) {x y : ι → Fin p → Fin r}
    (h : project c e x = project c e y) (hne : x ≠ y) :
    ∃ w : Fin p → ℝ, w ≠ 0 ∧ ∀ j i,
      ((y j i).val : ℝ) - (x j i).val = ((c j).val + (1 : ℝ)) * w i := by
  have key : ∀ j i, ((y j i).val : ℝ) - (x j i).val =
      ((c j).val + (1 : ℝ)) * (((y e i).val - (x e i).val : ℝ) / ((c e).val + (1 : ℝ))) := by
    intro j i
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_add_one_ne_zero _)]
    by_cases hj : j = e
    · subst hj; ring
    have he := congrArg (fun z : Fin (2 * d * r + 1) => (z.val : ℝ))
      (congrFun (congrFun h ⟨j, hj⟩) i)
    simp only [project, cast_entry] at he
    linarith
  refine ⟨_, ?_, key⟩
  intro hzero
  apply hne
  funext j i
  have hi := key j i
  have hz := congrFun hzero i
  simp only [Pi.zero_apply] at hz
  rw [hz, mul_zero] at hi
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hi).symm)

end Projection

/-! ### The groups -/

variable (g : Maps d s m p r) (I : Finset (Fin d)) (J : Key d)

/-- The coordinates outside `I ∪ J`. -/
abbrev Out (I : Finset (Fin d)) (J : Key d) := {l : Fin d // l ∉ I ∪ J.1}

theorem out_nonempty (h : #I + 9 ≤ s) (hsd : s < d) : Nonempty (Out I J) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have hu : I ∪ J.1 = univ := by
    refine eq_univ_of_forall fun l => ?_
    by_contra hl
    exact hn.false ⟨l, hl⟩
  have hc := card_union_key I J h
  rw [hu, card_univ, Fintype.card_fin] at hc
  omega

/-- The values with key `J` at level `|I| + 9`. -/
def value (x : Fin d → Fin m) : Out I J → Fin p → Fin r :=
  fun l => g J (level s (#I + 9)) l (x l)

abbrev Data (d s m p r ρ : ℕ) (J : Key d) := (↥J.1 → Fin m) × Table d s ρ (Fin p → Fin r)

/-- The letters in `J` and all other values with a key in `I ∪ J`. -/
noncomputable def data (hρ : s.choose 9 ≤ ρ) (o : Fin p → Fin r) (h : #I + 9 ≤ s)
    (x : Fin d → Fin m) : Data d s m p r ρ J :=
  (fun i => x i, extend (label (I ∪ J.1) (card_union_key I J h) hρ)
      (fun K i l => if K.1 = J ∧ i = level s (#I + 9) then o else g K.1 i l (x l))
      (fun _ _ _ => o))

variable {g I J}

theorem data_eq_iff (hρ : s.choose 9 ≤ ρ) (o : Fin p → Fin r) (h : #I + 9 ≤ s)
    {x y : Fin d → Fin m} : data g I J hρ o h x = data g I J hρ o h y ↔
      (∀ i ∈ J.1, x i = y i) ∧ ∀ K : Key d, K.1 ⊆ I ∪ J.1 → ∀ i l,
        ¬ (K = J ∧ i = level s (#I + 9)) → g K i l (x l) = g K i l (y l) := by
  constructor
  · intro he
    refine ⟨fun i hi => congrFun (congrArg Prod.fst he) ⟨i, hi⟩, fun K hK i l hn => ?_⟩
    have h1 := congrFun (congrFun (congrFun (congrArg Prod.snd he)
      (label (I ∪ J.1) (card_union_key I J h) hρ ⟨K, hK⟩)) i) l
    simp only [data, (label _ _ hρ).injective.extend_apply, ite_eq_right hn] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun i => h1 i i.2) ?_
    simp only [data]
    congr 1
    funext K i l
    by_cases hn : K.1 = J ∧ i = level s (#I + 9)
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [ite_eq_right hn, ite_eq_right hn]
      exact h2 K.1 K.2 i l hn

/-- A fixed coordinate outside `I ∪ J`. -/
noncomputable def pivot (h : #I + 9 ≤ s) (hsd : s < d) (J : Key d) : Out I J :=
  (out_nonempty I J h hsd).some

variable (g J)

noncomputable def proj (h : #I + 9 ≤ s) (hsd : s < d) (x : Fin d → Fin m) :
    Proj d p r (pivot h hsd J) := project Subtype.val _ (value g I J x)

variable {g J}

private theorem out_card (I : Finset (Fin d)) (J : Key d) : Fintype.card (Out I J) ≤ d := by
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun l : Fin d => l ∉ I ∪ J.1)

theorem card_proj_lt (h : #I + 9 ≤ s) (hsd : s < d) (hp : 0 < p) (hdvd : 2 * d ∣ p)
    (hr : (3 * d) ^ (2 * d) ≤ r) :
    Fintype.card (Proj d p r (pivot (I := I) h hsd J)) <
      (r ^ (p - p / (2 * d))) ^ Fintype.card (Out I J) := by
  rw [card_proj]
  have := out_nonempty I J h hsd
  exact proj_bound (by omega) (out_card I J) Fintype.card_pos hp hdvd hr

/-- The number of groups. -/
theorem card_codes (h : #I + 9 ≤ s) (hsd : s < d) (hp : 0 < p) (hdvd : 2 * d ∣ p)
    (hr : (3 * d) ^ (2 * d) ≤ r) :
    Fintype.card (Data d s m p r ρ J × Proj d p r (pivot (I := I) h hsd J)) ≤
      m ^ 9 * (r ^ p) ^ (ρ * ((s + 1) * d) + d) := by
  have hr0 : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by omega)) hr
  have hT : Fintype.card (Table d s ρ (Fin p → Fin r)) = (r ^ p) ^ (ρ * ((s + 1) * d)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ← Nat.pow_mul]
    congr 1
    ring
  rw [Fintype.card_prod, Fintype.card_prod, hT, Fintype.card_fun, Fintype.card_coe, J.2,
    Fintype.card_fin, pow_add]
  refine (Nat.mul_assoc _ _ _).le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((card_proj_lt h hsd hp hdvd hr).le.trans ?_)))
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right hr0 (Nat.sub_le _ _)) _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos hr0) (out_card I J))

theorem combine_of_subset (o : Fin p → Fin r) {S : Set (Fin d)} {K : Key d}
    (h : (K.1 : Set (Fin d)) ⊆ S) (j : Fin d) (v : Fin m) :
    combine g o S j v K = g K (level s S.ncard) j v := ite_eq_left h

theorem combine_of_not (o : Fin p → Fin r) {S : Set (Fin d)} {K : Key d}
    (h : ¬ (K.1 : Set (Fin d)) ⊆ S) (j : Fin d) (v : Fin m) :
    combine g o S j v K = o := ite_eq_right h

/-- Two words in the same group with different values are adjacent. -/
theorem adj_of_group {W : Finset (Fin d → Fin m)} {hW : Constant g W} {hsd : s < d}
    {o : Fin p → Fin r} (hρ : s.choose 9 ≤ ρ) (h : #I + 9 ≤ s) (hd : Disjoint J.1 I) {x y : ↥W}
    (hI : ∀ i ∈ I, x.1 i = y.1 i) (hdata : data g I J hρ o h x.1 = data g I J hρ o h y.1)
    (hproj : proj g J h hsd x.1 = proj g J h hsd y.1)
    (hne : value g I J x.1 ≠ value g I J y.1) : (model g o W hW hsd).graph.Adj x y := by
  obtain ⟨h1, h2⟩ := (data_eq_iff hρ o h).mp hdata
  obtain ⟨w, hw, he⟩ := direction_of_project _ _ hproj hne
  have hc : #(I ∪ J.1) = #I + 9 := by rw [card_union_of_disjoint hd.symm, J.2]
  have hS : (↑(I ∪ J.1) : Set (Fin d)).ncard = #I + 9 := by rw [Set.ncard_coe_finset, hc]
  refine ((model g o W hW hsd).edge_of_cert (S := ↑(I ∪ J.1))
    (w := fun c => if c.1 = J then w c.2 else 0) ?_ ?_ ?_ ?_ ?_).1
  · change 9 ≤ _ ∧ _ ≤ s
    rw [hS]
    omega
  · intro i hi
    rcases mem_union.mp (mem_coe.mp hi) with hi | hi
    · exact hI i hi
    · exact h1 i hi
  · intro T hT hTS j _
    have hlt := Set.ncard_lt_ncard hTS (Set.toFinite _)
    rw [hS] at hlt
    funext K
    change combine g o T j (x.1 j) K = combine g o T j (y.1 j) K
    by_cases hK : (K.1 : Set (Fin d)) ⊆ T
    · rw [combine_of_subset o hK, combine_of_subset o hK]
      refine h2 K (coe_subset.mp (hK.trans hTS.1)) _ _ fun hn => ?_
      exact level_ne (by omega) h (by omega) hn.2
    · rw [combine_of_not o hK, combine_of_not o hK]
  · intro h0
    apply hw
    funext i
    have := congrFun h0 (J, i)
    simpa using this
  · intro j hj c
    have hj' : j ∉ I ∪ J.1 := fun hh => hj (mem_coe.mpr hh)
    change ((combine g o ↑(I ∪ J.1) j (y.1 j) c.1 c.2).val : ℝ) -
      ((combine g o ↑(I ∪ J.1) j (x.1 j) c.1 c.2).val : ℝ) = ((j.val : ℝ) + 1) * _
    by_cases hK : (c.1.1 : Set (Fin d)) ⊆ ↑(I ∪ J.1)
    · rw [combine_of_subset o hK, combine_of_subset o hK, hS]
      by_cases hcJ : c.1 = J
      · simp only [ite_eq_left hcJ]
        rw [hcJ]
        exact he ⟨j, hj'⟩ c.2
      · simp only [ite_eq_right hcJ]
        rw [h2 c.1 (coe_subset.mp hK) _ j (fun hn => hcJ hn.1), sub_self, mul_zero]
    · have hcJ : c.1 ≠ J := fun hh => hK (by rw [hh]; exact coe_subset.mpr subset_union_right)
      rw [combine_of_not o hK, combine_of_not o hK, sub_self]
      simp only [ite_eq_right hcJ, mul_zero]

end LongHoles.Nine
