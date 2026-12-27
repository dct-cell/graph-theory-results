module

public import ErdosHajnal.Rotation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Order

/-!
# The criterion (Proposition 2.1)

The vertices of the graphs are tuples in `[m]^d`, and `agree x y` is the set `S(x, y)` of the
coordinates on which `x` and `y` agree.
-/

@[expose] public section

open SimpleGraph Finset

namespace ErdosHajnal

/-- The set `[m]^d`. -/
abbrev Word (d m : ℕ) := Fin d → Fin m

variable {d m : ℕ}

/-- The set `S(x, y)` of the coordinates on which `x` and `y` agree. -/
def agree (x y : Word d m) : Finset (Fin d) := univ.filter fun j => x j = y j

@[simp] theorem mem_agree {x y : Word d m} {j : Fin d} : j ∈ agree x y ↔ x j = y j := by
  simp [agree]

theorem agree_comm (x y : Word d m) : agree x y = agree y x := by
  ext j; simp [eq_comm]

theorem exists_notMem_agree {x y : Word d m} (h : x ≠ y) : ∃ j, j ∉ agree x y := by
  by_contra! hh
  exact h (funext fun j => mem_agree.1 (hh j))

/-- Three sets can be ordered such that the first two are equal and contained in the third. -/
def Ordered (A B C : Finset (Fin d)) : Prop :=
  (A = B ∧ B ⊆ C) ∨ (A = C ∧ C ⊆ B) ∨ (B = C ∧ C ⊆ A)

variable {V : Finset (Word d m)} {G : SimpleGraph ↥V} {Q : Type*}
  {f : Finset (Fin d) → ↥V → Fin d → Q}

/-- Condition (2.1). -/
def Separates (G : SimpleGraph ↥V) (f : Finset (Fin d) → ↥V → Fin d → Q) : Prop :=
  ∀ x y : ↥V, x ≠ y → ¬ G.Adj x y → ∀ j ∉ agree x.1 y.1,
    f (agree x.1 y.1) x j ≠ f (agree x.1 y.1) y j

/-- Condition (i) of Proposition 2.1. -/
def CondOne (G : SimpleGraph ↥V) : Prop :=
  ∀ x y z : ↥V, x ≠ y → x ≠ z → y ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
    Ordered (agree x.1 y.1) (agree x.1 z.1) (agree y.1 z.1)

/-- Condition (ii) of Proposition 2.1. -/
def CondTwo (G : SimpleGraph ↥V) (f : Finset (Fin d) → ↥V → Fin d → Q) : Prop :=
  ∀ u u' v : ↥V, G.Adj u u' → ¬ G.Adj u v → ¬ G.Adj u' v →
    ¬ agree u.1 v.1 ⊂ agree u'.1 v.1 ∧ ¬ agree u'.1 v.1 ⊂ agree u.1 v.1 ∧
    (agree u.1 v.1 = agree u'.1 v.1 → f (agree u.1 v.1) u = f (agree u.1 v.1) u')

/-- Two vertices that may be occupied at the same time. -/
def Free (G : SimpleGraph ↥V) (x y : ↥V) : Prop := x ≠ y ∧ ¬ G.Adj x y

theorem Free.symm {x y : ↥V} (h : Free G x y) : Free G y x :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/-- A slide from `u` to `u'` does not change the relation between `S(u, v)` and `S(v, w)`. -/
theorem slide_relation (h1 : CondOne G) (h2 : CondTwo G f) {u u' v w : ↥V} (hu : G.Adj u u')
    (uv : Free G u v) (uw : Free G u w) (vw : Free G v w) (uv' : Free G u' v) (uw' : Free G u' w) :
    (agree u.1 v.1 ⊂ agree v.1 w.1 → agree u'.1 v.1 ⊂ agree v.1 w.1) ∧
    (agree u.1 v.1 = agree v.1 w.1 → agree u'.1 v.1 = agree v.1 w.1) ∧
    (agree v.1 w.1 ⊂ agree u.1 v.1 → agree v.1 w.1 ⊂ agree u'.1 v.1) := by
  have a := h1 u v w uv.1 uw.1 vw.1 uv.2 uw.2 vw.2
  have b := h1 u' v w uv'.1 uw'.1 vw.1 uv'.2 uw'.2 vw.2
  obtain ⟨c1, c2, -⟩ := h2 u u' v hu uv.2 uv'.2
  unfold Ordered at a b
  have ha : agree u.1 v.1 ≤ agree v.1 w.1 ∨ agree v.1 w.1 ≤ agree u.1 v.1 := by
    rcases a with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (h ▸ h')
    · exact Or.inl h.le
    · exact Or.inr h'
  have hb : agree u'.1 v.1 ≤ agree v.1 w.1 ∨ agree v.1 w.1 ≤ agree u'.1 v.1 := by
    rcases b with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl (h ▸ h')
    · exact Or.inl h.le
    · exact Or.inr h'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases hb with hb | hb
    · rcases hb.lt_or_eq with hb | hb
      · exact hb
      · exact absurd (hb ▸ h) c1
    · exact absurd (h.trans_le hb) c1
  · rcases hb with hb | hb
    · rcases hb.lt_or_eq with hb | hb
      · exact absurd (h ▸ hb) c2
      · exact hb
    · rcases hb.lt_or_eq with hb | hb
      · exact absurd (h ▸ hb) c1
      · exact hb.symm
  · rcases hb with hb | hb
    · exact absurd (hb.trans_lt h) c2
    · rcases hb.lt_or_eq with hb | hb
      · exact hb
      · exact absurd (hb ▸ h) c2

/-- `S(x, y) = S(x, z) ⊊ S(y, z)`, see (2.2). -/
def Strict (x y z : ↥V) : Prop :=
  agree x.1 y.1 = agree x.1 z.1 ∧ agree x.1 z.1 ⊂ agree y.1 z.1

theorem Strict.swap {x y z : ↥V} (h : Strict x y z) : Strict x z y :=
  ⟨h.1.symm, by rw [agree_comm z.1 y.1, h.1]; exact h.2⟩

theorem Strict.not {x y z : ↥V} (h : Strict x y z) : ¬ Strict y z x := by
  rintro ⟨h', -⟩
  have := h.2
  rw [h', agree_comm y.1 x.1, h.1] at this
  exact this.ne rfl

/-- (2.2) is preserved if the token at `x` moves. -/
theorem Strict.move_first (h1 : CondOne G) (h2 : CondTwo G f) {x x' y z : ↥V} (h : Strict x y z)
    (hx : G.Adj x x') (xy : Free G x y) (xz : Free G x z) (yz : Free G y z)
    (xy' : Free G x' y) (xz' : Free G x' z) : Strict x' y z := by
  have a := (slide_relation h1 h2 hx xy xz yz xy' xz').1 (h.1 ▸ h.2)
  have b := (slide_relation h1 h2 hx xz xy yz.symm xz' xy').1
    (by rw [agree_comm z.1 y.1]; exact h.2)
  rw [agree_comm z.1 y.1] at b
  refine ⟨?_, b⟩
  rcases h1 x' y z xy'.1 xz'.1 yz.1 xy'.2 xz'.2 yz.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h a.ne
  · exact absurd h b.ne

/-- (2.2) is preserved if the token at `y` moves. -/
theorem Strict.move_second (h1 : CondOne G) (h2 : CondTwo G f) {x y y' z : ↥V} (h : Strict x y z)
    (hy : G.Adj y y') (xy : Free G x y) (xz : Free G x z) (yz : Free G y z)
    (xy' : Free G x y') (yz' : Free G y' z) : Strict x y' z := by
  have a := (slide_relation h1 h2 hy xy.symm yz xz xy'.symm yz').2.1
    (by rw [agree_comm y.1 x.1]; exact h.1)
  have b := (slide_relation h1 h2 hy yz xy.symm xz.symm yz' xy'.symm).2.2
    (by rw [agree_comm z.1 x.1]; exact h.2)
  rw [agree_comm y'.1 x.1] at a
  rw [agree_comm z.1 x.1] at b
  exact ⟨a, b⟩

/-- If the three sets of common coordinates coincide, they are not changed by a slide, and the
moving token keeps its image. -/
theorem flat_slide (h1 : CondOne G) (h2 : CondTwo G f) {S : Finset (Fin d)} {x x' y z : ↥V}
    (e1 : agree x.1 y.1 = S) (e2 : agree x.1 z.1 = S) (e3 : agree y.1 z.1 = S) (hx : G.Adj x x')
    (xy : Free G x y) (xz : Free G x z) (yz : Free G y z) (xy' : Free G x' y)
    (xz' : Free G x' z) : agree x'.1 y.1 = S ∧ agree x'.1 z.1 = S ∧ f S x = f S x' := by
  have a := (slide_relation h1 h2 hx xy xz yz xy' xz').2.1 (e1.trans e3.symm)
  have b := (slide_relation h1 h2 hx xz xy yz.symm xz' xy').2.1
    (by rw [agree_comm z.1 y.1, e2, e3])
  rw [agree_comm z.1 y.1] at b
  refine ⟨a.trans e3, b.trans e3, ?_⟩
  have := (h2 x x' y hx xy.2 xy'.2).2.2 (e1.trans (a.trans e3).symm)
  rwa [e1] at this

/-- First part of Proposition 2.1: there is no rotation. -/
theorem no_rotation (h0 : Separates G f) (h1 : CondOne G) (h2 : CondTwo G f) :
    ¬ AdmitsRotation G := by
  rintro ⟨t, ht, hr⟩
  -- if (2.2) holds at the beginning, then the token at `x` is always the same
  have key : ∀ k : Fin 3, ∀ u, Relation.ReflTransGen (Slide G) t u →
      Placed G u ∧ (Strict (t k) (t (k + 1)) (t (k + 2)) → Strict (u k) (u (k + 1)) (u (k + 2))) := by
    intro k u hu
    induction hu with
    | refl => exact ⟨ht, id⟩
    | @tail u u' _ hm ih =>
      obtain ⟨hu, ih⟩ := ih
      obtain ⟨hu', i, hi, hj⟩ := hm
      refine ⟨hu', fun h0 => ?_⟩
      have h := ih h0
      have k1 : k ≠ k + 1 := by fin_cases k <;> decide
      have k2 : k ≠ k + 2 := by fin_cases k <;> decide
      have k3 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
      have hcases : i = k ∨ i = k + 1 ∨ i = k + 2 := by fin_cases k <;> fin_cases i <;> decide
      have a1 := hu' _ _ k1
      have a2 := hu' _ _ k2
      have a3 := hu' _ _ k3
      rcases hcases with rfl | rfl | rfl
      · rw [hj _ k1.symm] at a1 ⊢
        rw [hj _ k2.symm] at a2 ⊢
        exact h.move_first h1 h2 hi (hu _ _ k1) (hu _ _ k2) (hu _ _ k3) a1 a2
      · rw [hj _ k1] at a1 ⊢
        rw [hj _ k3.symm] at a3 ⊢
        exact h.move_second h1 h2 hi (hu _ _ k1) (hu _ _ k2) (hu _ _ k3) a1 a3
      · rw [hj _ k2] at a2 ⊢
        rw [hj _ k3] at a3 ⊢
        exact (h.swap.move_second h1 h2 hi (hu _ _ k2) (hu _ _ k1) (Free.symm (hu _ _ k3)) a2
          (Free.symm a3)).swap
  have none : ∀ k : Fin 3, ¬ Strict (t k) (t (k + 1)) (t (k + 2)) := by
    intro k hk
    have h := (key k _ hr).2 hk
    have e : k + 2 + 1 = k := by fin_cases k <;> decide
    have e' : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
    simp only [e, e'] at h
    exact hk.not h
  -- so the three sets coincide
  obtain ⟨S, hS⟩ : ∃ S, S = agree (t 1).1 (t 2).1 := ⟨_, rfl⟩
  have flat : agree (t 0).1 (t 1).1 = S ∧ agree (t 0).1 (t 2).1 = S := by
    have a := h1 (t 0) (t 1) (t 2) (ht 0 1 (by decide)).1 (ht 0 2 (by decide)).1
      (ht 1 2 (by decide)).1 (ht 0 1 (by decide)).2 (ht 0 2 (by decide)).2 (ht 1 2 (by decide)).2
    rw [hS]
    rcases a with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases h'.eq_or_ssubset with e | e
      · exact ⟨h.trans e, e⟩
      · exact absurd ⟨h, e⟩ (none 0)
    · rcases h'.eq_or_ssubset with e | e
      · exact ⟨h, e.symm⟩
      · refine absurd ⟨?_, ?_⟩ (none 1)
        · change agree (t 1).1 (t 2).1 = agree (t 1).1 (t 0).1
          rw [agree_comm (t 1).1 (t 0).1, h]
        · change agree (t 1).1 (t 0).1 ⊂ agree (t 2).1 (t 0).1
          rw [agree_comm (t 1).1 (t 0).1, h, agree_comm (t 2).1 (t 0).1]
          exact e
    · rcases h'.eq_or_ssubset with e | e
      · exact ⟨e.symm, h⟩
      · refine absurd ⟨?_, ?_⟩ (none 2)
        · change agree (t 2).1 (t 0).1 = agree (t 2).1 (t 1).1
          rw [agree_comm (t 2).1 (t 0).1, h, agree_comm]
        · change agree (t 2).1 (t 1).1 ⊂ agree (t 0).1 (t 1).1
          rw [agree_comm (t 2).1 (t 1).1]
          exact e
  have flat0 : ∀ i j : Fin 3, i ≠ j → agree (t i).1 (t j).1 = S := by
    have s1 := (agree_comm (t 1).1 (t 0).1).trans flat.1
    have s2 := (agree_comm (t 2).1 (t 0).1).trans flat.2
    have s3 := (agree_comm (t 2).1 (t 1).1).trans hS.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact flat.1 | exact flat.2 | exact hS.symm | exact s1 |
        exact s2 | exact s3
  -- the sets remain equal to `S`, and every token keeps its image under `f S`
  have keep : ∀ u, Relation.ReflTransGen (Slide G) t u → Placed G u ∧
      (∀ i j : Fin 3, i ≠ j → agree (u i).1 (u j).1 = S) ∧ ∀ i, f S (t i) = f S (u i) := by
    intro u hu
    induction hu with
    | refl => exact ⟨ht, flat0, fun _ => rfl⟩
    | @tail u u' _ hm ih =>
      obtain ⟨hu, hfl, hsame⟩ := ih
      obtain ⟨hu', i, hi, hj⟩ := hm
      have k1 : i ≠ i + 1 := by fin_cases i <;> decide
      have k2 : i ≠ i + 2 := by fin_cases i <;> decide
      have k3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have a1 := hu' _ _ k1
      have a2 := hu' _ _ k2
      rw [hj _ k1.symm] at a1
      rw [hj _ k2.symm] at a2
      obtain ⟨g1, g2, g3⟩ := flat_slide h1 h2 (hfl _ _ k1) (hfl _ _ k2) (hfl _ _ k3) hi
        (hu _ _ k1) (hu _ _ k2) (hu _ _ k3) a1 a2
      have hcases : ∀ j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by
        intro j; fin_cases i <;> fin_cases j <;> decide
      refine ⟨hu', ?_, ?_⟩
      · intro j l hjl
        rcases hcases j with rfl | rfl | rfl <;> rcases hcases l with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hjl
          | (rw [hj _ k1.symm]; exact g1)
          | (rw [hj _ k2.symm]; exact g2)
          | (rw [hj _ k1.symm, agree_comm]; exact g1)
          | (rw [hj _ k2.symm, agree_comm]; exact g2)
          | (rw [hj _ k1.symm, hj _ k2.symm]; exact hfl _ _ hjl)
      · intro j
        by_cases h : j = i
        · subst h; exact (hsame j).trans g3
        · rw [hj j h]; exact hsame j
  -- the first token ends at the starting vertex of the second one
  have h01 : t 0 ≠ t 1 := (ht 0 1 (by decide)).1
  obtain ⟨j, hj⟩ := exists_notMem_agree (fun h => h01 (Subtype.ext h))
  refine h0 (t 0) (t 1) h01 (ht 0 1 (by decide)).2 j hj ?_
  rw [flat.1]
  exact congrFun ((keep _ hr).2.2 0) j

/-- Second part of Proposition 2.1: `|U| ≤ |Q|^k` for every independent set `U` if `|S(x, y)|`
takes at most `k` values, namely those in `K`. -/
theorem card_le_of_sizes [Fintype Q] [Nonempty Q] (h0 : Separates G f) (h1 : CondOne G)
    (K : Finset ℕ) (U : Finset ↥V) (hU : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (hK : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → #(agree x.1 y.1) ∈ K) : #U ≤ Fintype.card Q ^ #K := by
  classical
  induction hn : #K generalizing K U with
  | zero =>
    rw [pow_zero, card_le_one]
    intro x hx y hy
    by_contra hxy
    exact notMem_empty _ (card_eq_zero.1 hn ▸ hK x hx y hy hxy)
  | succ n ih =>
    by_cases hu : #U ≤ 1
    · exact hu.trans (Nat.one_le_pow _ _ Fintype.card_pos)
    -- a pair `x, y` for which `|S(x, y)|` is smallest
    obtain ⟨p, hp, hmin⟩ := exists_min_image U.offDiag (fun p => #(agree p.1.1 p.2.1)) (by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (not_le.1 hu)
      exact ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩⟩)
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.1 hp
    obtain ⟨S, hS⟩ : ∃ S, S = agree x.1 y.1 := ⟨_, rfl⟩
    simp only [← hS] at hmin hx hy hxy
    have hle : ∀ u ∈ U, S ⊆ agree x.1 u.1 := by
      intro u huU
      by_cases hux : u = x
      · subst hux; intro j _; exact mem_agree.2 rfl
      by_cases huy : u = y
      · subst huy; exact hS.le
      have hm := hmin (x, u) (mem_offDiag.2 ⟨hx, huU, Ne.symm hux⟩)
      rcases h1 x y u hxy (Ne.symm hux) (Ne.symm huy) (hU x hx y hy) (hU x hx u huU)
        (hU y hy u huU) with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [hS, h]
      · rw [hS, h]; exact h'
      · rw [← h, ← hS] at h'
        exact (eq_of_subset_of_card_le h' hm).ge
    have hle' : ∀ u ∈ U, ∀ v ∈ U, S ⊆ agree u.1 v.1 := fun u hu v hv j hj =>
      mem_agree.2 ((mem_agree.1 (hle u hu hj)).symm.trans (mem_agree.1 (hle v hv hj)))
    obtain ⟨j, hj⟩ := exists_notMem_agree (fun h => hxy (Subtype.ext h))
    rw [← hS] at hj
    have hs : #S ∈ K := hS ▸ hK x hx y hy hxy
    rw [pow_succ', ← card_univ, ← smul_eq_mul]
    -- the classes given by the `j`th entry of `f S`
    refine (card_eq_sum_card_fiberwise (f := fun u => f S u j) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))).le.trans (sum_le_card_nsmul _ _ _ fun c _ => ?_)
    refine ih (K.erase #S) _ ?_ ?_ (by rw [card_erase_of_mem hs, hn]; rfl)
    · exact fun u hu v hv => hU u (mem_filter.1 hu).1 v (mem_filter.1 hv).1
    · intro u hu v hv huv
      obtain ⟨hu, huc⟩ := mem_filter.1 hu
      obtain ⟨hv, hvc⟩ := mem_filter.1 hv
      refine mem_erase.2 ⟨fun he => ?_, hK u hu v hv huv⟩
      have e := eq_of_subset_of_card_le (hle' u hu v hv) he.le
      exact h0 u v huv (hU u hu v hv) j (e ▸ hj) (e ▸ huc.trans hvc.symm)

/-- **Proposition 2.1.** -/
theorem proposition_2_1 [Fintype Q] [Nonempty Q] (h0 : Separates G f) (h1 : CondOne G)
    (h2 : CondTwo G f) : ¬ AdmitsRotation G ∧ ∀ K : Finset ℕ,
      (∀ x y : ↥V, x ≠ y → ¬ G.Adj x y → #(agree x.1 y.1) ∈ K) →
      G.indepNum ≤ Fintype.card Q ^ #K := by
  refine ⟨no_rotation h0 h1 h2, fun K hK => ?_⟩
  obtain ⟨U, hU⟩ := G.exists_isNIndepSet_indepNum
  have ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hU.isIndepSet hx hy hxy.ne hxy
  rw [← hU.card_eq]
  exact card_le_of_sizes h0 h1 K U ind fun x hx y hy hxy => hK x y hxy (ind x hx y hy)

end ErdosHajnal
