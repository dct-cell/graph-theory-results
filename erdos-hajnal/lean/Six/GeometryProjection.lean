module

public import Six.GeometryDefs

/-! Projection of the active table values and recovery of the common direction. -/

@[expose] public section

namespace Six.Geo

variable {D E r : ℕ} {ι : Type}

theorem grid_card (E r : ℕ) : Fintype.card (Grid E r) = r ^ E := by
  simp [Grid]

theorem projection_card [Fintype ι] [DecidableEq ι] (D E r : ℕ) (p : ι) :
    Fintype.card (Projection D E r p) =
      (2 * D * r + 1) ^ (E * (Fintype.card ι - 1)) := by
  have hn : Fintype.card {j : ι // j ≠ p} = Fintype.card ι - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j => j = p)
  unfold Projection
  rw [Fintype.card_fun, Fintype.card_fun, hn, Fintype.card_fin, Fintype.card_fin, pow_mul]

private theorem entry_le (a : Fin D) (x : Fin r) :
    (a.val + 1) * x.val ≤ D * r := Nat.mul_le_mul a.isLt x.isLt.le

def entry (a b : Fin D) (x y : Fin r) : Fin (2 * D * r + 1) :=
  ⟨(a.val + 1) * x.val + D * r - (b.val + 1) * y.val, by
    have := entry_le a x
    rw [Nat.mul_assoc]
    omega⟩

def project (c : ι → Fin D) (p : ι) (x : ι → Grid E r) : Projection D E r p :=
  fun j i => entry (c p) (c j) (x j i) (x p i)

private theorem cast_entry (a b : Fin D) (x y : Fin r) :
    ((entry a b x y).val : ℝ) =
      (a.val + (1 : ℝ)) * x.val + (D : ℝ) * r - (b.val + (1 : ℝ)) * y.val := by
  have h : (b.val + 1) * y.val ≤ (a.val + 1) * x.val + D * r :=
    (entry_le b y).trans (Nat.le_add_left _ _)
  simp only [entry, Nat.cast_sub h, Nat.cast_add, Nat.cast_mul, Nat.cast_one]

theorem project_eq_iff (c : ι → Fin D) (p : ι) (x y : ι → Grid E r) :
    project c p x = project c p y ↔ ∃ w : Dir E, Along c x y w := by
  constructor
  · intro h
    refine ⟨fun i => (((y p i).val : ℝ) - (x p i).val) / ((c p).val + (1 : ℝ)), ?_⟩
    intro j i
    rw [← mul_div_assoc, eq_div_iff (Nat.cast_add_one_ne_zero _)]
    by_cases hj : j = p
    · subst j; ring
    have he := congrArg (fun z : Fin (2 * D * r + 1) => (z.val : ℝ))
      (congrFun (congrFun h ⟨j, hj⟩) i)
    simp only [project, cast_entry] at he
    rw [← sub_eq_zero] at he ⊢
    convert congrArg Neg.neg he using 1 <;> ring
  · rintro ⟨w, hw⟩
    funext j i
    apply Fin.ext
    apply (Nat.cast_injective (R := ℝ))
    simp only [project, cast_entry]
    rw [sub_eq_iff_eq_add.mp (hw j i), sub_eq_iff_eq_add.mp (hw p i)]
    ring

variable {c : ι → Fin D} {x y z : ι → Grid E r} {w w' : Dir E}

theorem Along.ne (h : Along c x y w) (hw : w ≠ 0) (j : ι) : x j ≠ y j := by
  intro hxy
  apply hw
  funext i
  have hi := h j i
  rw [hxy, sub_self] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_add_one_ne_zero _)

theorem Along.eq_of_zero (h : Along c x y 0) : x = y := by
  funext j i
  have hi := h j i
  rw [Pi.zero_apply, mul_zero] at hi
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hi).symm)

theorem Along.symm (h : Along c x y w) : Along c y x (-w) := by
  intro j i
  rw [Pi.neg_apply, mul_neg, ← h j i, neg_sub]

theorem Along.trans (h : Along c x y w) (h' : Along c y z w') :
    Along c x z (w + w') := by
  intro j i
  rw [Pi.add_apply, mul_add, ← h j i, ← h' j i]
  ring

theorem Along.unique (h : Along c x y w) (h' : Along c x y w') (p : ι) :
    w = w' := by
  funext i
  exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero (c p).val)
    ((h p i).symm.trans (h' p i))

theorem Along.same_ends {u v : ι → Grid E r} (h : Along c x y w)
    (h' : Along c u v w') {p : ι} (hx : x p = u p) (hy : y p = v p) : w = w' := by
  funext i
  apply mul_left_cancel₀ (Nat.cast_add_one_ne_zero (c p).val)
  rw [← h p i, ← h' p i, hx, hy]

theorem direction_of_collision (c : ι → Fin D) (p : ι) {x y : ι → Grid E r}
    (h : project c p x = project c p y) (hne : x ≠ y) :
    ∃ w : Dir E, w ≠ 0 ∧ Along c x y w := by
  obtain ⟨w, hw⟩ := (project_eq_iff c p x y).mp h
  exact ⟨w, fun hzero => hne (Along.eq_of_zero (hzero ▸ hw)), hw⟩

theorem eq_of_project_eq_of_entry_eq (p : ι) (h : project c p x = project c p y)
    {j : ι} (hj : x j = y j) : x = y := by
  by_contra hne
  obtain ⟨_, hw, he⟩ := direction_of_collision _ _ h hne
  exact he.ne hw j hj

theorem fibre_card_le [Fintype ι] (c : ι → Fin D) (p : ι)
    (s : Finset (ι → Grid E r)) (h : ∀ x ∈ s, ∀ y ∈ s, project c p x = project c p y) :
    s.card ≤ r ^ E := by
  classical
  rw [← grid_card]
  let e : ↥s → Grid E r := fun x => x.val p
  have hi : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (eq_of_project_eq_of_entry_eq p
      (h _ x.property _ y.property) (j := p) hxy)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e hi

/-- The scaled pivot belongs to a common finite set, even when the pivot changes. -/
noncomputable def scaled (a : Fin D) (v : Grid E r) : Dir E :=
  fun i => ((v i).val : ℝ) / ((a.val : ℝ) + 1)

theorem scaled_injective (a : Fin D) : Function.Injective (scaled (E := E) (r := r) a) := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [scaled] at hi
  exact Fin.ext (Nat.cast_injective
    ((div_left_inj' (Nat.cast_add_one_ne_zero a.val)).mp hi))

theorem Along.scaled_sub (h : Along c x y w) (j : ι) :
    scaled (c j) (y j) - scaled (c j) (x j) = w := by
  funext i
  simp only [Pi.sub_apply, scaled, ← sub_div, h j i]
  exact mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero _)

noncomputable def pivots (D E r : ℕ) : Finset (Dir E) := by
  classical
  exact Finset.univ.image (fun t : Fin D × Grid E r => scaled t.1 t.2)

theorem scaled_mem_pivots (a : Fin D) (x : Grid E r) : scaled a x ∈ pivots D E r := by
  classical
  exact Finset.mem_image.mpr ⟨(a, x), Finset.mem_univ _, rfl⟩

theorem pivots_card_le (D E r : ℕ) : (pivots D E r).card ≤ D * r ^ E := by
  classical
  unfold pivots
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, grid_card]

theorem pivot_inj_on_fibre (c : ι → Fin D) (p : ι)
    {x y : ι → Grid E r} (h : project c p x = project c p y)
    (he : scaled (c p) (x p) = scaled (c p) (y p)) : x = y :=
  eq_of_project_eq_of_entry_eq p h (j := p) (scaled_injective (c p) he)

end Six.Geo
