module

public import Six.GeometryBound
public import Six.DirectionDefs
public import Six.MarkerDefs

/-! An independent collection in one projection class has few distinct table
and marker pairs.  Large marker fibres are tested first using the direction
policy on the scaled pivots. -/

@[expose] public section

namespace Six.Geo

open Finset
open scoped Classical

variable {ι P T I J C : Type} {D E r k kM : ℕ}

/-- In one projection class, forbidding simultaneous success of the two
filters gives the required independent-set bound.  The function `eval` fills
in any extra positions required by the direction filter. -/
theorem class_bound [Fintype ι]
    (c : ι → Fin D) (p : ι)
    (π : DirectionPolicy P T I J (Dir E) (Grid E r) (pivots D E r) k)
    (μ : Marker C (Grid E r) kM)
    (lab : P) (tag : T) (payload : I → Grid E r) (col : C)
    (eval : (ι → Grid E r) → J → Grid E r)
    (s : Finset ((ι → Grid E r) × Grid E r))
    (hproj : ∀ x ∈ s, ∀ y ∈ s, project c p x.1 = project c p y.1)
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      π.ok lab w tag payload (eval x.1) (eval y.1) → μ.rel x.2 y.2 col → False) :
    s.card ≤ k * r ^ E + r ^ E * kM := by
  by_cases hs : s.Nonempty
  · obtain ⟨dflt, _⟩ := hs
    let X := s.image Prod.fst
    let Y (x : ι → Grid E r) := (s.filter (fun a => a.1 = x)).image Prod.snd
    have hY (x : ι → Grid E r) (y : Grid E r) : y ∈ Y x ↔ (x, y) ∈ s := by
      constructor
      · intro hy
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hy
        obtain ⟨hm, ha⟩ := mem_filter.mp hab
        exact ha ▸ hm
      · intro hy
        exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hy, rfl⟩, rfl⟩
    have hf : ∀ x ∈ X, ∀ y ∈ X, project c p x = project c p y := by
      intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
      exact hproj _ hx' _ hy'
    have hX : X.card ≤ r ^ E := fibre_card_le _ _ X hf
    let big := X.filter (fun x => kM ≤ (Y x).card)
    let ψ (x : ι → Grid E r) := scaled (c p) (x p)
    have hi : Set.InjOn ψ (↑X : Set (ι → Grid E r)) := by
      intro x hx y hy hxy
      exact pivot_inj_on_fibre c p (hf x hx y hy) hxy
    let g (v : Dir E) :=
      if h : ∃ x ∈ X, ψ x = v then eval h.choose else eval dflt.1
    have hg (x : ι → Grid E r) (hx : x ∈ X) : g (ψ x) = eval x := by
      have hx' : ∃ a ∈ X, ψ a = ψ x := ⟨x, hx, rfl⟩
      unfold g
      rw [dite_eq_left hx']
      exact congrArg eval (hi hx'.choose_spec.1 hx hx'.choose_spec.2)
    have hbig : big.card ≤ k := by
      by_contra! hb
      have hV : big.image ψ ⊆ pivots D E r := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := mem_image.mp hv
        exact scaled_mem_pivots _ _
      have hcard : k ≤ (big.image ψ).card := by
        have hbi : Set.InjOn ψ (↑big : Set (ι → Grid E r)) := by
          intro x hx y hy hxy
          exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
        rw [card_image_of_injOn hbi]
        exact hb.le
      obtain ⟨u, hu, v, hv, hne, hok⟩ := π.rich lab tag payload _ g hV hcard
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
      obtain ⟨hxX, hxY⟩ := mem_filter.mp hx
      obtain ⟨hyX, hyY⟩ := mem_filter.mp hy
      obtain ⟨a, ha, b, hb', hrel⟩ := μ.rich (Y x) (Y y) col hxY hyY
      obtain ⟨w, hw, halong⟩ := direction_of_collision c p (hf x hxX y hyX)
        (fun he => hne (congrArg ψ he))
      have he : ψ y - ψ x = w := halong.scaled_sub p
      rw [hg x hxX, hg y hyX, he] at hok
      exact hind (x, a) ((hY x a).mp ha) (y, b) ((hY y b).mp hb') w hw halong hok hrel
    have hsum : s.card = ∑ x ∈ X, (Y x).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (s := s) (t := X)
        (fun a ha => mem_image_of_mem _ ha)]
      apply sum_congr rfl
      intro x _
      symm
      apply card_image_of_injOn
      intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    rw [hsum, ← sum_filter_add_sum_filter_not X (fun x => kM ≤ (Y x).card)]
    apply Nat.add_le_add
    · apply le_trans (sum_le_card_nsmul _ _ (r ^ E) ?_)
      · exact Nat.mul_le_mul_right _ hbig
      · intro x _
        simpa only [grid_card] using card_le_univ (Y x)
    · apply le_trans (sum_le_card_nsmul _ _ kM ?_)
      · exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hX)
      · intro x hx
        exact le_of_not_ge (mem_filter.mp hx).2
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

/-- Bound the number of independent tuples, across all classes at once. -/
theorem classes_bound [Fintype ι] [DecidableEq ι]
    (c : ι → Fin D) (p : ι)
    (π : DirectionPolicy P T I J (Dir E) (Grid E r) (pivots D E r) k)
    (μ : Marker C (Grid E r) kM)
    (lab : P) (tag : T) (payload : I → Grid E r) (col : C)
    (eval : (ι → Grid E r) → J → Grid E r)
    (s : Finset ((ι → Grid E r) × Grid E r))
    (hind : ∀ x ∈ s, ∀ y ∈ s, ∀ w : Dir E, w ≠ 0 → Along c x.1 y.1 w →
      π.ok lab w tag payload (eval x.1) (eval y.1) → μ.rel x.2 y.2 col → False) :
    s.card ≤ (2 * D * r + 1) ^ (E * (Fintype.card ι - 1)) *
      (k * r ^ E + r ^ E * kM) := by
  rw [← projection_card D E r p]
  apply group_bound c p
  intro a
  apply class_bound c p π μ lab tag payload col eval
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx y hy
    exact hind _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1

end Six.Geo
