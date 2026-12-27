module

public import Six.PrismTriangle
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-! A binary splitting of every clique, with a common lower tag between
its two sides and strictly larger tags within either side. -/

@[expose] public section

namespace Six.Intervals
open Finset SimpleGraph
variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}

theorem lt_trans {a b c : PrismTag Ω} (hab : tagLT a b) (hbc : tagLT b c) :
    tagLT a c :=
  ⟨_root_.lt_trans hab.1 hbc.1, hab.2.trans hbc.2⟩

theorem lt_ne {a b : PrismTag Ω} (h : tagLT a b) : a ≠ b := by
  rintro rfl
  exact h.1.2 (Subset.refl _)

theorem trichotomy (r : CornerRules G D) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    (D.tag x y = D.tag x z ∧ tagLT (D.tag x y) (D.tag y z)) ∨
    (D.tag x y = D.tag y z ∧ tagLT (D.tag x y) (D.tag x z)) ∨
    (D.tag x z = D.tag y z ∧ tagLT (D.tag x z) (D.tag x y)) := by
  rcases r.triangle hxy hxz hyz with ha | hb | hc
  · exact .inl ha
  · right
    left
    rw [r.symm x y, r.symm x z]
    exact ⟨hb.1.symm, hb.1 ▸ hb.2⟩
  · right
    right
    rw [r.symm x z, r.symm y z]
    exact hc

structure Split (D : PrismLabels Ω V) (X : Finset V) (s : PrismTag Ω)
    (c : V → Bool) : Prop where
  both (b : Bool) : ∃ x ∈ X, c x = b
  same {u v : V} : u ∈ X → v ∈ X → u ≠ v → c u = c v → tagLT s (D.tag u v)
  diff {u v : V} : u ∈ X → v ∈ X → c u ≠ c v → D.tag u v = s

theorem split (r : CornerRules G D) {X : Finset V} (hX : G.IsClique X)
    (hcard : 1 < X.card) : ∃ s c, Split D X s c := by
  classical
  let A := (X ×ˢ X).filter fun t => t.1 ≠ t.2
  have hA : A.Nonempty := by
    obtain ⟨a, ha, b, hb, hne⟩ := one_lt_card.mp hcard
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hne⟩⟩
  obtain ⟨⟨x,y⟩, hxy, hmin⟩ :=
    A.exists_min_image (fun t => (D.tag t.1 t.2).1.card) hA
  obtain ⟨hm, hn⟩ := mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := mem_product.mp hm
  change x ∈ X at hx
  change y ∈ X at hy
  change x ≠ y at hn
  let s := D.tag x y
  have low {z : V} (hz : z ∈ X) (hxz : x ≠ z) :
      D.tag x z = s ∨ tagLT s (D.tag x z) := by
    by_cases h : z = y
    · subst z; exact .inl rfl
    rcases trichotomy r (hX hx hy hn) (hX hx hz hxz) (hX hy hz (Ne.symm h)) with h₁|h₂|h₃
    · exact .inl h₁.1.symm
    · exact .inr h₂.2
    · exact ((card_lt_card h₃.2.1).not_ge
        (hmin (x,z) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩, hxz⟩))).elim
  let c : V → Bool := fun v => decide (v ≠ x ∧ D.tag x v = s)
  have cx : c x = false := by simp [c]
  have cy : c y = true := by simp [c, s, hn.symm]
  have tag {v : V} (hv : v ∈ X) (hne : x ≠ v) :
      (c v = true ∧ D.tag x v = s) ∨ (c v = false ∧ tagLT s (D.tag x v)) := by
    rcases low hv hne with h|h
    · exact .inl ⟨by simp [c, hne.symm, h], h⟩
    · exact .inr ⟨by simp [c, (lt_ne h).symm], h⟩
  have casesPair {u v : V} (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
      (c u = c v ∧ tagLT s (D.tag u v)) ∨ (c u ≠ c v ∧ D.tag u v = s) := by
    by_cases hx₁ : x = u
    · subst u
      rcases tag hv hne with h|h
      · exact .inr ⟨by simp [cx,h.1], h.2⟩
      · exact .inl ⟨cx.trans h.1.symm,h.2⟩
    by_cases hx₂ : x = v
    · subst v
      rw [r.symm u x]
      rcases tag hu hx₁ with h|h
      · exact .inr ⟨by simp [cx,h.1],h.2⟩
      · exact .inl ⟨h.1.trans cx.symm,h.2⟩
    have tri := trichotomy r (hX hx hu hx₁) (hX hx hv hx₂) (hX hu hv hne)
    rcases tag hu hx₁ with ua|ua <;> rcases tag hv hx₂ with va|va
    · rw [ua.2,va.2] at tri
      rcases tri with h|h|h
      · exact .inl ⟨ua.1.trans va.1.symm,h.2⟩
      · exact (lt_ne h.2 rfl).elim
      · exact (lt_ne h.2 rfl).elim
    · rw [ua.2] at tri
      rcases tri with h|h|h
      · exact (lt_ne va.2 h.1).elim
      · exact .inr ⟨by simp [ua.1,va.1], h.1.symm⟩
      · exact (lt_ne (lt_trans va.2 h.2) rfl).elim
    · rw [va.2] at tri
      rcases tri with h|h|h
      · exact (lt_ne ua.2 h.1.symm).elim
      · exact (lt_ne (lt_trans ua.2 h.2) rfl).elim
      · exact .inr ⟨by simp [ua.1,va.1],h.1.symm⟩
    · left
      refine ⟨ua.1.trans va.1.symm,?_⟩
      rcases tri with h|h|h
      · exact lt_trans ua.2 h.2
      · exact h.1 ▸ ua.2
      · exact h.1 ▸ va.2
  refine ⟨s, c, ?_, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨x, hx, cx⟩
    · exact ⟨y, hy, cy⟩
  · intro u v hu hv hne he
    exact ((casesPair hu hv hne).resolve_right (fun h => h.1 he)).2
  · intro u v hu hv he
    exact ((casesPair hu hv (fun h => he (congrArg c h))).resolve_left (fun h => he h.1)).2

end Six.Intervals
