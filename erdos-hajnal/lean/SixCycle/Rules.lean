module

public import SixCycle.Labels
import Mathlib.Combinatorics.Pigeonhole

/-!
# How the three rules follow

In the graph of the construction the vertices are words, and the three rules for the labels follow
from three groups of facts:

* `AgreementFacts`: how the sets of rows and blocks on which the words agree are related;
* `ColourFacts`: what follows from the auxiliary graph `J`, which has no triangles and no
  four-cycles and whose edges are coloured by the labels;
* `DirectionFacts`: rule (B), and what follows from the restriction to allowed pairs if a four-cycle
  has opposite edges with the same set of rows.

`Rules.of_facts` deduces the rules. For rule (A), the two smallest of the three sets of rows of a
triangle are equal, and then `J` gives equal labels. For rule (C) we assume that it fails for a
four-cycle. Then no edge has its set of rows contained in that of the next edge, while opposite
edges have the same set of rows. This is impossible by `DirectionFacts`.

`Rules.cliqueNum_le` bounds the cliques: if every set of rows of an edge has a level between `1` and
`R`, and larger sets have larger levels, then `ω(G) ≤ 2 ^ R`.
-/

@[expose] public section

open SimpleGraph Finset

namespace SixCycle

/-! ### The facts -/

variable {Ω V : Type}

/-- Facts about the places at which the words agree. -/
structure AgreementFacts (G : SimpleGraph V) (D : Labels Ω V) : Prop where
  symm (x y : V) : D.label x y = D.label y x
  /-- If `x` agrees with `y` and with `z` on a row, then `y` and `z` agree on this row. -/
  trans {x y z : V} {i : Finset Ω} : i ∈ D.rows x y → i ∈ D.rows x z → i ∈ D.rows y z
  /-- If `yz` is an edge, then of the two sets of rows on which `x` agrees with `y` and with `z`,
  one contains the other. -/
  compare {x y z : V} : G.Adj y z → D.rows x y ⊆ D.rows x z ∨ D.rows x z ⊆ D.rows x y
  /-- If two edges of a triangle have the same label, and the set of rows of the third edge strictly
  contains theirs, then the set of positions of the third edge contains theirs. -/
  set_subset {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.label x y = D.label x z → D.rows x y ⊂ D.rows y z → D.set x y ⊆ D.set y z
  /-- If `y` and `z` agree on a row on which `x` and `y` differ, then the edges `xy` and `xz` have
  the same label. -/
  label_eq_of_row {x y z : V} : G.Adj x y → G.Adj x z →
    ¬ D.rows y z ⊆ D.rows x y → D.label x y = D.label x z
  /-- The same conclusion for smaller blocks: suppose that the edges `wy` and `wz` have the same
  label, that its set of rows is contained in those of `xy` and `xz`, and that its set of positions
  is not contained in that of `xy`. -/
  label_eq_of_block {x y z w : V} : G.Adj x y → G.Adj x z → G.Adj w y → G.Adj w z →
    D.label w y = D.label w z → D.rows w y ⊆ D.rows x y → D.rows w y ⊆ D.rows x z →
    ¬ D.set w y ⊆ D.set x y → D.label x y = D.label x z
  /-- Let `xy` and `zw` be opposite edges of a four-cycle. If `y` and `z` agree on some row, `w` and
  `x` agree on some row, and these two rows belong neither to `xy` nor to `zw`, then `xy` and `zw`
  have the same set of rows. -/
  rows_eq_of_opposite {x y z w : V} : FourCycle G x y z w →
    (∃ i ∈ D.rows y z, i ∉ D.rows x y ∧ i ∉ D.rows z w) →
    (∃ i ∈ D.rows w x, i ∉ D.rows x y ∧ i ∉ D.rows z w) → D.rows x y = D.rows z w

/-- Facts that follow from the graph `J`. -/
structure ColourFacts (G : SimpleGraph V) (D : Labels Ω V) : Prop where
  /-- If two edges of a triangle have the same set of rows and it is contained in that of the third
  edge, then the two edges have the same label and the third set of rows is strictly larger. -/
  triangle {x y z : V} : G.Adj x y → G.Adj x z → G.Adj y z →
    D.rows x y = D.rows x z → D.rows x y ⊆ D.rows y z →
    D.label x y = D.label x z ∧ D.rows x y ⊂ D.rows y z
  /-- If the set of rows of one edge of a four-cycle is contained in the other three, then the label
  of this edge occurs again on the four-cycle. -/
  label_repeats {x y z w : V} : FourCycle G x y z w →
    D.rows x y ⊆ D.rows y z → D.rows x y ⊆ D.rows z w → D.rows x y ⊆ D.rows w x →
    D.label x y = D.label y z ∨ D.label x y = D.label z w ∨ D.label x y = D.label w x
  /-- If opposite edges of a four-cycle have the same label and all four edges have the same set of
  rows, then all four labels are equal. -/
  label_eq {x y z w : V} : FourCycle G x y z w → D.rows x y = D.rows y z →
    D.label x y = D.label z w → D.label y z = D.label w x → D.label x y = D.label y z

/-- Rule (B) and two facts that follow from the restriction to allowed pairs. -/
structure DirectionFacts (G : SimpleGraph V) (D : Labels Ω V) : Prop where
  /-- Rule (B). -/
  nested {x y z : V} : G.Adj x y → G.Adj x z → Smaller (D.label x y) (D.label x z) → G.Adj y z
  /-- Let `P` be the set of rows of the opposite edges `xy` and `zw` of a four-cycle, and let `Q` be
  that of `yz` and `wx`. Then `P ⊆ Q` or `Q ⊆ P`. -/
  rows_comparable {x y z w : V} : FourCycle G x y z w →
    D.rows x y = D.rows z w → D.rows y z = D.rows w x →
    D.rows x y ⊆ D.rows y z ∨ D.rows y z ⊆ D.rows x y
  /-- If the opposite edges `xy` and `zw` of a four-cycle have the same label, and the sets of rows
  of the other two edges strictly contain theirs, then the set of positions of `yz` contains that of
  `xy`. -/
  set_subset {x y z w : V} : FourCycle G x y z w →
    D.label x y = D.label z w → D.rows x y ⊂ D.rows y z → D.rows x y ⊂ D.rows w x →
    D.set x y ⊆ D.set y z

variable {G : SimpleGraph V} {D : Labels Ω V} {x y z w : V}

theorem Labels.rows_eq_of_label_eq (h : D.label x y = D.label z w) : D.rows x y = D.rows z w :=
  congrArg Prod.fst h

/-! ### Rule (A) -/

namespace AgreementFacts

theorem rows_symm (g : AgreementFacts G D) (x y : V) : D.rows x y = D.rows y x :=
  Labels.rows_eq_of_label_eq (g.symm x y)

/-- If `x` agrees with `z` on all rows on which it agrees with `y`, then `y` and `z` also agree on
these rows. -/
theorem rows_subset (g : AgreementFacts G D) (h : D.rows x y ⊆ D.rows x z) :
    D.rows x y ⊆ D.rows y z := fun _ hi => g.trans hi (h hi)

/-- If the set of rows of an edge `xy` is contained in that of `x`, `z`, then it is equal to the set
of rows of `x`, `z` or of `y`, `z`. -/
theorem rows_eq_or_rows_eq (g : AgreementFacts G D) (hxy : G.Adj x y)
    (h : D.rows x y ⊆ D.rows x z) : D.rows x y = D.rows x z ∨ D.rows y z = D.rows y x := by
  rcases g.compare (x := z) hxy with h' | h'
  · left
    apply h.antisymm
    rw [g.rows_symm x z]
    exact g.rows_subset h'
  · right
    rw [g.rows_symm y x]
    apply Subset.antisymm _ (g.rows_subset h)
    rw [g.rows_symm y z, g.rows_symm x y]
    exact g.rows_subset h'

theorem apex_of_rows_eq (g : AgreementFacts G D) (m : ColourFacts G D) (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) (h : D.rows x y = D.rows x z) : D.Apex x y z := by
  obtain ⟨hl, hs⟩ := m.triangle hxy hxz hyz h (g.rows_subset h.subset)
  exact ⟨hl, hs, g.set_subset hxy hxz hyz hl hs⟩

/-- Rule (A). -/
theorem triangle (g : AgreementFacts G D) (m : ColourFacts G D) (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) : D.Apex x y z ∨ D.Apex y z x ∨ D.Apex z x y := by
  rcases g.compare (x := x) hyz with h | h
  · rcases g.rows_eq_or_rows_eq hxy h with h | h
    · exact .inl (g.apex_of_rows_eq m hxy hxz hyz h)
    · exact .inr (.inl (g.apex_of_rows_eq m hyz hxy.symm hxz.symm h))
  · rcases g.rows_eq_or_rows_eq hxz h with h | h
    · exact .inl (g.apex_of_rows_eq m hxy hxz hyz h.symm)
    · exact .inr (.inr (g.apex_of_rows_eq m hxz.symm hyz.symm hxy h.symm))

end AgreementFacts

/-! ### Rule (C) -/

theorem Labels.Corners.of_rotate (h : D.Corners y z w x) : D.Corners x y z w := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inr ⟨h₁.symm, h₂.symm⟩
  · exact .inl ⟨h₂, h₁⟩

namespace FourCycle

theorem rotate (s : FourCycle G x y z w) : FourCycle G y z w x :=
  ⟨s.yz, s.zw, s.wx, s.xy, s.not_yw, fun h => s.not_xz h.symm, s.ne_yw, s.ne_xz.symm⟩

theorem reverse (s : FourCycle G x y z w) : FourCycle G x w z y :=
  ⟨s.wx.symm, s.zw.symm, s.yz.symm, s.xy.symm, s.not_xz, fun h => s.not_yw h.symm, s.ne_xz,
    s.ne_yw.symm⟩

/-- Suppose that the two edges at `x` have the same label, but the two edges at `z` do not. Then the
set of rows of `xy` is contained in that of `zy`. -/
theorem rows_subset (s : FourCycle G x y z w) (g : AgreementFacts G D)
    (h : D.label x y = D.label x w) (hn : D.label z y ≠ D.label z w) :
    D.rows x y ⊆ D.rows z y := by
  have hyw : D.rows y w ⊆ D.rows z y := by
    by_contra h'
    exact hn (g.label_eq_of_row s.yz.symm s.zw h')
  exact (g.rows_subset (Labels.rows_eq_of_label_eq h).subset).trans hyw

/-- Under the same assumptions the two sets of rows are equal, since otherwise `x` and `z` would be
adjacent by rule (B). -/
theorem rows_eq (s : FourCycle G x y z w) (g : AgreementFacts G D) (f : DirectionFacts G D)
    (h : D.label x y = D.label x w) (hn : D.label z y ≠ D.label z w) :
    D.rows x y = D.rows z y := by
  have hy := s.rows_subset g h hn
  have hw := s.reverse.rows_subset g h.symm hn.symm
  rw [← Labels.rows_eq_of_label_eq h] at hw
  have hs : D.set x y ⊆ D.set z y := by
    by_contra h'
    exact hn (g.label_eq_of_block s.yz.symm s.zw s.xy s.wx.symm h hy hw h')
  apply hy.antisymm
  by_contra h'
  apply s.not_xz
  apply f.nested s.xy.symm s.yz
  rw [g.symm y x, g.symm y z]
  exact ⟨⟨hy, h'⟩, hs⟩

/-- If the two edges at `x` have the same label, then so do the two edges at `z`. -/
theorem label_eq (s : FourCycle G x y z w) (g : AgreementFacts G D) (m : ColourFacts G D)
    (f : DirectionFacts G D) (h : D.label x y = D.label x w) : D.label z y = D.label z w := by
  by_contra hn
  -- all four edges have the same set of rows
  have hyz := s.rows_eq g f h hn
  have hzw := s.reverse.rows_eq g f h.symm (Ne.symm hn)
  rw [g.rows_symm z y] at hyz
  rw [← Labels.rows_eq_of_label_eq h] at hzw
  have hl : D.label x y = D.label w x := h.trans (g.symm x w)
  have hwx := Labels.rows_eq_of_label_eq hl
  have hne : D.label y z ≠ D.label z w := by rwa [g.symm y z]
  -- so the labels of `yz` and of `zw` are equal to the label of `xy`
  have h₁ : D.label y z = D.label x y := by
    rcases m.label_repeats s.rotate (hyz.symm.trans hzw).subset (hyz.symm.trans hwx).subset
      hyz.symm.subset with h' | h' | h'
    · exact (hne h').elim
    · exact h'.trans hl.symm
    · exact h'
  have h₂ : D.label z w = D.label x y := by
    rcases m.label_repeats s.rotate.rotate (hzw.symm.trans hwx).subset hzw.symm.subset
      (hzw.symm.trans hyz).subset with h' | h' | h'
    · exact h'.trans hl.symm
    · exact h'
    · exact (hne h'.symm).elim
  exact hne (h₁.trans h₂.symm)

end FourCycle

/-- An induced four-cycle for which rule (C) fails. We show that there is none. -/
structure Cornerless (G : SimpleGraph V) (D : Labels Ω V) (x y z w : V) : Prop where
  fourCycle : FourCycle G x y z w
  not_corners : ¬ D.Corners x y z w

namespace Cornerless

theorem rotate (c : Cornerless G D x y z w) : Cornerless G D y z w x :=
  ⟨c.fourCycle.rotate, fun h => c.not_corners h.of_rotate⟩

variable (c : Cornerless G D x y z w) (g : AgreementFacts G D) (m : ColourFacts G D)
  (f : DirectionFacts G D)
include c g m f

/-- Consecutive edges have different labels. -/
theorem label_ne : D.label x y ≠ D.label x w :=
  fun h => c.not_corners (.inl ⟨h, c.fourCycle.label_eq g m f h⟩)

/-- A row on which three consecutive words agree is a row on which all four words agree. -/
theorem mem_rows {i : Finset Ω} (hxy : i ∈ D.rows x y) (hyz : i ∈ D.rows y z) :
    i ∈ D.rows z w ∧ i ∈ D.rows w x := by
  have hxz : i ∈ D.rows x z := g.trans (by rwa [g.rows_symm y x]) hyz
  have hwx : i ∈ D.rows w x := by
    by_contra h
    have c' := c.rotate.rotate.rotate
    exact c'.label_ne g m f
      (g.label_eq_of_row c'.fourCycle.xy c'.fourCycle.wx.symm fun h' => h (h' hxz))
  exact ⟨g.trans hxz (by rwa [g.rows_symm x w]), hwx⟩

/-- If the set of rows of `xy` is contained in the other three, then the opposite edge `zw` has the
same label as `xy`. -/
theorem label_eq_opposite (h₁ : D.rows x y ⊆ D.rows y z) (h₂ : D.rows x y ⊆ D.rows z w)
    (h₃ : D.rows x y ⊆ D.rows w x) : D.label x y = D.label z w := by
  rcases m.label_repeats c.fourCycle h₁ h₂ h₃ with h | h | h
  · rw [g.symm x y] at h
    exact (c.rotate.label_ne g m f h.symm).elim
  · exact h
  · rw [g.symm w x] at h
    exact (c.label_ne g m f h).elim

/-- The set of rows of an edge is not contained in that of the next edge. -/
theorem not_rows_subset : ¬ D.rows x y ⊆ D.rows y z := by
  intro h₁
  have h₂ : D.rows x y ⊆ D.rows z w := fun _ hi => (c.mem_rows g m f hi (h₁ hi)).1
  have h₃ : D.rows x y ⊆ D.rows w x := fun _ hi => (c.mem_rows g m f hi (h₁ hi)).2
  have hl := c.label_eq_opposite g m f h₁ h₂ h₃
  have hyz : D.rows x y ≠ D.rows y z := by
    intro h
    have hl' := c.rotate.label_eq_opposite g m f (h ▸ h₂) (h ▸ h₃) h.symm.subset
    refine c.rotate.label_ne g m f ?_
    rw [g.symm y x]
    exact (m.label_eq c.fourCycle h hl hl').symm
  have hwx : D.rows x y ≠ D.rows w x := by
    intro h
    have hl' := c.rotate.rotate.rotate.label_eq_opposite g m f h.symm.subset (h ▸ h₁) (h ▸ h₂)
    exact hyz (h.trans (Labels.rows_eq_of_label_eq hl'))
  -- the label of `xy` is smaller than that of `yz`, so `xz` is an edge
  have hs := h₁.ssubset_of_ne hyz
  refine c.fourCycle.not_xz (f.nested c.fourCycle.xy.symm c.fourCycle.yz ?_)
  rw [g.symm y x]
  exact ⟨hs, f.set_subset c.fourCycle hl hs (h₃.ssubset_of_ne hwx)⟩

/-- There is a row on which `y` and `z` agree and which belongs neither to `xy` nor to `zw`. -/
theorem exists_row : ∃ i ∈ D.rows y z, i ∉ D.rows x y ∧ i ∉ D.rows z w := by
  obtain ⟨i, hi, hzw⟩ := not_subset.mp (c.rotate.not_rows_subset g m f)
  exact ⟨i, hi, fun hxy => hzw (c.mem_rows g m f hxy hi).1, hzw⟩

/-- Opposite edges have the same set of rows. -/
theorem rows_eq_opposite : D.rows x y = D.rows z w := by
  obtain ⟨i, hi, h₁, h₂⟩ := c.rotate.rotate.exists_row g m f
  exact g.rows_eq_of_opposite c.fourCycle (c.exists_row g m f) ⟨i, hi, h₂, h₁⟩

end Cornerless

/-- Rule (C). -/
theorem FourCycle.corners (s : FourCycle G x y z w) (g : AgreementFacts G D) (m : ColourFacts G D)
    (f : DirectionFacts G D) : D.Corners x y z w := by
  by_contra h
  have c : Cornerless G D x y z w := ⟨s, h⟩
  rcases f.rows_comparable s (c.rows_eq_opposite g m f) (c.rotate.rows_eq_opposite g m f)
    with h' | h'
  · exact c.not_rows_subset g m f h'
  · obtain ⟨_, hi, hn, _⟩ := c.exists_row g m f
    exact hn (h' hi)

/-- The three groups of facts imply the three rules. -/
theorem Rules.of_facts (g : AgreementFacts G D) (m : ColourFacts G D) (f : DirectionFacts G D) :
    Rules G D where
  symm := g.symm
  triangle := g.triangle m
  nested := f.nested
  square s := s.corners g m f

/-! ### The clique number -/

/-- In every clique with at least two vertices there is an edge whose set of rows is contained in
the sets of rows of all other edges. -/
theorem AgreementFacts.exists_rows_subset (g : AgreementFacts G D) {K : Finset V}
    (hK : G.IsClique K) (hcard : 1 < K.card) :
    ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ ∀ u ∈ K, ∀ v ∈ K, D.rows x y ⊆ D.rows u v := by
  classical
  obtain ⟨x, hx, z, hz, hxz⟩ := one_lt_card.mp hcard
  obtain ⟨y, hy, hmin⟩ := (K.erase x).exists_min_image (fun v => (D.rows x v).card)
    ⟨z, mem_erase.mpr ⟨hxz.symm, hz⟩⟩
  obtain ⟨hyx, hyK⟩ := mem_erase.mp hy
  have hr : ∀ u ∈ K, D.rows x y ⊆ D.rows x u := by
    intro u hu
    by_cases hux : u = x
    · subst u
      rw [g.rows_symm x y]
      exact g.rows_subset (Subset.refl _)
    by_cases hyu : y = u
    · subst u
      exact Subset.refl _
    rcases g.compare (x := x) (hK hyK hu hyu) with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmin u (mem_erase.mpr ⟨hux, hu⟩))).symm.subset
  exact ⟨x, hx, y, hyK, hyx.symm, fun u hu v hv i hi => g.trans (hr u hu hi) (hr v hv hi)⟩

namespace Rules

theorem rows_of_apex (r : Rules G D) (h : D.Apex x y z) :
    D.rows z x = D.rows x y ∧ D.rows z y ≠ D.rows x y := by
  refine ⟨Labels.rows_eq_of_label_eq ((r.symm z x).trans h.1.symm), fun h' => ?_⟩
  exact h.2.1.ne (h'.symm.trans (Labels.rows_eq_of_label_eq (r.symm z y)))

/-- Let `P` be the set of rows of `x` and `y`, where `x` belongs to the clique `K`, and suppose that
`P` is contained in the sets of rows of all edges of `K`. Then `K` can be divided into two parts
such that every edge with the set of rows `P` joins the two parts. -/
theorem exists_two_parts (r : Rules G D) (g : AgreementFacts G D) {K : Finset V}
    (hK : G.IsClique K) (hx : x ∈ K) (hmin : ∀ u ∈ K, ∀ v ∈ K, D.rows x y ⊆ D.rows u v) :
    ∃ c : V → Bool, ∀ u ∈ K, ∀ v ∈ K, u ≠ v → D.rows u v = D.rows x y → c u ≠ c v := by
  classical
  -- one part consists of the vertices joined to `x` by an edge with the set of rows `P`
  let c := fun u => decide (u ≠ x ∧ D.rows x u = D.rows x y)
  refine ⟨c, ?_⟩
  intro u hu v hv huv he
  by_cases hux : u = x
  · subst u
    simp [c, huv.symm, he]
  by_cases hvx : v = x
  · subst v
    rw [g.rows_symm u x] at he
    simp [c, hux, he]
  rcases r.triangle (hK hx hu (Ne.symm hux)) (hK hx hv (Ne.symm hvx)) (hK hu hv huv)
    with h | h | h
  · have hs : D.rows x u ⊂ D.rows u v := h.2.1
    rw [he] at hs
    exact (hs.2 (hmin x hx u hu)).elim
  · obtain ⟨h₁, h₂⟩ := r.rows_of_apex h
    rw [he] at h₁ h₂
    simp [c, hux, h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := r.rows_of_apex (r.apex_swap h)
    rw [g.rows_symm v u, he] at h₁ h₂
    simp [c, hvx, h₁, h₂]

variable {R : ℕ} (r : Rules G D) (g : AgreementFacts G D) (level : Finset (Finset Ω) → ℕ)
  (hlevel : ∀ {x y}, G.Adj x y → 1 ≤ level (D.rows x y) ∧ level (D.rows x y) ≤ R)
  (hlt : ∀ {x y u v}, G.Adj x y → G.Adj u v → D.rows x y ⊂ D.rows u v →
    level (D.rows x y) < level (D.rows u v))
include r g hlevel hlt

/-- A clique in which the levels of all edges are at least `R + 1 - n` has at most `2 ^ n`
vertices. -/
theorem card_le_two_pow (n : ℕ) {K : Finset V} (hK : G.IsClique K)
    (hn : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → R + 1 ≤ level (D.rows u v) + n) : K.card ≤ 2 ^ n := by
  induction n generalizing K with
  | zero =>
    by_contra! h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h
    have h₁ := (hlevel (hK hx hy hxy)).2
    have h₂ := hn x hx y hy hxy
    omega
  | succ n ih =>
    by_cases h : K.card ≤ 1
    · exact h.trans (Nat.one_le_pow _ _ (by decide))
    obtain ⟨x, hx, y, hy, hxy, hmin⟩ := g.exists_rows_subset hK (not_le.mp h)
    obtain ⟨c, hc⟩ := r.exists_two_parts g hK hx hmin
    -- in each of the two parts the levels are larger than the level of `xy`
    have hpart (a : Bool) : (K.filter fun u => c u = a).card ≤ 2 ^ n := by
      refine ih (hK.subset (coe_subset.mpr (filter_subset _ K))) ?_
      intro u hu v hv huv
      obtain ⟨huK, hua⟩ := mem_filter.mp hu
      obtain ⟨hvK, hva⟩ := mem_filter.mp hv
      have hne : D.rows x y ≠ D.rows u v :=
        fun he => hc u huK v hvK huv he.symm (hua.trans hva.symm)
      have h₁ := hlt (hK hx hy hxy) (hK huK hvK huv) ((hmin u huK v hvK).ssubset_of_ne hne)
      have h₂ := hn x hx y hy hxy
      omega
    by_contra! hcard
    obtain ⟨a, -, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := K) (t := univ)
      (f := c) (n := 2 ^ n) (fun _ _ => mem_univ _) (by simpa [pow_succ'] using hcard)
    exact ha.not_ge (hpart a)

/-- Let `level` assign to the set of rows of every edge a number between `1` and `R` such that
larger sets have larger levels. Then every clique has at most `2 ^ R` vertices. -/
theorem cliqueNum_le [Finite V] : G.cliqueNum ≤ 2 ^ R := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rw [← hK.card_eq]
  refine r.card_le_two_pow g level hlevel hlt R hK.isClique fun x hx y hy hxy => ?_
  have := (hlevel (hK.isClique hx hy hxy)).1
  omega

end Rules

end SixCycle
