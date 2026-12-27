module

public import LongHoles.FourVertices

/-!
# Three vertices at pairwise distance at least six

Let `H` be a graph with an asteroidal set of three vertices, pairwise at distance at least six.
Then the complement of `H` is not an induced subgraph of the graph of a word model.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

variable {V ι α Q κ : Type*} [Fintype κ] {D : WordData V ι α Q κ} {H : SimpleGraph V}

/-- A vertex outside a class of the relation at `T` with a neighbour in this class is adjacent
to one of any two vertices of the class that are joined by an edge with label `T`. -/
theorem outer (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {T : Set ι} (hT : D.valid T)
    {v z c c' : V} (hvz : H.Adj v z) (hz : D.Related T c z) (hv : ¬ D.Related T c v)
    (hcc : D.graph.Adj c c') (hlab : D.agree c c' = T) (h1 : ¬ H.Adj v c) : H.Adj v c' := by
  by_contra h2
  have hc' : D.Related T c c' := D.related_of_edge hT hcc hlab.ge
  have hself : D.Related T c c := hc'.trans hc'.symm
  have e1 : D.graph.Adj v c := (hH _ _).2 ⟨fun e => hv (e ▸ hself), h1⟩
  have e2 : D.graph.Adj v c' := (hH _ _).2 ⟨fun e => hv (e ▸ hc'), h2⟩
  have ns : ¬ T ⊆ D.agree v c := fun hs => hv (D.related_of_edge hT e1 hs).symm
  have cmp := WordData.side_comparable (D := D) (x := c) e2
  rw [hlab] at cmp
  rcases cmp with hq | hq
  · exact ((hH _ _).1 (hz.edge e1 ⟨hq, ns⟩).1).2 hvz
  · exact ns hq

/-- A path from `b'` to a vertex outside the class of `b`, which avoids the closed neighbourhood
of `b`, leaves the class together with the neighbourhood of `b'` through an edge `vg`. -/
theorem exit (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {b b' a : V} {T : Set ι}
    (hT : D.valid T) (hbb : D.graph.Adj b b') (hlab : D.agree b b' = T)
    (hb' : b' ∈ Away H b) (ha : a ∈ Away H b) (ha' : a ∈ Away H b')
    (r : (H.induce (Away H b)).Reachable ⟨b', hb'⟩ ⟨a, ha⟩) (hna : ¬ D.Related T b a) :
    ∃ v g, H.Adj g v ∧ H.Adj v b' ∧ v ∈ Away H b ∧ ¬ D.Related T b v ∧
      g ∈ Away H b ∧ g ∈ Away H b' ∧ ¬ D.Related T b g := by
  obtain ⟨v, hv, g, hg, hgv, hPv, hPg⟩ := exists_crossing hb' ha r
    (fun u => D.Related T b u ∨ u = b' ∨ H.Adj u b') (Or.inr (Or.inl rfl))
    (by
      rintro (h | h | h)
      · exact hna h
      · exact ha'.1 h
      · exact ha'.2 h)
  simp only [not_or] at hPg
  have hrb' : D.Related T b b' := D.related_of_edge hT hbb hlab.ge
  have hvZ : ¬ D.Related T b v := fun hvZ =>
    hPg.2.2 (outer hH hT hgv hvZ hPg.1 hbb hlab hg.2)
  have hvb' : H.Adj v b' := by
    rcases hPv with h | h | h
    · exact absurd h hvZ
    · exact absurd (h ▸ hrb') hvZ
    · exact h
  exact ⟨v, g, hgv, hvb', hv, hvZ, hg, ⟨hPg.2.1, hPg.2.2⟩, hPg.1⟩

/-- For two vertices at distance at least six, every vertex that can be reached from each of them
without meeting the closed neighbourhood of the other lies in the class of their label. -/
theorem pair (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {b b' a : V}
    (hd : ∀ p : H.Walk b b', 6 ≤ p.length)
    (hb' : b' ∈ Away H b) (hb : b ∈ Away H b') (ha : a ∈ Away H b) (ha' : a ∈ Away H b')
    (r : (H.induce (Away H b)).Reachable ⟨b', hb'⟩ ⟨a, ha⟩)
    (r' : (H.induce (Away H b')).Reachable ⟨b, hb⟩ ⟨a, ha'⟩) :
    D.Related (D.agree b b') b a := by
  by_contra hna
  have hbb : D.graph.Adj b b' := (hH _ _).2 hb
  obtain ⟨T, hTdef⟩ : ∃ T, T = D.agree b b' := ⟨_, rfl⟩
  rw [← hTdef] at hna
  have hT : D.valid T := hTdef ▸ hbb.1
  have hlab' : D.agree b' b = T := (D.agree_symm b' b).trans hTdef.symm
  have hrb' : D.Related T b b' := D.related_of_edge hT hbb hTdef.le
  obtain ⟨v, g, hgv, hvb', hv, hvZ, hg, hg', hgZ⟩ :=
    exit hH hT hbb hTdef.symm hb' ha ha' r hna
  obtain ⟨v', g', hgv', hvb, hv', hvZ', hh', hh, hgZ'⟩ :=
    exit hH hT hbb.symm hlab' hb ha' ha r' (fun h => hna (hrb'.trans h))
  -- distances
  have e₁ : D.graph.Adj g g' := by
    refine (hH _ _).2 ⟨?_, fun h => ?_⟩
    · rintro rfl
      have := hd (.cons hvb.symm (.cons hgv'.symm (.cons hgv (.cons hvb' .nil))))
      simp at this
    · have := hd (.cons hvb.symm (.cons hgv'.symm (.cons h.symm (.cons hgv (.cons hvb' .nil)))))
      simp at this
  have e₂ : D.graph.Adj g v' := by
    refine (hH _ _).2 ⟨?_, fun h => ?_⟩
    · rintro rfl
      have := hd (.cons hvb.symm (.cons hgv (.cons hvb' .nil)))
      simp at this
    · have := hd (.cons hvb.symm (.cons h.symm (.cons hgv (.cons hvb' .nil))))
      simp at this
  have e₃ : D.graph.Adj g' v := by
    refine (hH _ _).2 ⟨?_, fun h => ?_⟩
    · rintro rfl
      have := hd (.cons hvb.symm (.cons hgv'.symm (.cons hvb' .nil)))
      simp at this
    · have := hd (.cons hvb.symm (.cons hgv'.symm (.cons h (.cons hvb' .nil))))
      simp at this
  -- edges to `b` and `b'`
  have gb := (hH g b).2 hg
  have gb' := (hH g b').2 hg'
  have hb₁ := (hH g' b).2 hh
  have hb₁' := (hH g' b').2 hh'
  have vb := (hH v b).2 hv
  have vb' := (hH v' b').2 hv'
  have nY : ¬ T ⊆ D.agree g b := fun h => hgZ (D.related_of_edge hT gb h).symm
  have nY' : ¬ T ⊆ D.agree g' b' := fun h => hgZ' (D.related_of_edge hT hb₁' h).symm
  have nQ : ¬ T ⊆ D.agree v b := fun h => hvZ (D.related_of_edge hT vb h).symm
  have nQ' : ¬ T ⊆ D.agree v' b' := fun h => hvZ' (D.related_of_edge hT vb' h).symm
  have hY : D.agree g b ⊂ T := by
    rcases WordData.side_comparable (D := D) (x := b) gb' with h | h
    · exact ⟨hTdef ▸ h, nY⟩
    · exact absurd (hTdef ▸ h) nY
  have hY' : D.agree g' b' ⊂ T := by
    rcases WordData.side_comparable (D := D) (x := b') hb₁ with h | h
    · exact ⟨hlab' ▸ h, nY'⟩
    · exact absurd (hlab' ▸ h) nY'
  have eY : D.agree g b' = D.agree g b := (hrb'.edge gb hY).2
  have eY' : D.agree g' b = D.agree g' b' := (hrb'.symm.edge hb₁' hY').2
  have mQ : ¬ D.agree v b ⊆ T := fun h => ((hH _ _).1 (hrb'.edge vb ⟨h, nQ⟩).1).2 hvb'
  have mQ' : ¬ D.agree v' b' ⊆ T := fun h =>
    ((hH _ _).1 (hrb'.symm.edge vb' ⟨h, nQ'⟩).1).2 hvb
  have kY : ¬ D.agree g b ⊆ D.agree v b := fun h => by
    have hr : D.Related (D.agree v b) b v :=
      (D.related_of_edge vb.1 vb subset_rfl).symm
    exact ((hH _ _).1 (hr.edge gb ⟨h, fun h' => mQ (h'.trans hY.1)⟩).1).2 hgv
  have kY' : ¬ D.agree g' b' ⊆ D.agree v' b' := fun h => by
    have hr : D.Related (D.agree v' b') b' v' :=
      (D.related_of_edge vb'.1 vb' subset_rfl).symm
    exact ((hH _ _).1 (hr.edge hb₁' ⟨h, fun h' => mQ' (h'.trans hY'.1)⟩).1).2 hgv'
  have l₁ : D.agree g' b' ⊆ D.agree v b := by
    rcases WordData.side_comparable (D := D) (x := b) e₃ with h | h
    · rwa [eY', D.agree_symm b v] at h
    · rw [eY', D.agree_symm b v] at h
      exact absurd (h.trans hY'.1) mQ
  have l₂ : D.agree g b ⊆ D.agree v' b' := by
    rcases WordData.side_comparable (D := D) (x := b') e₂ with h | h
    · rwa [eY, D.agree_symm b' v'] at h
    · rw [eY, D.agree_symm b' v'] at h
      exact absurd (h.trans hY.1) mQ'
  rcases WordData.side_comparable (D := D) (x := b) e₁ with h | h
  · rw [D.agree_symm b g', eY'] at h
    exact kY (h.trans l₁)
  · rw [D.agree_symm b g', eY'] at h
    exact kY' (h.trans l₂)

/-- The three vertex theorem, for a graph on the words themselves. -/
theorem no_three (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {B : Finset V}
    (hB : 3 ≤ B.card) (hA : Asteroidal H B)
    (hd : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ∀ p : H.Walk b c, 6 ≤ p.length) : False := by
  classical
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hB
  have sub : ∀ b ∈ B, ∀ c ∈ B, ∀ e ∈ B, b ≠ c → b ≠ e → c ≠ e →
      D.agree b c ⊆ D.agree b e := by
    intro b hb c hc e he hbc hbe hce
    exact (pair hH (hd b hb c hc hbc) (hA.away hb hc hbc.symm) (hA.away hc hb hbc)
      (hA.away hb he hbe.symm) (hA.away hc he hce.symm)
      (hA.linked b hb c hc _ e he _) (hA.linked c hc b hb _ e he _)).1
  obtain ⟨S, hS⟩ : ∃ S, S = D.agree x y := ⟨_, rfl⟩
  have sxz : D.agree x z = S := hS ▸
    (sub x hx z hz y hy hxz hxy hyz.symm).antisymm (sub x hx y hy z hz hxy hxz hyz)
  have syz : D.agree y z = S := by
    rw [hS, D.agree_symm x y]
    exact (sub y hy z hz x hx hyz hxy.symm hxz.symm).antisymm
      (sub y hy x hx z hz hxy.symm hyz hxz)
  have edge : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → D.graph.Adj b c := fun b hb c hc hbc =>
    (hH b c).2 ⟨hbc, (hA.far b hb c hc hbc).1⟩
  have axy := edge x hx y hy hxy
  have ayz := edge y hy z hz hyz
  have axz := edge x hx z hz hxz
  have hSv : D.valid S := hS ▸ axy.1
  have rxy : D.Related S x y := D.related_of_edge hSv axy hS.le
  have rxx : D.Related S x x := rxy.trans rxy.symm
  have hnot : ¬ D.Same S x y := WordData.not_same_of_edge axy hS.symm
  obtain ⟨u, a, hau, hru, hra⟩ : ∃ u a, H.Adj a u ∧ D.Related S x u ∧ ¬ D.Related S x a := by
    by_contra! hall
    have hxa := hA.away hz hx hxz
    have hya := hA.away hz hy hyz
    obtain ⟨u, _, v, _, hvu, ⟨hru, hsu⟩, hv⟩ := exists_crossing hxa hya
      (hA.linked z hz x hx hxa y hy hya) (fun u => D.Related S x u ∧ D.Same S x u)
      ⟨rxx, fun _ _ _ => rfl⟩ (fun h => hnot h.2)
    have hrv := hall u v hvu hru
    rcases (hru.symm.trans hrv).same_or_edge hSv with h | h
    · exact hv ⟨hrv, hsu.trans h⟩
    · exact ((hH u v).1 h.1).2 hvu.symm
  by_cases h1 : H.Adj a x
  · have h2 : ¬ H.Adj a y := fun h => (hA.far x hx y hy hxy).2 a ⟨h1, h⟩
    have h3 : H.Adj a z := outer hH hSv hau (rxy.symm.trans hru)
      (fun h => hra (rxy.trans h)) ayz syz h2
    exact (hA.far x hx z hz hxz).2 a ⟨h1, h3⟩
  · have h2 : H.Adj a y := outer hH hSv hau hru hra axy hS.symm h1
    have h3 : H.Adj a z := outer hH hSv hau hru hra axz sxz h1
    exact (hA.far y hy z hz hyz).2 a ⟨h2, h3⟩

end LongHoles
