module

public import LongHoles.Geometry
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Finite

/-!
# Four vertices at pairwise distance at least three

Let `H` be a graph with an asteroidal set of four vertices, pairwise at distance at least three:
after deleting the closed neighbourhood of any of them, the other three lie in one component.
Then the complement of `H` is not an induced subgraph of the graph of a word model.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

namespace WordData

variable {V ι α Q κ : Type*} [Fintype κ] {D : WordData V ι α Q κ}
variable {S R : Set ι} {x y z v : V}

/-- The words agree on `S`, have the same lower outputs, and differ along one vector,
which may be zero. -/
def Related (D : WordData V ι α Q κ) (S : Set ι) (x y : V) : Prop :=
  S ⊆ D.agree x y ∧ D.lower S x y ∧ ∃ w, D.along S x y w

theorem Related.symm (h : D.Related S x y) : D.Related S y x := by
  obtain ⟨hs, hl, w, hw⟩ := h
  refine ⟨D.agree_symm x y ▸ hs, fun T ht hT j hj => (hl T ht hT j hj).symm, -w, ?_⟩
  intro j hj i
  rw [Pi.neg_apply, mul_neg, ← hw j hj i, neg_sub]

theorem Related.trans (h : D.Related S x y) (h' : D.Related S y z) : D.Related S x z := by
  obtain ⟨hs, hl, w, hw⟩ := h
  obtain ⟨hs', hl', w', hw'⟩ := h'
  refine ⟨fun j hj => Eq.trans (hs hj) (hs' hj),
    fun T ht hT j hj => (hl T ht hT j hj).trans (hl' T ht hT j hj), w + w', ?_⟩
  intro j hj i
  rw [Pi.add_apply, mul_add, ← hw j hj i, ← hw' j hj i]
  ring

/-- Equality of all outputs of the set `S`. -/
def Same (D : WordData V ι α Q κ) (S : Set ι) (x y : V) : Prop :=
  ∀ j ∉ S, ∀ i, D.value S x j i = D.value S y j i

theorem Same.symm (h : D.Same S x y) : D.Same S y x := fun j hj i => (h j hj i).symm

theorem Same.trans (h : D.Same S x y) (h' : D.Same S y z) : D.Same S x z :=
  fun j hj i => (h j hj i).trans (h' j hj i)

theorem Related.same_or_edge (hv : D.valid S) (h : D.Related S x y) :
    D.Same S x y ∨ (D.graph.Adj x y ∧ D.agree x y = S) := by
  obtain ⟨hs, hl, w, hw⟩ := h
  by_cases h0 : w = 0
  · left
    intro j hj i
    have := hw j hj i
    rw [h0, Pi.zero_apply, mul_zero, sub_eq_zero] at this
    exact this.symm
  · exact Or.inr (D.edge_of_cert hv hs hl h0 hw)

theorem not_same_of_edge (h : D.graph.Adj x y) (e : D.agree x y = S) : ¬ D.Same S x y := by
  subst e
  intro hs
  obtain ⟨w, hw, he⟩ := h.2.2
  apply hw
  obtain ⟨j, hj⟩ := D.outside h.1
  funext i
  have := he j hj i
  rw [hs j hj i, sub_self] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (D.coeff_ne j)

theorem related_of_edge (hv : D.valid S) (h : D.graph.Adj x y) (hS : S ⊆ D.agree x y) :
    D.Related S x y := by
  rcases hS.eq_or_ssubset with e | hlt
  · subst e
    obtain ⟨w, _, he⟩ := h.2.2
    exact ⟨subset_rfl, h.2.1, w, he⟩
  · refine ⟨hS, fun T ht hT j hj => h.2.1 T ht (hT.trans hlt) j hj, 0, ?_⟩
    intro j hj i
    have : D.value S x j = D.value S y j := congrArg D.vec (h.2.1 S hv hlt j hj)
    rw [this, sub_self, Pi.zero_apply, mul_zero]

/-- An edge with a smaller label at one word is an edge at every related word. -/
theorem Related.edge (h : D.Related S x y) (hx : D.graph.Adj v x) (hR : D.agree v x ⊂ S) :
    D.graph.Adj v y ∧ D.agree v y = D.agree v x := by
  obtain ⟨hs, hl, _⟩ := h
  obtain ⟨w, hw, he⟩ := hx.2.2
  refine D.edge_of_cert hx.1 (fun j hj => Eq.trans hj (hs (hR.1 hj))) ?_ hw ?_
  · intro T ht hT j hj
    exact (hx.2.1 T ht hT j hj).trans (hl T ht (hT.trans hR) j hj)
  · intro j hj i
    have : D.value (D.agree v x) x j = D.value (D.agree v x) y j :=
      congrArg D.vec (hl _ hx.1 hR j hj)
    rw [← this]
    exact he j hj i

theorem Related.mono (hS : D.valid S) (h : D.Related R x y) (hSR : S ⊆ R) : D.Related S x y := by
  rcases hSR.eq_or_ssubset with e | hlt
  · exact e ▸ h
  refine ⟨hSR.trans h.1, fun T ht hT j hj => h.2.1 T ht (hT.trans hlt) j hj, 0, ?_⟩
  intro j hj i
  have : D.value S x j = D.value S y j := congrArg D.vec (h.2.1 S hS hlt j hj)
  rw [this, sub_self, Pi.zero_apply, mul_zero]

/-- Labels of two sides of a triangle are comparable. -/
theorem side_comparable (h : D.graph.Adj v y) :
    D.agree v x ⊆ D.agree x y ∨ D.agree x y ⊆ D.agree v x := by
  rw [D.agree_symm v x]
  exact comparable h

end WordData

/-- If `x` is joined to `y` in `H` and only `x` satisfies `P`, some edge leaves `P`. -/
theorem exists_crossing {V : Type*} {H : SimpleGraph V} {U : Set V} {x y : V} (hx : x ∈ U)
    (hy : y ∈ U) (h : (H.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩) (P : V → Prop) (hPx : P x)
    (hPy : ¬ P y) : ∃ u ∈ U, ∃ v ∈ U, H.Adj v u ∧ P u ∧ ¬ P v := by
  obtain ⟨p⟩ := h
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart {u | P u.1} hPx hPy
  exact ⟨d.fst.1, d.fst.2, d.snd.1, d.snd.2, d.adj.symm, h1, h2⟩

/-- The vertices outside the closed neighbourhood of `b`. -/
def Away {V : Type*} (H : SimpleGraph V) (b : V) : Set V := {v | v ≠ b ∧ ¬ H.Adj v b}

/-- `B` is an asteroidal set whose vertices are pairwise at distance at least three. -/
structure Asteroidal {V : Type*} (H : SimpleGraph V) (B : Finset V) : Prop where
  far : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ¬ H.Adj b c ∧ ∀ v, ¬ (H.Adj v b ∧ H.Adj v c)
  linked : ∀ b ∈ B, ∀ (c : V) (_ : c ∈ B) (hc : c ∈ Away H b) (c' : V) (_ : c' ∈ B)
    (hc' : c' ∈ Away H b), (H.induce (Away H b)).Reachable ⟨c, hc⟩ ⟨c', hc'⟩

theorem Asteroidal.away {V : Type*} {H : SimpleGraph V} {B : Finset V} (h : Asteroidal H B)
    {b c : V} (hb : b ∈ B) (hc : c ∈ B) (hne : c ≠ b) : c ∈ Away H b :=
  ⟨hne, (h.far c hc b hb hne).1⟩

variable {V ι α Q κ : Type*} [Fintype κ] {D : WordData V ι α Q κ} {H : SimpleGraph V}

/-- In a triangle two labels coincide and are contained in the third. -/
theorem triangle_apex {p q r : V} (hpq : D.graph.Adj p q) (hpr : D.graph.Adj p r)
    (hqr : D.graph.Adj q r) :
    D.agree p q = D.agree p r ∨ D.agree q p = D.agree q r ∨ D.agree r p = D.agree r q := by
  have i1 := D.agree_inter p q r
  have i2 := D.agree_inter r p q
  rw [D.agree_symm r p, D.agree_symm r q] at i2
  rcases WordData.comparable (x := p) hqr with h | h
  · rw [Set.inter_eq_left.mpr h] at i1
    have h' : D.agree p q ⊆ D.agree q r := Set.inter_eq_left.mp i1.symm
    rcases WordData.comparable (x := r) hpq with k | k
    · rw [D.agree_symm r p, D.agree_symm r q] at k
      rw [Set.inter_eq_left.mpr k] at i2
      exact Or.inl (h.antisymm (Set.inter_eq_left.mp i2.symm))
    · rw [D.agree_symm r p, D.agree_symm r q] at k
      rw [Set.inter_eq_right.mpr k] at i2
      refine Or.inr (Or.inl ?_)
      rw [D.agree_symm q p]
      exact h'.antisymm (i2 ▸ Set.inter_subset_right)
  · rw [Set.inter_eq_right.mpr h] at i1
    have h' : D.agree p r ⊆ D.agree q r := i1 ▸ Set.inter_subset_right
    rcases WordData.comparable (x := q) hpr with k | k
    · rw [D.agree_symm q p] at k
      have : D.agree p q ⊆ D.agree p r := fun j hj => Eq.trans hj (k hj)
      exact Or.inl (this.antisymm h)
    · rw [D.agree_symm q p] at k
      have : D.agree q r ⊆ D.agree p r := fun j hj => Eq.trans (k hj) hj
      exact Or.inr (Or.inr (by rw [D.agree_symm r p, D.agree_symm r q]; exact h'.antisymm this))

/-- The four vertex theorem, for a graph on the words themselves. -/
theorem no_four (hH : ∀ x y, D.graph.Adj x y ↔ x ≠ y ∧ ¬ H.Adj x y) {B : Finset V}
    (hB : 4 ≤ B.card) (hA : Asteroidal H B) : False := by
  classical
  have edge : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → D.graph.Adj b c := fun b hb c hc hbc =>
    (hH b c).2 ⟨hbc, (hA.far b hb c hc hbc).1⟩
  -- a minimal label `S`
  let P : Finset (V × V) := (B ×ˢ B).filter fun p => p.1 ≠ p.2
  have hP : P.Nonempty := by
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    exact ⟨(b, c), by simp [P, hb, hc, hbc]⟩
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := P.finite_toSet.exists_minimalFor
    (fun p => D.agree p.1 p.2) _ hP
  have hxy' : x ∈ B ∧ y ∈ B ∧ x ≠ y := by
    have := Finset.mem_coe.mp hxy
    simp only [P, Finset.mem_filter, Finset.mem_product] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  obtain ⟨hx, hy, hne⟩ := hxy'
  set S := D.agree x y with hS
  have hSv : D.valid S := (edge x hx y hy hne).1
  have small : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → D.agree b c ⊆ S → S ⊆ D.agree b c := by
    intro b hb c hc hbc hle
    exact hmin (j := (b, c)) (by simp [P, hb, hc, hbc]) hle
  -- all vertices of `B` are related at `S`
  have atx : ∀ c ∈ B, D.Related S x c := by
    intro c hc
    by_cases hcx : x = c
    · subst hcx
      exact (D.related_of_edge hSv (edge x hx y hy hne) subset_rfl).trans
        (D.related_of_edge hSv (edge x hx y hy hne) subset_rfl).symm
    refine D.related_of_edge hSv (edge x hx c hc hcx) ?_
    by_cases hcy : y = c
    · exact hcy ▸ subset_rfl
    rcases WordData.comparable (D := D) (x := x) (edge y hy c hc hcy) with h | h
    · exact h
    · exact small x hx c hc hcx h
  have rel : ∀ b ∈ B, ∀ c ∈ B, D.Related S b c := fun b hb c hc =>
    (atx b hb).symm.trans (atx c hc)
  have hnot : ¬ D.Same S x y := WordData.not_same_of_edge (edge x hx y hy hne) rfl
  -- some edge of `H` leaves the class of `x`
  obtain ⟨u, a, hau, hru, hra⟩ : ∃ u a, H.Adj a u ∧ D.Related S x u ∧ ¬ D.Related S x a := by
    by_contra! hall
    obtain ⟨b, hb, hbn⟩ : ∃ b ∈ B, b ∉ ({x, y} : Finset V) :=
      Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (Finset.card_le_two (a := x) (b := y)) (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbn
    have hxa := hA.away hb hx (Ne.symm hbn.1)
    have hya := hA.away hb hy (Ne.symm hbn.2)
    obtain ⟨u, _, v, _, hvu, ⟨hru, hsu⟩, hv⟩ := exists_crossing hxa hya
      (hA.linked b hb x hx hxa y hy hya) (fun u => D.Related S x u ∧ D.Same S x u)
      ⟨atx x hx, fun _ _ _ => rfl⟩ (fun h => hnot h.2)
    have hrv := hall u v hvu hru
    rcases (hru.symm.trans hrv).same_or_edge hSv with h | h
    · exact hv ⟨hrv, hsu.trans h⟩
    · exact ((hH u v).1 h.1).2 hvu.symm
  have haB : a ∉ B := fun h => hra (atx a h)
  have adja : ∀ c ∈ B, ¬ H.Adj a c → D.graph.Adj a c := fun c hc h =>
    (hH a c).2 ⟨fun e => haB (e ▸ hc), h⟩
  have notsup : ∀ c ∈ B, D.graph.Adj a c → ¬ S ⊆ D.agree a c := fun c hc h hs =>
    hra ((atx c hc).trans (D.related_of_edge hSv h hs).symm)
  have same : ∀ c ∈ B, ∀ c' ∈ B, ¬ H.Adj a c → ¬ H.Adj a c' → D.Same S c c' := by
    intro c hc c' hc' h h'
    rcases (rel c hc c' hc').same_or_edge hSv with hs | ⟨_, hs⟩
    · exact hs
    exfalso
    have ns := notsup c hc (adja c hc h)
    rcases WordData.side_comparable (D := D) (x := c) (adja c' hc' h') with hq | hq
    · rw [hs] at hq
      exact ((hH a u).1 (((atx c hc).symm.trans hru).edge (adja c hc h) ⟨hq, ns⟩).1).2 hau
    · rw [hs] at hq
      exact ns hq
  -- hence `a` has a neighbour `b₁` in `B`
  obtain ⟨b₁, hb₁, hab⟩ : ∃ b ∈ B, H.Adj a b := by
    by_contra! hn
    exact hnot (same x hx y hy (hn x hx) (hn y hy))
  -- for an apex `p` of three further vertices we get a contradiction
  have finish : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, p ≠ b₁ → q ≠ p → r ≠ p → q ≠ r →
      D.agree p q = D.agree p r → False := by
    intro p hp q hq r hr hpb hqp hrp hqr he
    set T := D.agree p q with hT
    have epq := edge p hp q hq hqp.symm
    have epr := edge p hp r hr hrp.symm
    have hTv : D.valid T := epq.1
    have hST : S ⊆ T := (rel p hp q hq).1
    have rq : D.Related T p q := D.related_of_edge hTv epq subset_rfl
    have rr : D.Related T p r := D.related_of_edge hTv epr he.le
    have out : ¬ D.Related T p a := fun h => hra ((atx p hp).trans (h.mono hSv hST))
    have hap : a ∈ Away H p := ⟨fun e => haB (e ▸ hp), fun h => (hA.far p hp b₁ hb₁ hpb).2 a ⟨h, hab⟩⟩
    have hqa := hA.away hp hq hqp
    have hba := hA.away hp hb₁ hpb.symm
    have reach : (H.induce (Away H p)).Reachable ⟨q, hqa⟩ ⟨a, hap⟩ :=
      (hA.linked p hp q hq hqa b₁ hb₁ hba).trans
        (Adj.reachable (G := H.induce (Away H p)) (u := ⟨b₁, hba⟩) (v := ⟨a, hap⟩) hab.symm)
    obtain ⟨z, _, v, hv, hvz, hrz, hrv⟩ :=
      exists_crossing hqa hap reach (fun u => D.Related T p u) rq out
    have adjp : D.graph.Adj v p := (hH _ _).2 hv
    have key : ∀ c, D.agree p c = T → D.Related T p c → ¬ H.Adj v c → False := by
      intro c hc hrc hvc
      have adjc : D.graph.Adj v c := (hH _ _).2 ⟨fun e => hrv (e ▸ hrc), hvc⟩
      have ns : ¬ T ⊆ D.agree v c := fun hs =>
        hrv (hrc.trans (D.related_of_edge hTv adjc hs).symm)
      have cmp := WordData.side_comparable (D := D) (x := c) adjp
      rw [D.agree_symm c p, hc] at cmp
      rcases cmp with hq' | hq'
      · exact ((hH _ _).1 ((hrc.symm.trans hrz).edge adjc ⟨hq', ns⟩).1).2 hvz
      · exact ns hq'
    by_cases h3 : H.Adj v q
    · exact key r he.symm rr fun h4 => (hA.far q hq r hr hqr).2 v ⟨h3, h4⟩
    · exact key q rfl rq h3
  -- three further vertices, one of which is an apex
  obtain ⟨p, q, r, hpB, hqB, hrB, hpq, hpr, hqr⟩ : ∃ p q r, p ∈ B.erase b₁ ∧ q ∈ B.erase b₁ ∧
      r ∈ B.erase b₁ ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    have : 2 < (B.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
    obtain ⟨p, q, r, h1, h2, h3, h4, h5, h6⟩ := Finset.two_lt_card_iff.mp this
    exact ⟨p, q, r, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨hp₁, hp⟩ := Finset.mem_erase.mp hpB
  obtain ⟨hq₁, hq⟩ := Finset.mem_erase.mp hqB
  obtain ⟨hr₁, hr⟩ := Finset.mem_erase.mp hrB
  rcases triangle_apex (edge p hp q hq hpq) (edge p hp r hr hpr) (edge q hq r hr hqr) with h | h | h
  · exact finish p hp q hq r hr hp₁ hpq.symm hpr.symm hqr h
  · exact finish q hq p hp r hr hq₁ hpq hqr.symm hpr h
  · exact finish r hr p hp q hq hr₁ hpr hqr hpq h

end LongHoles
