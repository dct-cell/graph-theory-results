module

public import Six.GeometryIntervalsGuard

/-! Interval orders on both sides of the complement of two disjoint cliques. -/

@[expose] public section

namespace Six.Intervals
open Finset SimpleGraph
variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
  {X Y : Finset V} {s : PrismTag Ω} {c : V → Bool}

structure Listing (G : SimpleGraph V) (D : PrismLabels Ω V) (X Y : Finset V) where
  rank : V → ℕ
  bound : ∀ x ∈ X, rank x < X.card
  inj : Set.InjOn rank (↑X : Set V)
  between : ∀ y ∈ Y, ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X, rank u ≤ rank v →
    rank v ≤ rank w → ¬G.Adj u y → ¬G.Adj w y → ¬G.Adj v y
  suffix : ∀ y ∈ Y, Guard G D X y → ∀ u ∈ X, ∀ v ∈ X,
    rank u ≤ rank v → ¬G.Adj u y → ¬G.Adj v y

private theorem combine (r : CornerRules G D) (hs : Split D X s c) (hX : G.IsClique X)
    (b : Bool) (hpref : ∀ y ∈ Y, Guard G D X y → ∀ u ∈ X, ¬ G.Adj u y →
      ∀ p ∈ X, G.Adj p y → c p = b)
    (left : Listing G D (X.filter (fun x => c x = b)) Y)
    (right : Listing G D (X.filter (fun x => c x ≠ b)) Y) :
    Nonempty (Listing G D X Y) := by
  let A := X.filter (fun x => c x = b)
  let B := X.filter (fun x => c x ≠ b)
  have hsum : A.card + B.card = X.card := card_filter_add_card_filter_not (s := X) _
  have ha : A ⊆ X := filter_subset _ _
  let f (x : V) := if c x = b then left.rank x else A.card + right.rank x
  have prior {u v : V} (hv : v ∈ X) (hle : f u ≤ f v) (hc : c v = b) : c u = b := by
    by_contra hn
    have hlt : left.rank v < A.card := left.bound v (mem_filter.mpr ⟨hv, hc⟩)
    simp only [f, ite_eq_left hc, ite_eq_right hn] at hle
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hc : c x = b
    · have hlt : left.rank x < A.card := left.bound _ (mem_filter.mpr ⟨hx,hc⟩)
      simp only [f,ite_eq_left hc]
      omega
    · have hlt : right.rank x < B.card := right.bound _ (mem_filter.mpr ⟨hx,hc⟩)
      simp only [f,ite_eq_right hc]
      omega
  · intro u hu v hv he
    by_cases hc : c v = b
    · have hd := prior hv he.le hc
      simp only [f,ite_eq_left hc,ite_eq_left hd] at he
      exact left.inj (mem_filter.mpr ⟨hu, hd⟩) (mem_filter.mpr ⟨hv,hc⟩) he
    · have hd : c u ≠ b := fun h => hc (prior hu he.ge h)
      simp only [f,ite_eq_right hc,ite_eq_right hd] at he
      exact right.inj (mem_filter.mpr ⟨hu, hd⟩) (mem_filter.mpr ⟨hv,hc⟩)
        (Nat.add_left_cancel he)
  · intro y hy u hu v hv w hw huv hvw hnu hnw
    by_cases hc : c w = b
    · have hv' := prior hw hvw hc
      have hu' := prior hv huv hv'
      simp only [f,ite_eq_left hc,ite_eq_left hv',ite_eq_left hu'] at huv hvw
      exact left.between y hy u (mem_filter.mpr ⟨hu,hu'⟩) v (mem_filter.mpr ⟨hv,hv'⟩)
        w (mem_filter.mpr ⟨hw,hc⟩) huv hvw hnu hnw
    by_cases hd : c u = b
    · have hg := guard_of_cross r hs hX hu hw (fun h => hc (h.symm.trans hd)) hnu hnw
      intro hvy
      have hv' := hpref y hy hg u hu hnu v hv hvy
      simp only [f,ite_eq_left hd,ite_eq_left hv'] at huv
      exact left.suffix _ hy (hg.restrict ha) u (mem_filter.mpr ⟨hu,hd⟩)
        v (mem_filter.mpr ⟨hv,hv'⟩) huv hnu hvy
    · have hv' : c v ≠ b := fun h => hd (prior hv huv h)
      simp only [f,ite_eq_right hc,ite_eq_right hd,ite_eq_right hv',
        Nat.add_le_add_iff_left] at huv hvw
      exact right.between y hy u (mem_filter.mpr ⟨hu,hd⟩) v (mem_filter.mpr ⟨hv,hv'⟩)
        w (mem_filter.mpr ⟨hw,hc⟩) huv hvw hnu hnw
  · intro y hy hg u hu v hv huv hnu hvy
    have hv' := hpref y hy hg u hu hnu v hv hvy
    have hu' := prior hv huv hv'
    simp only [f,ite_eq_left hu',ite_eq_left hv'] at huv
    exact left.suffix y hy (hg.restrict ha) u (mem_filter.mpr ⟨hu,hu'⟩)
      v (mem_filter.mpr ⟨hv,hv'⟩) huv hnu hvy

theorem exists_listing (r : CornerRules G D) (hX : G.IsClique X)
    (hY : G.IsClique Y) (hd : Disjoint X Y) : Nonempty (Listing G D X Y) := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : 1 < X.card
    · obtain ⟨s,c,hs⟩ := split r hX h
      obtain ⟨b,hb⟩ := preferred_side r hs hX hY hd
      have hA : X.filter (fun x => c x = b) ⊂ X := by
        obtain ⟨x,hx,hne⟩ := hs.both (!b)
        refine ⟨filter_subset _ _, fun hsub => ?_⟩
        have hx' := (mem_filter.mp (hsub hx)).2
        cases b <;> simp_all
      have hB : X.filter (fun x => c x ≠ b) ⊂ X := by
        obtain ⟨x,hx,he⟩ := hs.both b
        exact ⟨filter_subset _ _, fun hsub => (mem_filter.mp (hsub hx)).2 he⟩
      obtain ⟨l⟩ := ih _ hA (hX.subset (coe_subset.mpr hA.1)) (hd.mono_left hA.1)
      obtain ⟨r'⟩ := ih _ hB (hX.subset (coe_subset.mpr hB.1)) (hd.mono_left hB.1)
      exact combine r hs hX b hb l r'
    · have h₀ := card_le_one.mp (le_of_not_gt h)
      exact ⟨fun _ => 0, fun x hx => card_pos.mpr ⟨x,hx⟩, fun _ hu _ hv _ => h₀ _ hu _ hv,
        fun _ _ _ hu _ hv _ _ _ _ hu' _ => (h₀ _ hu _ hv) ▸ hu',
        fun _ _ _ _ hu _ hv _ hu' => (h₀ _ hu _ hv) ▸ hu'⟩

/-- A numbering witnessing that the other side's neighbourhoods are intervals. -/
def Consecutive (H : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∃ f : V → ℕ, Set.InjOn f (↑X : Set V) ∧
    (∀ x ∈ X, f x < X.card) ∧ ∀ y ∈ Y, ∀ u ∈ X, ∀ v ∈ X, ∀ w ∈ X,
      f u ≤ f v → f v ≤ f w → H.Adj u y → H.Adj w y → H.Adj v y

theorem consecutive (r : CornerRules G D) (hX : G.IsClique X)
    (hY : G.IsClique Y) (hd : Disjoint X Y) : Consecutive Gᶜ X Y := by
  obtain ⟨l⟩ := exists_listing r hX hY hd
  refine ⟨l.rank,l.inj,l.bound,?_⟩
  intro y hy u hu v hv w hw huv hvw hnu hnw
  exact ⟨fun h => disjoint_left.mp hd hv (h.symm ▸ hy),
    l.between y hy u hu v hv w hw huv hvw hnu.2 hnw.2⟩

/-- Every induced bipartite subgraph of the complement is biconvex. -/
theorem biconvex (r : CornerRules G D) (hX : G.IsClique X)
    (hY : G.IsClique Y) (hd : Disjoint X Y) :
    Consecutive Gᶜ X Y ∧ Consecutive Gᶜ Y X :=
  ⟨consecutive r hX hY hd, consecutive r hY hX hd.symm⟩

end Six.Intervals
