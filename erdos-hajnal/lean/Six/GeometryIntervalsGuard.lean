module

public import Six.GeometryIntervalsSplit

/-! The square rule forces all interval endpoints at one split to select the
same side. -/

@[expose] public section
namespace Six.Intervals

open Finset SimpleGraph

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
  {X Y : Finset V} {s : PrismTag Ω} {c : V → Bool}
  {u v p q y z : V}

/-- A condition inherited when the clique is restricted. In the constructed
order, all non-neighbours of a vertex satisfying this condition form a suffix. -/
def Guard (G : SimpleGraph V) (D : PrismLabels Ω V) (X : Finset V) (y : V) : Prop :=
  ∀ p ∈ X, G.Adj p y → ∀ q ∈ X, p ≠ q →
    D.tag p y ≠ D.tag p q ∧ ¬tagLT (D.tag p q) (D.tag p y)

theorem Guard.restrict (h : Guard G D X y) {A : Finset V} (ha : A ⊆ X) :
    Guard G D A y :=
  fun p hp hpy q hq hpq => h p (ha hp) hpy q (ha hq) hpq

private theorem bool_other {x a b : Bool} (ha : x ≠ a) (hb : a ≠ b) : x = b := by
  cases x <;> cases a <;> cases b <;> simp_all

theorem guard_of_cross (r : CornerRules G D) (hs : Split D X s c) (hX : G.IsClique X)
    (hu : u ∈ X) (hv : v ∈ X) (hc : c u ≠ c v)
    (huy : ¬ G.Adj u y) (hvy : ¬ G.Adj v y) : Guard G D X y := by
  intro p hp hpy q hq hpq
  have witness : ∃ a ∈ X, ∃ b ∈ X, c p = c a ∧ c p ≠ c b ∧ ¬G.Adj a y ∧ ¬G.Adj b y := by
    by_cases hc' : c p = c u
    · exact ⟨u,hu,v,hv,hc',fun h => hc (hc'.symm.trans h),huy,hvy⟩
    · exact ⟨v,hv,u,hu,bool_other hc' hc,hc',hvy,huy⟩
  obtain ⟨a,ha,b,hb,hpa,hpb,hay,hby⟩ := witness
  have hna : p ≠ a := fun h => hay (h ▸ hpy)
  have hnb : p ≠ b := fun h => hpb (congrArg c h)
  have h₁ : D.tag p y ≠ s := by
    intro h
    apply hay
    apply Adj.symm
    exact r.nested hpy (hX hp ha hna) (h.symm ▸ hs.same hp ha hna hpa)
  have h₂ : ¬tagLT s (D.tag p y) := by
    intro h
    apply hby
    exact r.nested (hX hp hb hnb) hpy ((hs.diff hp hb hpb).symm ▸ h)
  by_cases h : c p = c q
  · have hlt := hs.same hp hq hpq h
    exact ⟨fun heq => h₂ (heq.symm ▸ hlt),fun hlt' => h₂ (lt_trans hlt hlt')⟩
  · rw [hs.diff hp hq h]
    exact ⟨h₁,h₂⟩

private theorem guard_neighbors (r : CornerRules G D)
    (hs : Split D X s c) (hX : G.IsClique X)
    (hg : Guard G D X y) (hp : p ∈ X) (hpy : G.Adj p y)
    (hq : q ∈ X) (hqy : G.Adj q y)
    (hu : u ∈ X) (huy : ¬ G.Adj u y) : c p = c q := by
  by_contra hn
  have hpq : p ≠ q := fun h => hn (congrArg c h)
  have hl := hg p hp hpy q hq hpq
  have tri := trichotomy r (hX hp hq hpq) hpy hqy
  have ht : tagLT (D.tag p y) s := by
    rw [← hs.diff hp hq hn]
    rcases tri with a|a|a
    · exact (hl.1 a.1.symm).elim
    · exact (hl.2 a.2).elim
    · exact a.2
  have hpu : p ≠ u := fun he => huy (he ▸ hpy)
  have lt : tagLT (D.tag p y) (D.tag p u) := by
    by_cases h : c p = c u
    · exact lt_trans ht (hs.same hp hu hpu h)
    · rw [hs.diff hp hu h]
      exact ht
  exact huy (r.nested hpy (hX hp hu hpu) lt).symm

/-- At a fixed split, every proper neighbourhood subject to a suffix
requirement lies entirely in the same chosen half. -/
theorem preferred_side (r : CornerRules G D) (hs : Split D X s c)
    (hX : G.IsClique X) (hY : G.IsClique Y) (hd : Disjoint X Y) :
    ∃ b : Bool, ∀ y ∈ Y, Guard G D X y → ∀ u ∈ X, ¬ G.Adj u y →
      ∀ p ∈ X, G.Adj p y → c p = b := by
  by_cases hex : ∃ z ∈ Y, Guard G D X z ∧ (∃ v ∈ X, ¬ G.Adj v z) ∧ (∃ q ∈ X, G.Adj q z)
  · obtain ⟨z,hz,hgz,⟨v,hv,hvz⟩,q,hq,hqz⟩ := hex
    refine ⟨c q, ?_⟩
    intro y hy hgy u hu huy p hp hpy
    by_contra hn
    have hpz : ¬G.Adj p z := fun h => hn (guard_neighbors r hs hX hgz hp h hq hqz hv hvz)
    have hqy : ¬G.Adj q y := fun h => hn (guard_neighbors r hs hX hgy hp hpy hq h hu huy)
    have hpq : p ≠ q := fun h => hn (congrArg c h)
    have hyz : y ≠ z := fun h => hpz (h ▸ hpy)
    have sq : PrismSquare G p y z q :=
      ⟨hpy, hY hy hz hyz, hqz.symm, hX hq hp hpq.symm, hpz,
        fun h => hqy h.symm,
        fun h => disjoint_left.mp hd hp (h.symm ▸ hz),
        fun h => disjoint_left.mp hd hq (h ▸ hy)⟩
    rcases r.square sq with H|H
    · exact (hgy p hp hpy q hq hpq).1 H.1
    · exact (hgz q hq hqz p hp hpq.symm).1 H.2.symm
  · exact ⟨false,fun y hy hgy u hu huy p hp hpy =>
      (hex ⟨y,hy,hgy,⟨u,hu,huy⟩,p,hp,hpy⟩).elim⟩

end Six.Intervals
