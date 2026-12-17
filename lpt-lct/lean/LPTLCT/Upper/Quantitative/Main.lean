module

public import LPTLCT.Upper.Quantitative.Bound
public import LPTLCT.Packing.Main
public import LPTLCT.Extremal

@[expose] public section

section

noncomputable section

namespace LargeTransversals
open Finset SimpleGraph Filter Real Upper Upper.Packing

namespace Upper.Poly

/-- A member can be given by an optimal path, a globally longest cycle,
or a cycle which is longest among cycles through one of its edges. -/
def Eligible {V : Type} [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  Deficit G A 0 ∨ ∃ (x : V) (w : G.Walk x x) (e : Sym2 V),
    w.IsCycle ∧ w.support.toFinset = A ∧ e ∈ w.edges ∧
      ∀ y (q : G.Walk y y), q.IsCycle → e ∈ q.edges → q.length ≤ w.length

theorem Eligible.optimal {V : Type} [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (e : Eligible G A) : Deficit G A 0 := by
  rcases e with ok | ⟨x,w,f,cy,rfl,edge,best⟩
  · exact ok
  exact through_edge cy edge best

theorem Estimate.orders {b : ℕ} (main : Estimate b) :
    ∀ᶠ n : ℕ in atTop, max (Extremal.P n:ℝ) (Extremal.C n:ℝ) ≤ curve b n := by
  obtain ⟨N,bound⟩ := main
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (curve_bound b 0)] with n size base
  have pos : 1 ≤ curve b n := base.1
  have good (G : SimpleGraph (Fin n)) (F) (h : Intersecting F)
      (best : ∀ A ∈ F, Deficit G A 0) : τ F ≤ ⌊curve b n⌋₊ := by
    have sz := bound (show N ≤ Fintype.card (Fin n) by simpa) G F h best
    rw [Fintype.card_fin] at sz
    exact Nat.le_floor sz.le
  have floor := Nat.floor_le (zero_le_one.trans pos)
  refine max_le_iff.mpr ⟨le_trans (Nat.cast_le.mpr (Extremal.p_le ?_ ?_)) floor,
    le_trans (Nat.cast_le.mpr (Extremal.c_le ?_)) floor⟩
  · exact Nat.le_floor (by simpa using pos)
  · intro G conn
    refine good G _ (longestPaths_intersecting conn) ?_
    rintro _ ⟨q,hq,rfl⟩
    exact path_deficit hq
  · intro G two
    exact le_trans (τ_mono (show LongCycles G ⊆ LongPaths G ∪ LongCycles G
      from fun _ ha => Or.inr ha)) (good G _ (longestBoth_intersecting two)
        (fun _ => longestBoth_deficit))

end Upper.Poly

/-- An absolute logarithmic exponent, independent of the order. -/
theorem polylog_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℕ, 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      c*Real.log n ≤ min (Extremal.P n : ℝ) (Extremal.C n : ℝ) ∧
      max (Extremal.P n : ℝ) (Extremal.C n : ℝ) ≤
        (n : ℝ)^(1/3:ℝ) * (Real.log n)^b := by
  obtain ⟨c,pos,small⟩ := Extremal.lower
  obtain ⟨b,positive,high,_⟩ := Poly.upper
  exact ⟨c,pos,b,positive,small.and high.orders⟩

/-- A single constant and threshold work for all packing numbers. -/
theorem polylog_packing :
    ∃ b : ℕ, 0 < b ∧ ∃ N : ℕ,
      ∀ {V : Type} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
        (F : Set (Finset V)) (p : ℕ), 0 < p → N*p ≤ Fintype.card V →
        (∀ A ∈ F, Poly.Eligible G A) → number F ≤ p →
        (τ F:ℝ) < p * (((Fintype.card V:ℝ)/p)^(1/3:ℝ) *
          (Real.log ((Fintype.card V:ℝ)/p))^b) := by
  obtain ⟨b,hb,_,N,h⟩ := Poly.upper
  refine ⟨b,hb,N,?_⟩
  intro V _ _ G F p pos large eligible bound
  exact h G F p pos large (fun A hA => (eligible A hA).optimal) bound

/-- Pairwise intersection eliminates the packing factor. -/
theorem polylog_intersecting :
    ∃ b : ℕ, 0 < b ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ (G : SimpleGraph V) (F : Set (Finset V)),
        Intersecting F → (∀ A ∈ F, Poly.Eligible G A) →
        ∃ T : Finset V, (T.card:ℝ) < (Fintype.card V:ℝ)^(1/3:ℝ) *
          (Real.log (Fintype.card V))^b ∧ ∀ A ∈ F, ∃ v ∈ T, v ∈ A := by
  obtain ⟨b,hb,⟨N,h⟩,_⟩ := Poly.upper
  refine ⟨b,hb,N,?_⟩
  intro V _ _ size G F inter eligible
  obtain ⟨T,hit,eq,_⟩ := τ_minimum inter.empty_notMem
  refine ⟨T,?_,?_⟩
  · rw [eq]
    exact h size G F inter fun A hA => (eligible A hA).optimal
  intro A hA
  obtain ⟨v,mem⟩ := card_pos.mp (hit A hA)
  exact ⟨v,mem_inter.mp mem⟩

end LargeTransversals

end

end

section

namespace LargeTransversals
open SimpleGraph Finset Upper Upper.Packing

/-- In a two-connected graph a single set works simultaneously for all
choices of distinct endpoints and all choices of a prescribed edge. -/
theorem polylog_every_pair_and_edge :
    ∃ b : ℕ, 0 < b ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V], N ≤ Fintype.card V →
      ∀ G : SimpleGraph V, TwoConnected G → ∃ S : Finset V,
        (S.card:ℝ) < (Fintype.card V:ℝ)^(1/3:ℝ)*(Real.log (Fintype.card V))^b ∧
        (∀ (x y : V) (p : G.Walk x y), x ≠ y → p.IsPath →
          (∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length) →
          ∃ u ∈ S, u ∈ p.support) ∧
        (∀ (x : V) (w : G.Walk x x) (e : Sym2 V), w.IsCycle → e ∈ w.edges →
          (∀ y (q : G.Walk y y), q.IsCycle → e ∈ q.edges → q.length ≤ w.length) →
          ∃ u ∈ S, u ∈ w.support) := by
  obtain ⟨b,hb,⟨N,high⟩,_⟩ := Poly.upper
  refine ⟨b,hb,N,?_⟩
  intro V _ _ n G h
  have inter := tracks_intersecting h
  obtain ⟨S,meet,eq,_⟩ := τ_minimum inter.empty_notMem
  have hit : Covers (tracks G) S := hits_iff.mp meet
  have size := high n G _ inter (fun _ hA => hA.1)
  refine ⟨S,?_,?_,?_⟩
  · rw [eq]
    exact size
  · intro x y p xy hp best
    have full : Deficit G p.support.toFinset 0 := Or.inl ⟨x,y,p,hp,rfl,by simpa using best⟩
    have len : 0 < p.length := path_length_pos xy
    obtain ⟨u,v,t⟩ := not_disjoint_iff.mp
      (hit _ ⟨full,by rw [path_card hp]; omega⟩)
    exact ⟨u,t,List.mem_toFinset.mp v⟩
  intro x w e hw ha best
  obtain ⟨u,v,t⟩ := not_disjoint_iff.mp
    (hit _ ⟨through_edge hw ha best,by rw [cycle_card hw]; exact le_trans (by decide) hw.three_le_length⟩)
  exact ⟨u,t,List.mem_toFinset.mp v⟩

/-- One transversal for longest paths, also for cycles if the graph is
two-connected. -/
theorem polylog_common :
    ∃ b : ℕ, 0 < b ∧ ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V],
      N ≤ Fintype.card V → ∀ G : SimpleGraph V, G.Connected →
        ∃ S : Finset V, (S.card:ℝ) < (Fintype.card V:ℝ)^(1/3:ℝ) *
          (Real.log (Fintype.card V))^b ∧
          (∀ p, Route.Best (Route.Path G) p → ∃ v ∈ S, v ∈ p.verts) ∧
          (TwoConnected G → ∀ q, Route.Best (Route.Cycle G) q → ∃ v ∈ S, v ∈ q.verts) := by
  obtain ⟨b,hb,N,small⟩ := polylog_intersecting
  refine ⟨b,hb,N,?_⟩
  intro V _ _ size G conn
  by_cases two : TwoConnected G
  · have opt : ∀ A ∈ LongPaths G ∪ LongCycles G, Poly.Eligible G A :=
      fun _ ha => Or.inl (longestBoth_deficit ha)
    obtain ⟨S,sz,hit⟩ := small size G _ (longestBoth_intersecting two) opt
    exact ⟨S,sz,fun _ hp => hit _ (Or.inl ⟨_,hp,rfl⟩),fun _ _ hq => hit _ (Or.inr ⟨_,hq,rfl⟩)⟩
  have opt : ∀ A ∈ LongPaths G, Poly.Eligible G A := by
    rintro _ ⟨_,h,rfl⟩
    exact Or.inl (path_deficit h)
  obtain ⟨S,sz,hit⟩ := small size G _ (longestPaths_intersecting conn) opt
  exact ⟨S,sz,fun _ hp => hit _ ⟨_,hp,rfl⟩,fun h => False.elim (two h)⟩

end LargeTransversals

end
