module

public import LPTLCT.Lower.Parameters
public import LPTLCT.Upper.Conclusion

@[expose] public section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
## The order functions in the transversal question

P is the maximum longest-path transversal number at order n over
connected graphs. C is the corresponding maximum for longest cycles
over two-connected graphs. The last two assertions in
order_spec recover the formulation with a set of exactly P n points.
-/
open Upper Pairs Real Filter
open scoped Classical
noncomputable section

namespace Extremal

def connected (n : ℕ) : Finset (SimpleGraph (Fin n)) := univ.filter (·.Connected)
def two (n : ℕ) : Finset (SimpleGraph (Fin n)) := univ.filter TwoConnected

def P (n : ℕ) := max 1 ((connected n).sup lpt)
def C (n : ℕ) := (two n).sup lct

variable {n t : ℕ} {G : SimpleGraph (Fin n)}

theorem paths_le (hg : G.Connected) : lpt G ≤ P n :=
  (le_sup (s:=connected n) (f:=lpt) (b:=G) (mem_filter.mpr ⟨mem_univ _,hg⟩)).trans
    (le_max_right _ _)

theorem cycles_le (hg : TwoConnected G) : lct G ≤ C n :=
  le_sup (s:=two n) (f:=lct) (b:=G) (mem_filter.mpr ⟨mem_univ _,hg⟩)

theorem p_le (pos : 1 ≤ t) (bound : ∀ G : SimpleGraph (Fin n), G.Connected → lpt G ≤ t) :
    P n ≤ t := max_le pos (Finset.sup_le (fun G h => bound G (mem_filter.mp h).2))

theorem c_le (bound : ∀ G : SimpleGraph (Fin n), TwoConnected G → lct G ≤ t) :
    C n ≤ t := Finset.sup_le (fun G h => bound G (mem_filter.mp h).2)

/-- The originally requested least positive integer, with a prescribed
number of distinct vertices. -/
def Uniform (n t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), G.Connected → ∃ S : Finset (Fin n),
    S.card = t ∧ ∀ p, Route.Best (Route.Path G) p → ∃ v ∈ S, v ∈ p.verts

lemma meet_paths_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Hits 1 (LongPaths G) S ↔
      ∀ p, Route.Best (Route.Path G) p → ∃ v ∈ S, v ∈ p.verts := by
  constructor
  · intro hit p hp
    obtain ⟨v,hv⟩ := card_pos.mp (hit _ ⟨p,hp,rfl⟩)
    exact ⟨v,mem_inter.mp hv⟩
  rintro f _ ⟨p,hp,rfl⟩
  obtain ⟨v,hs,hv⟩ := f p hp
  exact card_pos.mpr ⟨v,mem_inter.mpr ⟨hs,hv⟩⟩

theorem order_spec (hn : 1 ≤ n) :
    1 ≤ P n ∧ P n ≤ n ∧ Uniform n (P n) ∧ ∀ t, 1 ≤ t → Uniform n t → P n ≤ t := by
  have small : P n ≤ n := by
    apply p_le hn
    intro G conn
    exact (τ_le_univ (longestPaths_intersecting conn).empty_notMem).trans_eq
      (Fintype.card_fin n)
  refine ⟨le_max_left _ _,small,?_,?_⟩
  · intro G conn
    obtain ⟨X,hit,count,_⟩ := τ_minimum (longestPaths_intersecting conn).empty_notMem
    have sub : X.card ≤ P n := count.trans_le (paths_le conn)
    obtain ⟨S,xs,_,size⟩ := exists_subsuperset_card_eq (subset_univ X) sub
      (by simpa using small)
    refine ⟨S,size,?_⟩
    intro p hp
    obtain ⟨v,hx,hv⟩ := (meet_paths_iff G X).mp hit p hp
    exact ⟨v,xs hx,hv⟩
  intro t pos enough
  apply p_le pos
  intro G conn
  obtain ⟨S,size,hits⟩ := enough G conn
  exact (τ_le ((meet_paths_iff G S).mpr hits)).trans_eq size

/-- Both lower bounds already hold on the same bipartite graphs of
connectivity exactly four. -/
theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*Real.log n ≤ min (P n:ℝ) (C n:ℝ) := by
  obtain ⟨c,pos,small⟩ := Lower.fixed_r (C₀:=10^12) (r:=4) le_rfl (by decide)
    (1/2) (by norm_num)
  refine ⟨c,pos,?_⟩
  filter_upwards [small,eventually_ge_atTop 3] with n ok big
  obtain ⟨k,d,_,_,lo,_,_,ex,_⟩ := ok
  obtain ⟨G,_,conn,cut,_,_,paths,cycles,_⟩ := ex.achieves (by decide)
  have high : TwoConnected G := ⟨conn,by simpa using big,
    fun S hs => cut.1 S (by omega)⟩
  have a : k ≤ P n := le_trans (Nat.le_succ k) (paths.symm.trans_le (paths_le conn))
  have b : k ≤ C n := le_trans (Nat.le_succ k) (cycles.symm.trans_le (cycles_le high))
  exact le_min (lo.trans (Nat.cast_le.mpr a)) (lo.trans (Nat.cast_le.mpr b))

lemma of_exponent {α : ℝ} (h : Exponent α) (positive : 0 ≤ α) :
    ∀ᶠ n : ℕ in atTop, max (P n:ℝ) (C n:ℝ) ≤ (n:ℝ)^α := by
  obtain ⟨N,lim⟩ := h.eventually_bound
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n big hn
  have pos := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn) positive
  have bounds (G : SimpleGraph (Fin n)) (conn : G.Connected) :
      BoundAt G ((n:ℝ)^α) := by
    simpa using lim (by simpa using big : N ≤ Fintype.card (Fin n)) G conn
  refine max_le_iff.mpr ⟨?_,?_⟩
  · apply le_trans _ (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^α))
    apply Nat.cast_le.mpr
    apply p_le (Nat.le_floor (by simpa using pos))
    intro G conn
    obtain ⟨S,size,hp,_⟩ := bounds G conn
    exact (τ_le hp).trans (Nat.le_floor size)
  apply le_trans _ (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^α))
  apply Nat.cast_le.mpr
  apply c_le
  intro G twoG
  obtain ⟨S,size,_,hc⟩ := bounds G twoG.1
  exact (τ_le (hc twoG)).trans (Nat.le_floor size)

end Extremal

end
end LargeTransversals
