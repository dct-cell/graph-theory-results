module

public import LPTLCT.Packing.Lower

@[expose] public section

namespace LargeTransversals
open SimpleGraph Finset Upper Upper.Packing

/-- The packing parameter p need not be fixed. The upper bound holds
for every family, and the lower bound already holds for the entire
family of longest cycles of a connected bipartite graph. -/
theorem packing_bounds (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n p : ℕ, 0 < p → N*p ≤ n →
      (∀ {V : Type} [DecidableEq V] [Fintype V], Fintype.card V = n →
        ∀ (G : SimpleGraph V) (F : Set (Finset V)), (∀ A ∈ F, Deficit G A 0) →
          number F = p → (τ F:ℝ) < p*((n:ℝ)/p)^(1/3+ε)) ∧
      (∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsBipartite ∧
        number (LongCycles G) = p ∧ number (LongPaths G ∪ LongCycles G) = p ∧
        c*p*Real.log ((n:ℝ)/p) ≤ lct G ∧ joint G = lct G ∧
        (1-ε)*Real.logb 2 ((n:ℝ)/p) ≤ G.girth ∧ (2 ≤ p → lpt G = 1)) := by
  obtain ⟨A,up⟩ := large_ratio ε he
  obtain ⟨c,pos,B,low⟩ := Packing.logarithmic ε he
  refine ⟨c,pos,max A B,?_⟩
  intro n p hp hn
  constructor
  · intro V _ _ size G F good packed
    have ne : F.Nonempty := by
      obtain ⟨P,q,t⟩ := attained F
      obtain ⟨X,hX⟩ := card_pos.mp (show 0 < P.card by omega)
      exact ⟨X,q.mem X hX⟩
    have enough : A * number F ≤ Fintype.card V := by
      rw [packed,size]
      exact (Nat.mul_le_mul_right p (le_max_left _ _)).trans hn
    simpa only [size,packed] using up G F ne good enough
  obtain ⟨G,j,h,⟨cG,bip,girth,cy,both,nu,nub,one⟩,m,gr⟩ :=
    low n p hp ((Nat.mul_le_mul_right p (le_max_right _ _)).trans hn)
  refine ⟨G,cG,bip,nu,nub,?_,both.trans cy.symm,gr.trans (by exact_mod_cast girth),one⟩
  rw [cy,Nat.cast_mul,mul_comm c,mul_assoc]
  exact mul_le_mul_of_nonneg_left m (by positivity)

/-- In a two-connected graph a single set works simultaneously for all
choices of distinct endpoints and all choices of a prescribed edge. -/
theorem every_pair_and_edge (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V], N ≤ Fintype.card V →
      ∀ G : SimpleGraph V, TwoConnected G → ∃ S : Finset V,
        (S.card:ℝ) < (Fintype.card V:ℝ)^(1/3+ε) ∧
        (∀ (x y : V) (p : G.Walk x y), x ≠ y → p.IsPath →
          (∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length) →
          ∃ u ∈ S, u ∈ p.support) ∧
        (∀ (x : V) (w : G.Walk x x) (e : Sym2 V), w.IsCycle → e ∈ w.edges →
          (∀ y (q : G.Walk y y), q.IsCycle → e ∈ q.edges → q.length ≤ w.length) →
          ∃ u ∈ S, u ∈ w.support) := by
  obtain ⟨N,small⟩ := hit_tracks ε he
  refine ⟨N,?_⟩
  intro V _ _ n G h
  obtain ⟨S,size,hit⟩ := small n G h
  refine ⟨S,size,?_,?_⟩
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

end LargeTransversals
