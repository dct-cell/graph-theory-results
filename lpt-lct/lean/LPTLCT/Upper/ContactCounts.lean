module

public import LPTLCT.Upper.Clipping

@[expose] public section

/-!
# Contacts with an arbitrary two-connected subgraph

For the construction of detours one normally chooses a maximal block
avoiding the second path. The counting estimates require no maximality.
Here c can be the circumference of a non-induced subgraph on J, since
it suffices that c is bounded by the circumference on that vertex set.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] [Fintype V] [Fintype I] {G : SimpleGraph V}
    {A H U J : Finset V} {σ c : ℕ}

/-- Different connected sets meeting both A and J require different,
well-separated positions along A. -/
theorem connected_count (h : Deficit G A σ) (two : TwoOn G J) (off : Disjoint A J)
    (hc : c ≤ circumference G J) (hd : 4 * σ ≤ c)
    (s : I → Finset V) (cs : ∀ i, ConnectedOn G (s i))
    (da : ∀ i, ¬ Disjoint (s i) A) (dj : ∀ i, ¬ Disjoint (s i) J)
    (ds : Pairwise fun i j => Disjoint (s i) (s j)) :
    c * Fintype.card I ≤ 4 * A.card + c := by
  obtain ⟨L⟩ := links_of_connected s cs da dj ds
  have join : Pollution.LongJoin G J J c := by
    intro x hx y hy ne
    obtain ⟨q,hq,sub,len⟩ := two.long_path hx hy ne
    exact ⟨q,hq,sub,hc.trans len⟩
  have gap := h.spacing L off (t := 0) (fun _ => Nat.zero_le _) join
  have cap := Nat.mul_le_mul_left (Fintype.card I - 1) hd
  have cnt := Nat.mul_le_mul_left c (show Fintype.card I ≤ Fintype.card I - 1 + 1 by omega)
  nlinarith only [cap,cnt,gap]

/-- The clipped estimate at the original value of c. In particular
we never need monotonicity of an expression involving a rounded log. -/
theorem clipping_count (h : Deficit G A σ) (two : TwoOn G J) (off : Disjoint A J)
    (hc : c ≤ circumference G J) (uh : U ⊆ H)
    (da : Disjoint A H) (hd : 100*(σ+1) ≤ c)
    (tail : ∀ y : ↥U, Link G {y.val} J) (tin : ∀ y, (tail y).verts ⊆ H)
    (td : Pairwise fun i j => Disjoint (tail i).verts (tail j).verts)
    (jobs : I → Pollution.Job G A H U)
    (dis : Pairwise fun i j => Disjoint ((jobs i).p.support.toFinset \ H)
      ((jobs j).p.support.toFinset \ H)) :
    c * Fintype.card I ≤ 10000*(A.card+c)*(Nat.log 2 c+1) := by
  choose trimmed sub using fun i => (jobs i).clip uh da off
  have inside : U ∪ (J \ H) ⊆ H ∪ J := union_subset_union uh sdiff_subset
  have join : Pollution.LongJoin G (H ∪ J) (U ∪ (J \ H)) c := by
    intro x hx y hy ne
    obtain ⟨q,hq,incl,len⟩ := Pollution.LongJoin.with_tails two tail tin td x hx y hy ne
    exact ⟨q,hq,incl,hc.trans len⟩
  exact pollution_bound h inside (disjoint_union_right.mpr ⟨da,off⟩) hd join trimmed
    (fun i j ne => Disjoint.mono (sub i) (sub j) (dis ne))

end LargeTransversals.Upper
