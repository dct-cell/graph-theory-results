module

public import Six.NoHits

/-! Combining the low-degree extraction with the entropy contradiction. -/

@[expose] public section
namespace Six.GraphData
open Finset

/-- A uniform maximum-degree estimate, in the integer form needed by sampling. -/
theorem degree_from_hits {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
    [DecidableEq α] [Fintype α] {ε : ℝ} {E r k t e l : ℕ}
    (p : Outer ε) (G : GraphData Ω α p.d p.R p.D E r k (t^19)) [DecidableRel G.graph.Adj]
    (hh : G.h = p.h) (hN : Fintype.card α = p.N (r^E))
    (hbig : hitLoss p.D ≤ Fintype.card α)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000*p.D*e)
    (hu : (3*p.D)^(E*p.D) ≤ r) (ht : t^20 = r^E) (hk : k ≤ t)
    (hlists : UniformLists l p.M (r^E / r^e) p.s (G.tree.pos G.h) G.f)
    (hw : ∀ j < p.R, Control.Works (G.tree.layer j) (G.tree.layer (j+1))
      (G.tree.labels p.h) (2*p.c) (G.dec j))
    (hα : 1 < Fintype.card α) (hl : 0 < l)
    (hlog : Real.logb (Fintype.card α) l < 1 / (p.D:ℝ)^2)
    (W : Finset (Ω → α)) (hsize : (Fintype.card α ^ p.B) ^ (p.d - 2*p.a) ≤ W.card) :
    ∃ x ∈ W, W.card ≤ (Fintype.card α ^ p.B)^(3*p.h) * (W.filter (G.graph.Adj x)).card := by
  by_contra! hdeg
  obtain ⟨W₀, F, hclean⟩ := cleanWords G.tree W p.a_pos hα (by rwa [← p.B_eq])
  rw [← p.B_eq] at hclean
  obtain ⟨X, hsub, hX, hloss, u, htarget, bound⟩ :=
    G.cleanExtractAll p hh hN hbig hr he hE hu ht hk hlists hclean hdeg
  rw [hh] at htarget bound
  exact noHits p G.tree G.dec hw hα hl hlog hclean hsize hsub hX hloss htarget bound

end Six.GraphData

