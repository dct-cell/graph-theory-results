module

public import Six.GraphReplace

/-! A proposed labelled edge has exactly its specified agreements. -/

@[expose] public section

namespace Six.GraphData

open Finset Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {d R D E r k kM : ℕ}
variable {G : GraphData Ω α d R D E r k kM} {P L : Pattern Ω}
  {x y : Ω → α}

theorem Edge.active_iff (e : G.Edge P L x y) {i : Node Ω}
    (hi : i ∈ G.tree.layer (heightOf G.h P)) :
    i ∈ G.active P L ↔ ¬ ∀ a ∈ i, x a = y a := by
  refine ⟨fun h => e.no_copy h, fun h => mem_sdiff.mpr ⟨hi, ?_⟩⟩
  intro he
  exact h (fun a ha => e.agrees a (subset_cover_of_mem he ha))

variable [DecidableEq α]

theorem Edge.agreeAt (e : G.Edge P L x y) :
    G.tree.agreeAt (heightOf G.h P) x y = L := by
  ext i
  rw [Tree.mem_agreeAt]
  constructor
  · rintro ⟨hi, he⟩
    by_contra hn
    exact e.no_copy (mem_sdiff.mpr ⟨hi, hn⟩) he
  · intro hi
    exact ⟨e.valid.nodes hi, fun a ha => e.agrees a (subset_cover_of_mem hi ha)⟩

theorem Edge.rows (e : G.Edge P L x y) : G.tree.rows x y = P := by
  apply Eq.trans _ e.valid.rows
  rw [← e.agreeAt]
  ext i
  rw [Tree.rows, Tree.mem_agreeAt, kids, mem_filter]
  exact and_congr_right fun h =>
    (G.tree.subset_cover_agree_iff (Nat.zero_le _) e.valid.legal.2.2.1 h x y).symm

theorem Edge.micro (e : G.Edge P L x y) : G.tree.micro G.h x y = L := by
  rw [Tree.micro, e.rows]
  exact e.agreeAt

theorem adj_edge (G : GraphData Ω α d R D E r k kM)
    (e : G.graph.Adj x y) :
    G.Edge (G.tree.rows x y) (G.tree.micro G.h x y) x y := by
  obtain ⟨P, L, h⟩ := e
  rw [h.rows, h.micro]
  exact h

theorem adj_iff (G : GraphData Ω α d R D E r k kM) :
    G.graph.Adj x y ↔ G.Edge (G.tree.rows x y) (G.tree.micro G.h x y) x y :=
  ⟨G.adj_edge, fun e => e.adj⟩

def tags (G : GraphData Ω α d R D E r k kM) (V : Finset (Ω → α)) :
    PrismLabels Ω ↥V := G.tree.tags G.h (fun x => x.val)

theorem induced_edge (G : GraphData Ω α d R D E r k kM)
    {V : Finset (Ω → α)} {a b : ↥V} (e : (G.induced V).Adj a b) :
    G.Edge ((G.tags V).P a b) ((G.tags V).T a b) a.val b.val :=
  G.adj_edge e

end Six.GraphData
