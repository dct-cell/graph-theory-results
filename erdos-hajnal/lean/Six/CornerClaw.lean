module

public import Six.CornerMoves
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

/-! The seven-vertex tree with three arms of length two. -/

@[expose] public section
namespace Six
open SimpleGraph

def parent222 (i : Fin 7) : Fin 7 := if i.val ≤ 3 then 0 else i - 3

/-- The edges are 0–1–4, 0–2–5 and 0–3–6. -/
def S222 : SimpleGraph (Fin 7) := fromRel (fun x y => parent222 x = y)

instance : DecidableRel S222.Adj := by
  unfold S222
  infer_instance

theorem S222_isTree : S222.IsTree := by
  have hc : S222.Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨0, fun x => ?_⟩
    have h : ∀ i : Fin 7, i = 0 ∨ S222.Adj 0 i ∨
        ∃ j : Fin 7, S222.Adj 0 j ∧ S222.Adj j i := by decide
    rcases h x with h | h | ⟨_,ha,hb⟩
    · subst x
      exact Reachable.refl _
    · exact h.reachable
    · exact ha.reachable.trans hb.reachable
  let f : Fin 6 → Sym2 (Fin 7) := fun i => s(i.succ,parent222 i.succ)
  have hm (x y : Fin 7) (hne : x ≠ y) (hp : parent222 x = y) : s(x,y) ∈ Set.range f := by
    subst y
    induction x using Fin.cases with
    | zero => exact (hne rfl).elim
    | succ j => exact ⟨j,rfl⟩
  have hs : S222.edgeSet ⊆ Set.range f := by
    intro a
    induction a using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeSet]
      rintro ⟨hne,h | h⟩
      · exact hm _ _ hne h
      · rw [Sym2.eq_swap]
        exact hm _ _ hne.symm h
  have he : Nat.card S222.edgeSet ≤ 6 := by
    rw [← Set.image_univ] at hs
    have h := (Set.ncard_le_ncard hs).trans Set.ncard_image_le
    rw [Set.ncard_univ, Nat.card_fin] at h
    exact h
  refine isTree_iff_connected_and_card.mpr
    ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_fin]
  exact Nat.succ_le_succ he

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}

/-- Move the apex from a leaf to its middle vertex and on to the centre.
The remaining two arms now give a five-vertex path with central apex. -/
theorem noClawSubdivision (hr : CornerRules G D) : IsEmpty (S222 ↪g Gᶜ) := by
  refine ⟨fun emb => ?_⟩
  have e : S222ᶜ ↪g G := by
    simpa only [compl_compl] using SimpleGraph.Embedding.complEquiv emb
  have adj {i j : Fin 7} (h : S222ᶜ.Adj i j) : G.Adj (e i) (e j) := e.map_rel_iff.mpr h
  have non {i j : Fin 7} (h : S222.Adj i j) : ¬G.Adj (e i) (e j) :=
    fun h' => (e.map_rel_iff.mp h').2 h
  have branch {x y z : Fin 7} (a b c : Fin 7) (h : D.apex (e x) (e y) (e z))
      (hxy : S222ᶜ.Adj x y) (hxz : S222ᶜ.Adj x z) (hyz : S222ᶜ.Adj y z)
      (hay : S222ᶜ.Adj a y) (haz : S222ᶜ.Adj a z) (hxa : S222.Adj x a)
      (hoy : S222ᶜ.Adj 0 y) (hoz : S222ᶜ.Adj 0 z) (hao : S222.Adj a 0)
      (hzb : S222ᶜ.Adj z b) (hbc : S222ᶜ.Adj b c) (hcy : S222ᶜ.Adj c y)
      (hyb : S222.Adj y b) (hzc : S222.Adj z c)
      (hoc : S222.Adj 0 c) (hob : S222.Adj 0 b) : False := by
    have ha := hr.moveApex h (adj hxy) (adj hxz) (adj hyz) (adj hay) (adj haz) (non hxa)
    have ho := hr.moveApex ha (adj hay) (adj haz) (adj hyz) (adj hoy) (adj hoz) (non hao)
    apply hr.noBaseSquare ho (adj hoy) (adj hoz) _ (non hoc) (non hob)
    exact ⟨adj hyz, adj hzb, adj hbc, adj hcy, non hyb, non hzc,
      e.injective.ne hyb.ne, e.injective.ne hzc.ne⟩
  have a := adj (i := 4) (j := 5) (by decide)
  have b := adj (i := 4) (j := 6) (by decide)
  have c := adj (i := 5) (j := 6) (by decide)
  rcases hr.triangle a b c with h|h|h
  · apply branch 1 2 3 h <;> decide
  · apply branch 2 3 1 h <;> decide
  · apply branch 3 1 2 h <;> decide

end Six
