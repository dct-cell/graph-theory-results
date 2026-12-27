module
public import Six.NoHitsDegree
public import Six.Alphabet
public import Six.Marker
public import Six.MarkerBridge
public import Six.TreeBuild
public import Six.Direction
public import Six.CornerGraph
public import Six.CornerPullback
public import Six.SamplingInterpolation
public import Six.ParamsDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assembling the counterexamples

The entropy estimate, the choice of the tables and the graph-theoretic
conditions are discharged separately. No choice depends on the subset
in the maximum-degree statement.
-/

@[expose] public section
namespace Six
open Finset Filter SimpleGraph
variable {ε : ℝ} (p : Outer ε)

inductive Forbidden : {V : Type} → SimpleGraph V → Prop
  | hole (ℓ : ℕ) (h : 6 ≤ ℓ) : Forbidden (cycleGraph ℓ)
  | subdiv : Forbidden S222
  | unlabelled {U : Type} (F : SimpleGraph U) (bad : ¬ HasCornerLabels Fᶜ) : Forbidden F

def Avoids {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ {U : Type} (F : SimpleGraph U), Forbidden F → IsEmpty (F ↪g G)

namespace Outer

abbrev Points := Fin p.D
abbrev Letters (E r : ℕ) := Fin (p.N (r^E))
abbrev AlphabetTree := Tree p.Points p.d p.R
abbrev Policy (E e r : ℕ) := DirectionPolicy (Pattern p.Points) (Pattern p.Points)
  (Pattern p.Points × Node p.Points) (Node p.Points)
  (Geo.Dir E) (Geo.Grid E r) (Geo.pivots p.D E r) (p.markerSize e r)

def decoderWorks (T : p.AlphabetTree) (dec : Decoder p.Points) :=
  ∀ j < p.R, Control.Works (T.layer j) (T.layer (j+1)) (T.labels p.h)
    (2*p.c) (dec j)

theorem treeChoice : ∃ T : p.AlphabetTree, (∀ P, (T.pos p.h P).card ≤ p.D + 1) ∧
    ∃ dec, p.decoderWorks T dec := by
  classical
  have hh := p.h_pos
  have hD : Fintype.card p.Points ≤ p.D := (Fintype.card_fin p.D).le
  have hex : Nonempty p.AlphabetTree := by
    unfold AlphabetTree Points
    rw [p.D_eq]
    exact exists_tree p.d p.R p.d_pos
  obtain ⟨T⟩ := hex
  have hl : (T.capped.labels p.h).Nonempty := by
    have hc : p.h ≤ (T.capped.layer 0).card := by
      rw [(T.capped.layers 0 (by omega)).count]
      simpa [num] using p.h_le_s.trans p.s_small.le
    obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq hc
    have ht : heightOf p.h J = 1 := by rw [heightOf,hj,Nat.div_self hh]
    refine ⟨J,mem_filter.mpr ⟨mem_powerset.mpr hJ,hJ,ht.ge, ht.trans_le p.R_pos, ?_⟩⟩
    rw [ht,hj,one_mul]
  have hd := (Control.budget_le p.c_le _).trans_lt
    (p.decoder_of_le (T.capped.labels_card_le p.h))
  refine ⟨T.capped, ?_, T.capped.exists_control_decoder _ hD hl hd⟩
  intro P
  exact (T.capped_pos_card p.d_pos p.h P).trans_eq (congrArg (· + 1) p.D_eq.symm)

variable {p} {e E r : ℕ} {T : p.AlphabetTree}

theorem markerChoice (A : Alphabet p T e E r)
    (hr : 20 + 12*Fintype.card (Pattern p.Points) ≤ r) :
    Nonempty (Marker (Pattern p.Points) (Geo.Grid E r) (p.markerSize e r ^ 19)) := by
  have ht : r ≤ p.markerSize e r :=
    Nat.le_self_pow (Nat.mul_pos (Nat.mul_pos (by decide) p.D_pos) A.he).ne' _
  obtain ⟨m⟩ := marker_at (Pattern p.Points) (p.markerSize e r) (hr.trans ht)
  have hc : Fintype.card (Geo.Grid E r) = p.markerSize e r ^ 20 := A.hQ.trans A.ht.symm
  exact ⟨m.pull (Fintype.equivFinOfCardEq hc).toEmbedding⟩

noncomputable def makeData (A : Alphabet p T e E r) (dec : Decoder p.Points)
    (m : Marker (Pattern p.Points) (Geo.Grid E r) (p.markerSize e r ^ 19))
    (dir : p.Policy E e r) :
    GraphData p.Points (p.Letters E r) p.d p.R p.D E r (p.markerSize e r)
      (p.markerSize e r ^ 19) where
  tree := T
  h := p.h
  dec := dec
  f := A.f
  locality := A.locality
  leaves := (Fintype.card_fin p.D).le
  q0 := fun _ => ⟨0, Nat.zero_lt_of_lt A.hr⟩
  index := Geo.canonicalIndex (Fintype.card_fin p.D).le p.D_pos
  index_inj := Geo.canonicalIndex_inj (Fintype.card_fin p.D).le p.D_pos T p.h
  marker := m
  dir := dir

end Outer
end Six
