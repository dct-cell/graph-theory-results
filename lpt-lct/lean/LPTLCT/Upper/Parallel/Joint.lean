module

public import LPTLCT.Upper.Parallel.SeveralRoles

@[expose] public section

noncomputable section

/-!
# A single simultaneous cut for every panel

The search starts outside every group cut. All labels compare in their
own eligible panels, without a change to the clock system. When returning
to the primary partition, the remaining group cuts become part of the
reported frontier. Only the uncharged difference is added to the frontier.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Search.Grow Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k}
    {A : State q.all.cfg} {d n depth : ℕ} {front : Finset V}

theorem separated (safe : A.Safe q.barriers.walls) (hd : d < q.g) :
    q.all.Separated (Search.Count.boundary A d) := by
  intro i hi j hj u hu v hv p free
  apply Frontier.separate safe (Joint.Data.alive A hi) hj hd hu hv p
  exact fun _ hw => Joint.Data.open_at (Finset.disjoint_left.mp free (List.mem_toFinset.mpr hw))

theorem main_s₁ (r : q.Valid) (front : Finset V) :
    q.main.S₁ (q.extraVerts ∪ front) = q.all.S₁ front := by
  rw [Joint.Data.S₁,Joint.Data.S₀,Joint.Data.S₁,Joint.Data.S₀,q.allCuts_eq]
  change q.main.H ∪ q.main.allCuts ∪ (q.extraVerts ∪ front) =
    q.main.H ∪ q.allCuts ∪ front
  rw [← union_assoc,union_assoc q.main.H,r.union_extra]

theorem lift_sep (r : q.Valid) (h : q.all.Separated front) :
    q.main.Separated (q.extraVerts ∪ front) := by
  intro i hi j hj u hu v hv p miss
  rw [main_s₁ r] at miss
  exact h i hi j hj u hu v hv p miss

theorem charge (r : q.Valid) (h : front.card ≤ q.amount n depth) :
    q.main.total + (q.extraVerts ∪ front).card ≤ q.X + q.amount n depth := by
  refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
  rw [← Nat.add_assoc]
  exact Nat.add_le_add r.extras_le h

theorem package (r : q.Valid) (h : q.all.Separated front) (small : front.card ≤ q.amount n depth) :
    q.Result n depth (q.extraVerts ∪ front) := by
  have c := Poly.Sim.Data.charge r small
  exact ⟨lift_sep r h,(Nat.le_add_left _ _).trans c,
    (Nat.add_le_add_right (show q.main.allCuts.card ≤ q.main.total from card_biUnion_le) _).trans c⟩

namespace Valid
variable [Fintype V] (r : q.Valid)
include r

/-- The stronger bound counts even primary cuts with multiplicity.
The sum extends over active groups, even if some have no surviving label. -/
theorem search_paid (no : q.NoDirect) (height : t.p.length < 2^depth) :
    ∃ front, q.Result (Fintype.card V) depth front ∧
      q.main.total + front.card ≤ q.X + q.amount (Fintype.card V) depth := by
  obtain ⟨A,safe⟩ := r.safe no
  have space := (Nat.le_succ t.p.length).trans (t.card.ge.trans (card_le_univ _))
  obtain ⟨d,hd,small⟩ := r.boundary safe.toRecorded (r.no_pair safe) space (card_le_univ _) height
  exact ⟨_,package r (separated safe hd) small,Poly.Sim.Data.charge r small⟩

theorem search (no : q.NoDirect) (height : t.p.length < 2^depth) :
    ∃ front, q.Result (Fintype.card V) depth front := by
  obtain ⟨front,h,_⟩ := r.search_paid no height
  exact ⟨front,h⟩

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end
