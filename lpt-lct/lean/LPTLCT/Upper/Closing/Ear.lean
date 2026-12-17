module

public import LPTLCT.Upper.Closing.Interface

@[expose] public section

noncomputable section

namespace LargeTransversals.Upper.Cube

open SimpleGraph Finset Physical Physical.ReturnChoice

/-!
# Ears anchored at any specified donor

In addition to the reference ear we need its disjointness from the
bodies of every other row in the full table, including rows that
subsequently lose many of their gates.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

section Build
variable {i j : Fin m} {z : V} {r : Back R i} {s' : Back R j}

private theorem make_clean_donor (clean : C.ClearStarts) (hi : (i,z) ∈ C.entries) (hj : (j,z) ∈ C.entries)
    (ne : i ≠ j) (dis : Disjoint r.path.verts s'.path.verts)
    (avoid : z ∉ r.path.verts ∪ s'.path.verts)
    (plan : Plan C i j z (r.path.verts ∪ s'.path.verts))
    (last : ∀ y : V, ∀ hy : (i,y) ∈ C.entries, (C.path i y hy).x ∈ (crop hi).support.toFinset) :
    ∃ d : Donor C, d.i = i ∧ CleanEar d := by
  obtain ⟨e,ear,interval⟩ := close hi hj ne dis avoid
  refine ⟨⟨clean,i,j,z,hi,hj,ne,e,plan.rows,plan.gates,plan.W,plan.rows_sub,plan.rows_ne,
    ?_,plan.gates_sub,?_,plan.dense,plan.degree,plan.eligible,plan.available,plan.many,
    interval.le.trans (crop_sub hi),?_,?_,?_,?_⟩,rfl,?_⟩
  · intro u hu
    obtain ⟨ui,uj⟩ := plan.rows_ne u hu
    have member := plan.rows_sub hu
    rw [ear]
    exact disjoint_union_right.mpr ⟨body_off R u,disjoint_union_right.mpr
      ⟨(arm_clean hi r clean member ui.symm).symm,
        (arm_clean hj s' clean member uj.symm).symm⟩⟩
  · rw [ear]
    apply Finset.disjoint_left.mpr
    intro y hy hm
    obtain ⟨diff,away⟩ := plan.clean y hy
    have gate := plan.gates_sub hy
    rcases mem_union.mp hm with hd | h
    · exact disjoint_left.mp R.miss (C.sub gate) hd
    rcases mem_union.mp h with h | h
    · exact gate_off_arm clean hi gate diff (fun hv => away (mem_union_left _ hv)) h
    · exact gate_off_arm clean hj gate diff (fun hv => away (mem_union_right _ hv)) h
  · intro y _ hy
    exact interval.ge (last y hy)
  · rw [ear]
    exact (subset_union_right.trans subset_union_right).trans subset_union_left
  · rw [ear,interval]
    intro u hu
    obtain ⟨uc,h⟩ := mem_inter.mp hu
    have ub : u ∈ body R i := mem_union_left _ uc
    rcases mem_union.mp h with hd | h
    · exact (disjoint_left.mp (body_off R i) ub hd).elim
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · have eq := back_contact r h ub
        exact mem_union_left _ (eq.symm ▸ List.mem_toFinset.mpr (crop hi).start_mem_support)
      · exact h
    · exact (disjoint_left.mp (arm_clean hj s' clean (C.row_mem hi) ne.symm) h ub).elim
  · rw [ear]
    have sum := Nat.mul_le_mul_left (L^5) (h_union_le F D (arm hi r) (arm hj s'))
    rw [Nat.mul_add] at sum
    exact sum.trans ((Nat.add_le_add (arm_cost hi r) (arm_cost hj s')).trans_eq (by ring))

  · intro l member li lj
    change Disjoint (body R l) (D ∪ e.verts)
    rw [ear]
    exact disjoint_union_right.mpr ⟨body_off R l,disjoint_union_right.mpr
      ⟨(arm_clean hi r clean member li.symm).symm,
        (arm_clean hj s' clean member lj.symm).symm⟩⟩

end Build

theorem donor_at (C : Class A) (clean : C.ClearStarts) (big : 32 ≤ L)
    (dense : ∀ r ∈ C.rows, 4 ≤ (C.terms r).card)
    (degree : ∀ y ∈ C.gates, 4 ≤ (C.parents y).card)
    (i : Fin m) (mem : i ∈ C.rows) : ∃ d : Donor C, d.i = i ∧ CleanEar d := by
  obtain ⟨z,hi,last⟩ := last_mark C mem
  obtain ⟨j,hj,diff⟩ := exists_mem_ne
    ((show 1 < 4 by decide).trans_le (degree z (C.gate_mem hi))) i
  have h' := Table.mem_parents.mp hj
  obtain ⟨u,v,dis,uu,vv⟩ := R.returns i j diff.symm
  let X := fun a => (u a).path.verts ∪ (v a).path.verts
  have rare : ∀ y ∈ C.gates, (seen X y).card ≤ 2 := by
    intro y hy
    exact (union_bound y).trans
      (Nat.add_le_add (once clean mem u uu hy) (once clean (C.row_mem h') v vv hy))
  obtain ⟨a,ok,⟨plan⟩⟩ := clean_choice C (j := j) hi big dense degree X rare
  exact make_clean_donor clean hi h' diff.symm (dis a a) ok plan last

/-- Close the donor ear on the longer arc of the original cycle.
Every mark between the donor base and its return mark is retained. -/
theorem donor_cycle {u : V} {p : G.Walk u u} (d : Donor C)
    (base : p.support.toFinset = D) (cy : p.IsCycle) :
    ∃ x : V, ∃ c : G.Walk x x, c.IsCycle ∧ p.length ≤ 2*c.length ∧
      c.support.toFinset ⊆ d.H ∧ d.ear.I ⊆ c.support.toFinset := by
  have hx := base.ge d.ear.hu
  have hy := base.ge d.ear.hv
  obtain ⟨q,hq,sub,len⟩ := cycle_longArc cy hy hx d.ear.ne.symm
  have long : 2 ≤ q.length := by have := cy.three_le_length; omega
  have inD := sub.trans base.le
  have cycle := close_cycle d.ear.simple hq (Or.inr long)
    (fun v hv hw => d.ear.outside.2 v hv (inD (List.mem_toFinset.mpr hw)))
  refine ⟨_,_,cycle,?_,?_,?_⟩
  · rw [Walk.length_append]
    omega
  · rw [vertices_append]
    exact union_subset subset_union_right (inD.trans subset_union_left)
  · rw [vertices_append]
    exact d.ear.I_sub.trans subset_union_left

end LargeTransversals.Upper.Cube

end
