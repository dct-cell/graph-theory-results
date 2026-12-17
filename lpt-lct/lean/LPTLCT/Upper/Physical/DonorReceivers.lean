module

public import LPTLCT.Upper.Physical.Rate
public import LPTLCT.Upper.Physical.Geometry

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-! # The cost of the protected ear -/

namespace Protect

open Search Rate

variable {ξ : ℝ} {k T : ℕ}

theorem log_large (g : Large ξ k) : 10000 ≤ logK k := by
  have := g.lower
  omega

theorem log_power (g : Large ξ k) : 10000 ≤ (logK k)^5 :=
  (log_large g).trans (Nat.le_self_pow (by decide) _)

/-- Divide the ear's cost certificate by its large logarithmic weight,
retaining an integer inequality throughout. -/
theorem remove_weight {w e : ℕ} (weight : 10000 ≤ w) (line : 10000*T ≤ k)
    (cost : w*e ≤ 4*k + w*(2*T)) : 10000*e ≤ 6*k := by
  have le := Nat.mul_le_mul_right (e-2*T) weight
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at le
  omega

end Protect

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-! # Counting eligible donor terminals -/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Donor

variable (d : Donor C)

def candidate : Finset (Fin b) := univ.filter fun a => A.terminal d.i a ∈ d.W

@[simp] theorem mem_candidate {a : Fin b} : a ∈ d.candidate ↔ A.terminal d.i a ∈ d.W := by
  simp [candidate]

theorem candidate_image : d.candidate.image (A.terminal d.i) = d.W := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact d.mem_candidate.mp ha
  · intro y hy
    have hit : A.terminal d.i (C.index d.i y (d.entry y hy)) = y := C.endpoint _ _ _
    exact mem_image.mpr ⟨_,d.mem_candidate.mpr (hit.symm ▸ hy),hit⟩

theorem candidate_card : d.candidate.card = d.W.card := by
  rw [← d.candidate_image,card_image_of_injective _ (A.terminal_inj _)]

theorem candidate_bound : d.W.card ≤ b := by
  rw [← d.candidate_card]
  simpa using card_le_univ d.candidate

end Donor

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# Passing the surviving rows to the collector

Use every incidence whose row and gate are available, not just incidences
with donor labels. Both degree lower bounds are rounded upwards.
-/

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Donor

variable (d : Donor C) {q loss : ℕ}

def receiving : Table V m :=
  C.entries.filter fun e => e.1 ∈ d.rows ∧ e.2 ∈ d.gates

@[simp] theorem receiving_mem {r : Fin m} {y : V} :
    (r,y) ∈ d.receiving ↔ (r,y) ∈ C.entries ∧ r ∈ d.rows ∧ y ∈ d.gates :=
  mem_filter

theorem receiving_rows : Table.rows d.receiving ⊆ d.rows := by
  intro i hi
  obtain ⟨_,h⟩ := Table.mem_rows.mp hi
  exact (d.receiving_mem.mp h).2.1

theorem receiving_gates : Table.gates d.receiving ⊆ d.gates := by
  intro i hi
  obtain ⟨_,h⟩ := Table.mem_gates.mp hi
  exact (d.receiving_mem.mp h).2.2

theorem receiving_parents {y : V} (hy : y ∈ d.gates) :
    Table.parents d.receiving y = C.parents y ∩ d.rows := by
  ext i
  simp only [Table.mem_parents,receiving_mem,hy,mem_inter,and_true]

theorem receiving_terms {i : Fin m} (hi : i ∈ d.rows) :
    Table.terms d.receiving i = C.terms i ∩ d.gates := by
  ext y
  simp only [Table.mem_terms,receiving_mem,hi,mem_inter,true_and]

private theorem round_bound {x y z : ℕ} (pos : 0 < y) (bound : x ≤ y * z) :
    (x+y-1)/y ≤ z := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul,Nat.mul_comm z]
  omega

def receivers (hp : C.Pruned q loss) :
    Receivers C d.H ((b + 16*loss - 1)/(16*loss)) ((C.degree + 15)/16) where
  E := d.receiving
  sub := filter_subset _ _
  clear := d.clear
  rows := fun i hi => d.rows_off i (d.receiving_rows hi)
  gates := d.gates_off.mono_left d.receiving_gates
  dense := by
    intro r hr
    have inside := d.receiving_rows hr
    have many := hp.dense r (d.rows_sub inside)
    have pos : 0 < loss := by
      have h := (C.index _ _ d.hi).isLt
      by_contra! no
      rw [Nat.eq_zero_of_le_zero no] at many
      simp at many
      omega
    rw [d.receiving_terms inside]
    apply round_bound (by positivity)
    exact many.trans ((Nat.mul_le_mul_left _ (d.dense r inside)).trans_eq (by ring))
  max_degree := by
    intro y hy
    have inside := d.receiving_gates hy
    rw [d.receiving_parents inside]
    have upper := (hp.columns y (d.gates_sub inside)).2
    have le : (C.parents y ∩ d.rows).card ≤ (C.parents y).card := card_le_card inter_subset_left
    omega

theorem many_rec (hp : C.Pruned q loss) : (d.receivers hp).Many d.W := by
  intro y hy
  change _ ≤ (Table.parents d.receiving y).card
  rw [d.receiving_parents (d.available hy)]
  have a := (hp.columns y (d.W_sub hy)).1
  have b := d.degree y hy
  omega

theorem many_subset (hp : C.Pruned q loss) {W : Finset V} (sub : W ⊆ d.W) :
    (d.receivers hp).Many W := fun y hy => d.many_rec hp y (sub hy)

theorem rec_row_ne (hp : C.Pruned q loss) {i : Fin m}
    (hi : i ∈ Table.rows (d.receivers hp).E) : i ≠ d.i ∧ i ≠ d.j :=
  d.rows_ne i (d.receiving_rows hi)

theorem rec_gate_sub (hp : C.Pruned q loss) : Table.gates (d.receivers hp).E ⊆ C.gates :=
  d.receiving_gates.trans d.gates_sub

end Donor

end LargeTransversals.Upper.Physical

end

end
