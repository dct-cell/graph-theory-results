module

public import Six.GraphDefs
public import Six.GeometryDistance
public import Six.TreeBasic

/-! Rules for replacing an endpoint, and the distance-class hypothesis
used by the structural argument. -/

@[expose] public section

namespace Six.GraphData

open Finset Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {d R D E r k kM : ℕ}
variable {G : GraphData Ω α d R D E r k kM} {P L : Pattern Ω} {x y z : Ω → α}

theorem out_eq_of_vals_eq (h : G.vals P L x = G.vals P L y) :
    G.out P L x = G.out P L y := by
  funext j
  by_cases hj : j ∈ G.active P L
  · simp only [out, ite_eq_left hj]
    exact congrFun h ⟨j, hj⟩
  · simp [out, hj]

theorem Edge.replace_left (e : G.Edge P L x y)
    (ha : ∀ i ∈ cover L, x i = z i)
    (hl : G.low P x z) (hv : G.vals P L x = G.vals P L z)
    (hm : G.mark P x = G.mark P z) : G.Edge P L z y := by
  obtain ⟨w, hw, ha', hd⟩ := e.direction
  refine ⟨e.valid, fun i hi => (ha i hi).symm.trans (e.agrees i hi),
    fun Q hQ i hi => (hl Q hQ i hi).symm.trans (e.lower Q hQ i hi),
    ?_, w, hw, ?_, ?_⟩
  · rw [← hm]
    exact e.marked
  · rw [← hv]
    exact ha'
  · rw [← G.payload_eq ha, ← out_eq_of_vals_eq hv]
    exact hd

theorem Edge.replace_right (e : G.Edge P L x y)
    (ha : ∀ i ∈ cover L, y i = z i)
    (hl : G.low P y z) (hv : G.vals P L y = G.vals P L z)
    (hm : G.mark P y = G.mark P z) : G.Edge P L x z :=
  (e.symm.replace_left ha hl hv hm).symm

theorem Edge.val_ne (e : G.Edge P L x y) {i : Node Ω}
    (hi : i ∈ G.active P L) : G.f P i x ≠ G.f P i y := by
  obtain ⟨_, hw, ha, _⟩ := e.direction
  exact ha.ne hw ⟨i, hi⟩

theorem Edge.no_copy (e : G.Edge P L x y) {i : Node Ω}
    (hi : i ∈ G.active P L) : ¬ ∀ j ∈ i, x j = y j :=
  fun he => e.val_ne hi (G.locality P i x y he)

theorem Edge.no_mixing (e : G.Edge P L x y)
    {V : Finset (Ω → α)} (hd : FixedDistance (G.tree.labels G.h) (G.tree.pos G.h) G.f V)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    {i j : Node Ω} (hi : i ∈ G.active P L) (hj : j ∈ G.active P L)
    (hzi : ∀ a ∈ i, z a = x a) (hzj : ∀ a ∈ j, z a = y a) : False := by
  obtain ⟨_, hw, ha, _⟩ := e.direction
  classical
  have hp : P ∈ G.tree.labels G.h :=
    mem_filter.mpr ⟨mem_powerset.mpr e.valid.legal.1, e.valid.legal⟩
  have hsub : G.active P L ⊆ G.tree.pos G.h P := by
    intro u hu
    exact mem_insert_of_mem (mem_sdiff.mp hu).1
  have hne : i ≠ j := by
    rintro rfl
    exact e.no_copy hi (fun a hu => (hzi a hu).symm.trans (hzj a hu))
  exact hd.no_mixing G.locality hp hsub (G.coeff_injective e.valid.legal)
    hx hy hz hw ha hi hj hne hzi hzj

theorem Edge.nested (e : G.Edge P L x y) {Q U : Pattern Ω} (e' : G.Edge Q U x z)
    (hp : P ⊂ Q) (hl : cover L ⊆ cover U) : G.Edge P L z y := by
  apply e.replace_left (fun i hi => e'.agrees i (hl hi))
  · intro T ht i hi
    exact e'.lower _ (lt_trans ht hp) i hi
  · funext i
    exact e'.lower P hp i.val (mem_insert_of_mem (mem_sdiff.mp i.property).1)
  · exact e'.lower P hp univ (mem_insert_self _ _)

end Six.GraphData
