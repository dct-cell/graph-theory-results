module

public import Six.GraphDefs
public import Six.Geometry
public import Six.HitDefs

/-! Passing from an independent collection of representatives to short
lists on the active positions, including the whole-word marker. -/

@[expose] public section

namespace Six.GraphData

open Finset Geo

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {d R D E r k kM t e : ℕ}
variable (G : GraphData Ω α d R D E r k kM) {P L : Pattern Ω}

theorem active_nonempty (hv : G.tree.Valid G.h G.dec P L)
    (hp : P ≠ G.tree.layer 0) : (G.active P L).Nonempty := by
  by_contra h
  have hsub : G.tree.layer (heightOf G.h P) ⊆ L := by
    intro i hi
    by_contra hn
    exact h ⟨i, mem_sdiff.mpr ⟨hi, hn⟩⟩
  have he : L = G.tree.layer (heightOf G.h P) := Subset.antisymm hv.nodes hsub
  have hc : cover L = univ := by
    rw [he]
    exact (G.tree.layers _ hv.legal.2.2.1).cover
  apply hp
  rw [← hv.rows, hc]
  simp [kids]

theorem marker_outside (hv : G.tree.Valid G.h G.dec P L) (hd : 2 ≤ d) :
    (univ : Node Ω) ∉ G.tree.layer (heightOf G.h P) := by
  intro h
  have hl := G.tree.layers _ hv.legal.2.2.1
  have hs : G.tree.layer (heightOf G.h P) ⊆ {univ} := by
    intro i hi
    apply mem_singleton.mpr
    by_contra hne
    obtain ⟨u, hu⟩ := card_pos.mp ((hl.width i hi).symm ▸ hl.pos)
    exact disjoint_left.mp (hl.disj i hi univ h hne) hu (mem_univ _)
  have h1 := card_le_card hs
  rw [hl.count, card_singleton] at h1
  have h2 : d ≤ num d (heightOf G.h P) :=
    Nat.le_self_pow (n := 20 ^ heightOf G.h P) (by
      have hh : 0 < 20 ^ heightOf G.h P := Nat.pow_pos (by decide)
      omega) d
  omega

theorem active_card_le (hv : G.tree.Valid G.h G.dec P L) :
    Fintype.card ↥(G.active P L) ≤ D := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (G.coeff P L) (G.coeff_injective hv.legal)

/-- Restore a full node-indexed output for the direction test. -/
def unpad (P L : Pattern Ω) (u : ↥(G.active P L) → Grid E r) (j : Node Ω) : Grid E r :=
  if h : j ∈ G.active P L then u ⟨j, h⟩ else G.q0

theorem unpad_vals (P L : Pattern Ω) (x : Ω → α) :
    G.unpad P L (G.vals P L x) = G.out P L x := by
  funext j
  by_cases hj : j ∈ G.active P L <;> simp [unpad, out, vals, hj]

theorem pos_sdiff (hv : G.tree.Valid G.h G.dec P L) (hd : 2 ≤ d) :
    G.tree.pos G.h P \ L = insert univ (G.active P L) := by
  have hn : (univ : Node Ω) ∉ L := fun h => G.marker_outside hv hd (hv.nodes h)
  ext i
  by_cases hi : i = univ
  · subst i
    simp [Tree.pos, hn]
  · simp [Tree.pos, active, hi]

theorem pos_sdiff_card (hv : G.tree.Valid G.h G.dec P L) (hd : 2 ≤ d) :
    (G.tree.pos G.h P \ L).card = Fintype.card ↥(G.active P L) + 1 := by
  rw [G.pos_sdiff hv hd, card_insert_of_notMem, Fintype.card_coe]
  exact fun h => G.marker_outside hv hd (mem_sdiff.mp h).1

theorem image_hitOutput_le (P L : Pattern Ω) (s : Finset (Ω → α)) :
    (s.image (hitOutput G.f (G.tree.pos G.h) P L)).card ≤
      (s.image (fun x => (G.vals P L x, G.mark P x))).card := by
  let join : ((↥(G.active P L) → Grid E r) × Grid E r) →
      (↥(G.tree.pos G.h P \ L) → Grid E r) := fun z i =>
    if h : i.val ∈ G.active P L then z.1 ⟨i.val, h⟩ else z.2
  have he (x : Ω → α) :
      hitOutput G.f (G.tree.pos G.h) P L x = join (G.vals P L x, G.mark P x) := by
    funext i
    dsimp only [hitOutput, join, vals, mark]
    split
    · rfl
    · rename_i hn
      obtain ⟨hm, hL⟩ := mem_sdiff.mp i.property
      rcases mem_insert.mp hm with h | h
      · rw [h]
      · exact (hn (mem_sdiff.mpr ⟨h, hL⟩)).elim
  let z := s.image (fun x => (G.vals P L x, G.mark P x))
  apply le_trans _ (card_image_le (s := z) (f := join))
  apply card_le_card
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_, mem_image_of_mem _ hx, (he x).symm⟩

/-- A restriction with no remaining edge of the specified complete label
has few active outputs in each fibre. -/
theorem fewOutputs (G : GraphData Ω α d R D E r k (t ^ 19))
    (hv : G.tree.Valid G.h G.dec P L) (hp : P ≠ G.tree.layer 0) (hd : 2 ≤ d)
    (hr : 1 < r) (he : 0 < e) (hE : E = 1000 * D * e)
    (hu : (3 * D) ^ (E * D) ≤ r) (ht : t ^ 20 = r ^ E) (hk : k ≤ t)
    {W : Finset (Ω → α)}
    (hind : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Edge P L x y) :
    FewOutputs G.f (G.tree.pos G.h) (r ^ E / r ^ e) W P L := by
  obtain ⟨p, hpa⟩ := G.active_nonempty hv hp
  intro x _
  rw [G.pos_sdiff_card hv hd]
  apply lt_of_le_of_lt (G.image_hitOutput_le P L _)
  refine independent_lt (G.coeff P L) ⟨p, hpa⟩ G.dir G.marker P L (G.payload L x) L
    (G.unpad P L) _ ?_ hr (G.active_card_le hv) he hE hu ht hk
  intro a ha b hb w hw halong hok hmark
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
  obtain ⟨hyW, hyc, hyl⟩ := mem_hitFibre.mp hy
  obtain ⟨hzW, hzc, hzl⟩ := mem_hitFibre.mp hz
  apply hind y hyW z hzW
  refine ⟨hv, fun i hi => (hyc i hi).symm.trans (hzc i hi),
    fun Q hQ i hi => (hyl Q hQ i hi).symm.trans (hzl Q hQ i hi),
    hmark, w, hw, halong, ?_⟩
  simp only [G.unpad_vals] at hok
  rw [← G.payload_eq hyc]
  exact hok

end Six.GraphData
