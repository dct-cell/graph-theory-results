module

public import Six.GraphReplace
public import Six.GraphOutputs
public import Mathlib.Data.Finset.Prod

/-!
# Representatives for one pair of labels

The record uses all positions at every sublabel, including the current
label. It is therefore slightly larger than the data needed for endpoint
replacement. This uniform record has a direct product bound.
-/

@[expose] public section

namespace Six.GraphData

open Finset

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
    {d R D E r k kM : ℕ} (G : GraphData Ω α d R D E r k kM)
    {P L : Pattern Ω}

/-- The output indices needed to describe the class of an endpoint. -/
def groupSlots (P : Pattern Ω) : Finset (Pattern Ω × Node Ω) :=
  P.powerset.biUnion fun Q => ({Q} : Finset (Pattern Ω)) ×ˢ G.tree.pos G.h Q

theorem mem_groupSlots {Q : Pattern Ω} {i : Node Ω} :
    (Q,i) ∈ G.groupSlots P ↔ Q ⊆ P ∧ i ∈ G.tree.pos G.h Q := by
  simp [groupSlots]

/-- The same layer bound applies to sublabels which need not themselves
be admissible outer labels. -/
theorem sublabelPos_card {Q : Pattern Ω} (hv : G.tree.Valid G.h G.dec P L)
    (hs : Q ⊆ P) : (G.tree.pos G.h Q).card ≤ D + 1 := by
  have hlevel := G.tree.layers (heightOf G.h Q)
    ((heightOf_mono hs).trans hv.legal.2.2.1)
  have hn (v : ↥(G.tree.layer (heightOf G.h Q))) : v.val.Nonempty :=
    card_pos.mp ((hlevel.width v.val v.property).symm ▸ hlevel.pos)
  let pick (v : ↥(G.tree.layer (heightOf G.h Q))) := (hn v).choose
  have hi : Function.Injective pick := by
    intro u v he
    apply Subtype.ext
    by_contra hne
    have hm : pick u ∈ v.val := he.symm ▸ (show pick v ∈ v.val from (hn v).choose_spec)
    exact disjoint_left.mp (hlevel.disj _ u.property _ v.property hne) (hn u).choose_spec hm
  have h := (Fintype.card_le_of_injective _ hi).trans G.leaves
  rw [Fintype.card_coe] at h
  exact (card_insert_le _ _).trans (Nat.add_le_add_right h _)

theorem groupSlots_card (hv : G.tree.Valid G.h G.dec P L) :
    (G.groupSlots P).card ≤ (D + 1) * 2 ^ P.card := by
  unfold groupSlots
  rw [Nat.mul_comm, ← card_powerset]
  apply card_biUnion_le_card_mul
  intro Q hQ
  rw [card_product, card_singleton, one_mul]
  exact G.sublabelPos_card hv (mem_powerset.mp hQ)

/-- Record the remaining raw letters and the visible table entries. -/
def groupKey (F : Node Ω) (P L : Pattern Ω) (x : Ω → α) :
    (↥(cover L \ F) → α) × (↥(G.groupSlots P) → Geo.Grid E r) :=
  (fun i => x i, fun a => G.f a.val.1 a.val.2 x)

theorem replace_of_key_eq {F : Node Ω} {x y z : Ω → α}
    (hfixed : ∀ i ∈ F, x i = z i)
    (hkey : G.groupKey F P L x = G.groupKey F P L z)
    (e : G.Edge P L x y) : G.Edge P L z y := by
  have htable (Q : Pattern Ω) (hs : Q ⊆ P) (i : Node Ω) (hi : i ∈ G.tree.pos G.h Q) :
      G.f Q i x = G.f Q i z :=
    congrFun (congrArg Prod.snd hkey) ⟨(Q,i), (G.mem_groupSlots).mpr ⟨hs,hi⟩⟩
  apply e.replace_left
  · intro i hi
    by_cases hf : i ∈ F
    · exact hfixed i hf
    · exact congrFun (congrArg Prod.fst hkey) ⟨i, mem_sdiff.mpr ⟨hi,hf⟩⟩
  · exact fun Q hQ => htable Q hQ.1
  · funext i
    exact htable P (Subset.refl _) i.val (mem_insert_of_mem (mem_sdiff.mp i.property).1)
  · exact htable P (Subset.refl _) univ (mem_insert_self _ _)

/-- Choose one actual word in each nonempty class. -/
private theorem representatives {X Y : Type} [Fintype Y] (V : Finset X) (g : X → Y) :
    ∃ S ⊆ V, S.card ≤ Fintype.card Y ∧ ∀ x ∈ V, ∃ z ∈ S, g x = g z := by
  classical
  let A := V.image g
  have hit (a : ↥A) := mem_image.mp a.property
  let pick (a : ↥A) := (hit a).choose
  refine ⟨A.attach.image pick, ?_, card_image_le.trans ?_, ?_⟩
  · intro z hz
    obtain ⟨a, _, rfl⟩ := mem_image.mp hz
    exact (hit a).choose_spec.1
  · rw [card_attach]
    exact card_le_univ _
  · intro x hx
    let a : ↥A := ⟨g x, mem_image_of_mem _ hx⟩
    exact ⟨pick a, mem_image_of_mem _ (mem_attach _ _), (hit a).choose_spec.2.symm⟩

/-- At most one representative per key suffices, without having to choose
an independent set of representatives. -/
theorem onePatternRepresentatives [Fintype α] {F : Node Ω} {W₀ : Finset (Ω → α)}
    (hfixed : ∀ x ∈ W₀, ∀ z ∈ W₀, ∀ i ∈ F, x i = z i)
    (_hv : G.tree.Valid G.h G.dec P L) :
    ∃ S ⊆ W₀, S.card ≤ Fintype.card α ^ (cover L \ F).card *
      (r ^ E) ^ (G.groupSlots P).card ∧
      ∀ x ∈ W₀, ∃ z ∈ S, ∀ y, G.Edge P L x y → G.Edge P L z y := by
  obtain ⟨S, hsub, hc, he⟩ := representatives W₀ (G.groupKey F P L)
  refine ⟨S, hsub, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Geo.grid_card] at hc
    exact hc
  · intro x hx
    obtain ⟨z, hz, e⟩ := he x hx
    exact ⟨z, hz, fun _ => G.replace_of_key_eq (hfixed x hx z (hsub hz)) e⟩

end Six.GraphData
