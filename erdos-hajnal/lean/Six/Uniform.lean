module

public import Six.UniformPowers
public import Six.UniformFibres

/-!
# Simultaneous short lists for the tree construction

Use the finite certificate argument for independent array slots. Each slot is
addressed by a label, a position and a subword. A list sees the outputs at all
proper sublabels and all positions except the predicted position at this
label. This allows the position sets to vary across levels.
-/

@[expose] public section

namespace Six

open Function Fintype LongHoles.Lists

namespace UniformProof

variable {Ω α Q : Type} {B M k sMax W : ℕ}

private abbrev Label (Ω : Type) := Finset (Finset Ω)

private abbrev Letter (Ω α : Type) := Σ i : Finset Ω, ↥i → α

private abbrev Raw (Ω α : Type) := Label Ω × Finset Ω × Letter Ω α

private abbrev View (sMax W : ℕ) (Q : Type) := Fin (2 ^ sMax) → Fin W → Q

private def restrict (i : Finset Ω) (x : Ω → α) : Letter Ω α :=
  ⟨i, fun u => x u⟩

private def table (f : Raw Ω α → Q) : UniformTable Ω α Q :=
  fun P i x => f (P, i, restrict i x)

private theorem table_local (f : Raw Ω α → Q) : UniformLocal (table f) := by
  intro P i x y h
  have e : restrict i x = restrict i y := by
    unfold restrict
    apply congrArg (Sigma.mk i)
    funext u
    exact h u u.property
  unfold table
  rw [e]

private noncomputable def labelIndex (P : Label Ω) (h : P.card ≤ sMax) :
    ↥P.powerset ↪ Fin (2 ^ sMax) :=
  P.powerset.equivFin.toEmbedding.trans
    (Fin.castLEEmb (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide) h))

variable (pos : Finset (Finset Ω) → Finset (Finset Ω)) (hpos : ∀ P, (pos P).card ≤ W)

private noncomputable def coordIndex (T : Label Ω) : ↥(pos T) ↪ Fin W :=
  (pos T).equivFin.toEmbedding.trans (Fin.castLEEmb (hpos T))

private noncomputable def observe (sMax : ℕ) (q₀ : Q) (f : Raw Ω α → Q)
    (P : Label Ω) (j : Finset Ω) (x : Ω → α) : View sMax W Q := by
  classical
  exact if hs : P.card ≤ sMax then
    extend (labelIndex P hs) (fun T : ↥P.powerset =>
      extend (coordIndex pos hpos T.val) (fun i : ↥(pos T.val) =>
        if T.val = P ∧ i.val = j then q₀ else table f T.val i.val x)
        (fun _ => q₀))
      (fun _ _ => q₀)
  else fun _ _ => q₀

private theorem observe_at (q₀ : Q) (f : Raw Ω α → Q) (P : Label Ω) (j : Finset Ω)
    (x : Ω → α) (hs : P.card ≤ sMax) (T : Label Ω) (hT : T ⊆ P)
    (i : Finset Ω) (hi : i ∈ pos T) (hne : ¬ (T = P ∧ i = j)) :
    observe pos hpos sMax q₀ f P j x
      (labelIndex P hs ⟨T, Finset.mem_powerset.mpr hT⟩)
      (coordIndex pos hpos T ⟨i, hi⟩) = table f T i x := by
  classical
  rw [observe, dite_eq_left hs, (labelIndex P hs).injective.extend_apply]
  dsimp only
  rw [(coordIndex pos hpos T).injective.extend_apply]
  exact ite_eq_right hne

private noncomputable def scheme (α : Type) (q₀ : Q) (sMax : ℕ) :
    Scheme (Raw Ω α) Q (Fin (sMax + 1) × Finset Ω) (Label Ω)
      (Letter Ω α) (View sMax W Q) (Ω → α) where
  letter g x := restrict g.2 x
  active g P := P.card = g.1.val
  slot g P v := (P, g.2, v)
  separate _ _ _ _ _ e := ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
  view f g P x := observe pos hpos sMax q₀ f P g.2 x
  invariant := by
    classical
    intro g P x hP f f' he
    have hs : P.card ≤ sMax := hP.trans_le (Nat.le_of_lt_succ g.1.isLt)
    rw [observe, observe, dite_eq_left hs, dite_eq_left hs]
    apply congrArg (fun h => extend (labelIndex P hs) h (fun _ _ => q₀))
    funext T
    apply congrArg (fun h => extend (coordIndex pos hpos T.val) h (fun _ => q₀))
    funext i
    by_cases hij : T.val = P ∧ i.val = g.2
    · rw [ite_eq_left hij, ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_right hij]
      apply he
      rintro ⟨A, v, ha, e⟩
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      have ht : T.val = P := Finset.eq_of_subset_of_card_le
        (Finset.mem_powerset.mp T.property) (le_of_eq (hP.trans ha.symm))
      exact hij ⟨ht, (Prod.mk.inj e').1.symm⟩

private theorem uniform_table [Fintype α] (q₀ : Q) (f : Raw Ω α → Q)
    (hu : Uniform (scheme pos hpos α q₀ sMax) B M k f) :
    UniformLists B M k sMax pos (table f) := by
  classical
  intro s hs j L hlen hagree
  let g : Fin (sMax + 1) × Finset Ω := (⟨s, Nat.lt_succ_of_le hs⟩, j)
  let obs (P : Label Ω) := observe pos hpos sMax q₀ f P j
  let L' (P : Label Ω) := extend (obs P) (L P) (fun _ => ∅)
  have hlen' (P z) : (L' P z).card ≤ k := by
    rw [show L' P z = _ from extend_def _ _ _ _]
    split
    · exact hlen _ _
    · exact Nat.zero_le _
  obtain ⟨H, hH, he⟩ := hu g L' hlen'
  let A := Finset.univ.filter (fun v : ↥j → α => Sigma.mk j v ∈ H)
  have ha : A.card ≤ H.card := by
    apply Finset.card_le_card_of_injOn (Sigma.mk j)
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · exact sigma_mk_injective.injOn
  refine ⟨A, ha.trans_lt hH, ?_⟩
  intro x t hM ht
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, he x ?_⟩
  refine ⟨t, hM, ?_⟩
  intro P hP
  obtain ⟨hc, hit⟩ := ht P hP
  refine ⟨hc, ?_⟩
  have hfac : FactorsThrough (L P) (obs P) := by
    intro y z hyz
    have read (T : Label Ω) (hT : T ⊆ P) (i : Finset Ω) (hi : i ∈ pos T)
        (hne : ¬ (T = P ∧ i = j)) : table f T i y = table f T i z := by
      have hmax : P.card ≤ sMax := hc.trans_le hs
      rw [← observe_at pos hpos q₀ f P j y hmax T hT i hi hne,
        ← observe_at pos hpos q₀ f P j z hmax T hT i hi hne]
      exact congrFun (congrFun hyz _) _
    apply hagree P hc y z
    · intro T hT i hi
      exact read T hT.1 i hi (fun h => hT.ne h.1)
    · intro i hi hne
      exact read P (Finset.Subset.refl P) i hi (fun h => hne h.2)
  change table f P j x ∈ extend (obs P) (L P) (fun _ => ∅) (obs P x)
  rw [hfac.extend_apply]
  exact hit

include hpos in
/-- The independent array is chosen just once for all layers and predictions. -/
theorem maps [Fintype Ω] [Fintype α] [Fintype Q] [Nonempty Q]
    (cost : UniformCost sMax (card Ω) W (card α) (card Q) B M k) :
    ∃ f : UniformTable Ω α Q, UniformLocal f ∧ UniformLists B M k sMax pos f := by
  classical
  let q₀ : Q := Classical.choice inferInstance
  obtain ⟨f, hf⟩ := uniformLists (scheme pos hpos α q₀ sMax) B M k (by
    simp only [Label, View, card_prod, card_fun, card_finset, card_fin,
      ← Nat.pow_mul (card Q) W (2 ^ sMax)]
    exact cost)
  exact ⟨_, table_local f, uniform_table pos hpos q₀ f hf⟩

end UniformProof

/-- Uniform tables with the numerical cost separated from the combinatorics. -/
theorem uniformExistence (Ω α Q : Type) [Fintype Ω] [Fintype α] [Fintype Q] [Nonempty Q] :
    UniformExistence Ω α Q := by
  intro sMax W B M k pos hpos cost
  exact UniformProof.maps pos hpos cost

/-- A convenient specialization to the cardinalities in the construction. -/
theorem uniformMaps_standard {Ω α Q : Type} [Fintype Ω] [Fintype α] [Fintype Q]
    {D W sMax r e : ℕ}
    (hD : 0 < D) (hr : 0 < r)
    (hwidth : W * 2 ^ sMax + 1 ≤ D ^ 2 / 8)
    (hN : ((sMax + 1) * 2 ^ D) * 2 ^ (2 * 2 ^ (2 ^ D)) < (r ^ (1000 * D * e)) ^ (D ^ 4))
    (hΩ : card Ω = D) (hα : card α = (r ^ (1000 * D * e)) ^ (D ^ 4))
    (hQ : card Q = r ^ (1000 * D * e))
    (pos : Finset (Finset Ω) → Finset (Finset Ω)) (hpos : ∀ P, (pos P).card ≤ W) :
    ∃ f : UniformTable Ω α Q, UniformLocal f ∧
      UniformLists ((r ^ (1000 * D * e)) ^ (D ^ 2 / 8)) (4000 * D ^ 6)
        (r ^ (1000 * D * e) / r ^ e) sMax pos f := by
  have : Nonempty Q := card_pos_iff.mp (hQ.symm ▸ Nat.pow_pos hr)
  apply UniformProof.maps pos hpos
  rw [hΩ, hα, hQ]
  exact uniformCost_standard hD hr hwidth hN

end Six
