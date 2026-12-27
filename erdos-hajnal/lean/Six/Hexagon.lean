module

public import Six.IntegerPower

/-!
# The literal six-cycle

The six edges, nine nonedges and both homogeneous-set bounds are spelled
out without any project definitions in the theorem statement.
-/

@[expose] public section
namespace Six
open SimpleGraph Filter Finset

private theorem kind_of_pair :
    ∀ i j : Fin 6, i < j →
      ((cycleGraph 6).Adj i j →
        (i,j) ∈ ({(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)} : Finset (Fin 6 × Fin 6))) ∧
      (¬(cycleGraph 6).Adj i j →
        (i,j) ∈ ({(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)} :
            Finset (Fin 6 × Fin 6))) := by
  decide

/-- An elementary formulation for every sufficiently large order. -/
theorem literal_hexagon (ε : ℝ) (he : 0 < ε) :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G : SimpleGraph (Fin n),
      (¬ ∃ f : Fin 6 ↪ Fin n,
        (∀ p ∈ ({(0,1),(1,2),(2,3),(3,4),(4,5),(0,5)} : Finset (Fin 6 × Fin 6)),
          G.Adj (f p.1) (f p.2)) ∧
        (∀ p ∈ ({(0,2),(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5),(3,5)} :
            Finset (Fin 6 × Fin 6)), ¬ G.Adj (f p.1) (f p.2))) ∧
      (∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ G.Adj i j) →
        S.card ≤ K ∧ (S.card : ℝ) < (n : ℝ) ^ ε) ∧
      (∀ S : Finset (Fin n), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j) →
        (S.card : ℝ) < (n : ℝ) ^ ε) := by
  obtain ⟨K,h⟩ := allOrders ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨K,N,fun n hn => ?_⟩
  obtain ⟨G,hf,hK,hs,hc⟩ := hN n hn
  refine ⟨G,?_,?_,?_⟩
  · rintro ⟨f,yes,no⟩
    have pair (i j : Fin 6) (hij : i < j) : (cycleGraph 6).Adj i j ↔ G.Adj (f i) (f j) := by
      obtain ⟨h₁,h₂⟩ := kind_of_pair i j hij
      exact ⟨fun h => yes (i,j) (h₁ h),
        fun h => Classical.byContradiction fun hn' => no (i,j) (h₂ hn') h⟩
    have e : cycleGraph 6 = G.comap f := by
      ext i j
      change (cycleGraph 6).Adj i j ↔ G.Adj (f i) (f j)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact pair i j hlt
      · simp
      · exact ⟨fun h' => ((pair j i hgt).mp h'.symm).symm,
               fun h' => ((pair j i hgt).mpr h'.symm).symm⟩
    apply (hf _ (.hole 6 le_rfl)).false
    rw [e]
    exact SimpleGraph.Embedding.comap f G
  · intro S hS
    have hi : S.card ≤ G.indepNum :=
      SimpleGraph.IsIndepSet.card_le_indepNum (G := G) (t := S)
        (fun _ hi _ hj hij => hS _ hi _ hj hij)
    exact ⟨hi.trans hK,lt_of_le_of_lt (Nat.cast_le.mpr hi) hs⟩
  · intro S hS
    have hi : S.card ≤ G.cliqueNum :=
      SimpleGraph.IsClique.card_le_cliqueNum (G := G) (t := S)
        (fun _ hi _ hj hij => hS _ hi _ hj hij)
    exact lt_of_le_of_lt (Nat.cast_le.mpr hi) hc

/-- No graph-library notions or real powers occur in this statement. -/
theorem elementary_six_cycle :
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ E : Fin n → Fin n → Prop,
        (∀ i, ¬ E i i) ∧
        (∀ i j, E i j ↔ E j i) ∧
        (¬ ∃ f : Fin 6 → Fin n, Function.Injective f ∧
          ∀ i j : Fin 6, E (f i) (f j) ↔
            (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val) ∧
        (∀ m : ℕ, ∀ f : Fin m → Fin n, Function.Injective f →
          ((∀ i j, i ≠ j → E (f i) (f j)) ∨
           (∀ i j, i ≠ j → ¬ E (f i) (f j))) →
          m^k < n) := by
  intro k hk
  obtain ⟨N,hN⟩ := Six.integer_power k hk
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨G,hholes,_,_,hi,hc⟩ := hN n hn
  refine ⟨G.Adj,fun i h => h.ne rfl,fun i j => ⟨Adj.symm,Adj.symm⟩,?_,?_⟩
  · rintro ⟨f,hf,h⟩
    have cy : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔
        (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val := by decide
    let e : Fin 6 ↪ Fin n := ⟨f,hf⟩
    have eq : cycleGraph 6 = G.comap e := by
      ext i j
      exact (cy i j).trans (h i j).symm
    apply (hholes 6 le_rfl).false
    rw [eq]
    exact SimpleGraph.Embedding.comap e G
  · intro m f hf h
    let S := (univ : Finset (Fin m)).image f
    have card : S.card = m := (card_image_of_injective _ hf).trans
      (card_univ.trans (Fintype.card_fin _))
    rcases h with h | h
    · have cl : G.IsClique S := by
        intro i hei j hej hne
        obtain ⟨a,_,rfl⟩ := mem_image.mp hei
        obtain ⟨b,_,rfl⟩ := mem_image.mp hej
        exact h a b (fun he => hne (congrArg f he))
      exact lt_of_le_of_lt (Nat.pow_le_pow_left
        (card.symm.trans_le cl.card_le_cliqueNum) k) hc
    · have ind : G.IsIndepSet S := by
        intro i hei j hej hne
        obtain ⟨a,_,rfl⟩ := mem_image.mp hei
        obtain ⟨b,_,rfl⟩ := mem_image.mp hej
        exact h a b (fun he => hne (congrArg f he))
      exact lt_of_le_of_lt (Nat.pow_le_pow_left
        (card.symm.trans_le ind.card_le_indepNum) k) hi

end Six
