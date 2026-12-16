module

public import LPTLCT.Upper.Rail.Selection

@[expose] public section

section

/-! # Sparse connected selection with vertex tests

A selected set from the recursive lemma is enlarged by a sample. We take
only the component of a fixed root. Every connected certificate through
that root succeeds when its at most `J` missing vertices are sampled. -/

namespace LargeTransversals.Upper.Rail.Choice

open Finset

variable {α V U : Type} [DecidableEq α] [Fintype V] [DecidableEq V]
  [Fintype U] {r : α → α → Prop} {A T : Finset α} {x : α} {K j b : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem Pick.coverage (pick : Pick r A {x} K j T) (bpos : 0 < b)
    (covered : Finset α → Finset V)
    (charge : ∀ v, ∃ c ∈ A, ∀ B : Finset α, c ∈ B → v ∈ covered B)
    (v : V) :
    b ^ A.card ≤ b ^ j * mass b A (fun X => v ∈ covered (comp r (T ∪ X) x)) := by
  obtain ⟨c,hc,hit⟩ := charge v
  obtain ⟨D,da,cd,conn,⟨y,hy,yd⟩,cost⟩ := pick.reach c hc
  have xd : x ∈ D := mem_singleton.mp hy ▸ yd
  refine forced_lower bpos (sdiff_subset.trans da) cost ?_
  intro X _ dx
  have all : D ⊆ T ∪ X := by
    intro z hz
    by_cases zt : z ∈ T
    · exact mem_union_left _ zt
    exact mem_union_right _ (dx (mem_sdiff.mpr ⟨hz,zt⟩))
  exact hit _ (conn.into_comp all xd cd)

private theorem component_count {C X : Finset α} :
    (C ∩ comp r (T ∪ X) x).card ≤ (C ∩ T).card + (C ∩ X).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨zc,zm⟩ := mem_inter.mp hz
  rcases mem_union.mp (comp_subset zm) with zt | zx
  · exact mem_union_left _ (mem_inter.mpr ⟨zc,zt⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨zc,zx⟩)

/-- Sparse connected selection for a graph of items and an arbitrary
family of tests, provided each test is a small clique. -/
theorem Linked.sparse (conn : Linked r A) (sym : ∀ ⦃x y⦄, r x y → r y x)
    (J t : ℕ) (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t)
    (positive : 0 < Fintype.card V)
    (size : A.card ≤ t ^ (J ^ 2)) (tests : Fintype.card U ≤ t ^ (J ^ 2))
    (covered : Finset α → Finset V)
    (charge : ∀ v, ∃ c ∈ A, ∀ B : Finset α, c ∈ B → v ∈ covered B)
    (pool : U → Finset α)
    (sub : ∀ u, pool u ⊆ A)
    (bounded : ∀ u, (pool u).card ≤ 2 * t ^ (2 * J))
    (clique : ∀ u, ∀ c ∈ pool u, ∀ d ∈ pool u, c ≠ d → r c d) :
    ∃ B ⊆ A, Linked r B ∧ Fintype.card V ≤ 2 * t ^ (8 * J) * (covered B).card ∧
      ∀ u, 2 * (pool u ∩ B).card ≤ t ^ (2 * J) / t ^ 4 := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp positive
  obtain ⟨x,hx,_⟩ := charge v
  have pos : 0 < t := by omega
  have power : A.card ≤ (t ^ J) ^ J := by rw [← pow_mul,← sq]; exact size
  obtain ⟨T,pick⟩ := conn.pick sym (singleton_subset_iff.mpr hx)
    (singleton_nonempty x) (pow_pos pos _) power
  let overload (u : U) (X : Finset α) := quota J t ≤ (pool u ∩ X).card
  have rare : 2 * (t ^ 8) ^ J * mass (t ^ 8) A (fun X => ∃ u, overload u X)
      ≤ (t ^ 8) ^ A.card := by
    exact combine_rare overload (pow_pos pos _) (fun u =>
      sampled_tail hJ ht (sub u) (bounded u)) (union_scale hJ ht tests)
  obtain ⟨X,xa,ok,score⟩ := mass_clean_cover (pow_pos pos 8) positive
    (fun X => covered (comp r (T ∪ X) x)) (fun X => ∃ u, overload u X)
    (pick.coverage (pow_pos pos _) covered charge) rare
  refine ⟨comp r (T ∪ X) x,comp_subset.trans (union_subset pick.sub xa),
    comp_linked _ _ _,?_,?_⟩
  · rw [pow_mul]
    exact score
  intro u
  have safe : (pool u ∩ X).card ≤ quota J t := le_of_not_ge fun h => ok ⟨u,h⟩
  have base := pick.clique (pool u) (clique u)
  exact (Nat.mul_le_mul_left _ (component_count.trans (Nat.add_le_add base safe))).trans
    (terminal_budget hJ ht)

end LargeTransversals.Upper.Rail.Choice

end

section

/-! # Selecting sparse transitions in a cyclic order of blocks

A directed edge is indexed by its initial block `v`. Its endpoints are pieces
`piece v` and `piece (σ v)`. This convention distinguishes parallel edges and
retains loops. The test vertices may belong to an entirely different type. -/

namespace LargeTransversals.Upper.Rail

open Finset

open Choice

variable {V I U : Type} [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype U]

/-- R1. Thin the cyclic transitions to a connected balanced subsystem.
The bound on terminal neighbours holds simultaneously at every test vertex. -/
theorem sparsify (σ : Equiv.Perm V) (piece : V → I)
    (nb : U → Finset V) (label : U → I) (J t : ℕ)
    (hJ : 32 ≤ J) (ht : 16 + J ^ 2 ≤ t) (hpos : 0 < Fintype.card V)
    (size : Fintype.card V ≤ t ^ (J ^ 2)) (sizeU : Fintype.card U ≤ t ^ (J ^ 2))
    (tour : ∀ x y : V, ∃ n : ℕ, (σ ^ n) x = y)
    (hd : ∀ u, (nb u).card ≤ t ^ (2 * J))
    (hsame : ∀ u, ∀ v ∈ nb u, piece v = label u) :
    ∃ E, Selected σ piece nb J t E := by
  obtain ⟨A,h⟩ := (tour_even σ piece).decompose
  have conn := h.linked (tour_united piece tour)
  let covered : Finset (Finset V) → Finset V := fun B =>
    univ.filter fun v => ∃ w ∈ B.biUnion id, piece w = piece v
  have charge : ∀ v, ∃ C ∈ A, ∀ B : Finset (Finset V), C ∈ B → v ∈ covered B := by
    intro v
    have hit : v ∈ A.biUnion id := h.total.symm ▸ mem_univ _
    obtain ⟨C,hc,hv⟩ := mem_biUnion.mp hit
    exact ⟨C,hc,fun B cb => mem_filter.mpr
      ⟨mem_univ _,v,mem_biUnion.mpr ⟨C,cb,hv⟩,rfl⟩⟩
  have cap : A.card ≤ t ^ (J ^ 2) := h.card_le.trans (card_univ.le.trans size)
  obtain ⟨B,ba,linked,score,control⟩ := conn.sparse (touch_symm piece) J t hJ ht
    hpos cap sizeU covered charge (fun u => candidates σ A (nb u))
    (fun _ => candidates_subset)
    (fun u => (h.candidates_card σ (nb u)).trans (Nat.mul_le_mul_left _ (hd u)))
    (fun u => h.candidate_clique (hsame u))
  refine ⟨B.biUnion id,?_,h.even ba,h.united ba linked,score,?_⟩
  · have pos : 0 < (covered B).card := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,mul_zero] at score
      exact Nat.not_le.mpr hpos score
    obtain ⟨v,hv⟩ := card_pos.mp pos
    obtain ⟨_,w,hw,_⟩ := mem_filter.mp hv
    exact ⟨w,hw⟩
  intro u
  exact (h.terminals (hsame u) ba).trans (control u)

end LargeTransversals.Upper.Rail

end
