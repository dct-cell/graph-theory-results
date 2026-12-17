module

public import LPTLCT.Upper.Sampling.Bank
public import LPTLCT.Upper.Sampling.Spread
public import LPTLCT.Upper.Parallel.Anchor

@[expose] public section

noncomputable section

/-!
# Sampling a bank of menus in a fixed panel

There are two terms in the weighted test. First take the low quantile
of each gate's row costs. One sample hits all these quantiles in large
groups. Then choose a usable anchor inside each group against the point
costs. The tests need not be independent.
-/

namespace LargeTransversals.Upper.Poly
open Finset Search
open scoped Classical

variable {m k j N Δ r b : ℕ} {U Y : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}
  {P : ℕ → Finset (Fin m)}

/-- A state used in one application of the weighted selection lemma. -/
structure Slate (m : ℕ) where
  sample : Finset (Fin m)
  supply : ℕ → Finset ℕ
  anchor : ℕ → ℕ

namespace Slate

def locations (pos : Fin m ↪ ℕ) (P : ℕ → Finset (Fin m)) (y : ℕ) :=
  (P y).image pos

def draw (B : TableBook k r b U rank loJ hiJ) (N : ℕ) (s : Slate m) (y : ℕ) :=
  B.draw N (s.supply y) (s.anchor y)

structure Ok (B : TableBook k r b U rank loJ hiJ) (A : Panel j)
    (pos : Fin m ↪ ℕ) (Y : Finset ℕ) (P : ℕ → Finset (Fin m)) (N : ℕ)
    (f : Fin m → ℝ) (s : Slate m) : Prop where
  source : ∀ y ∈ Y, s.supply y ⊆ locations pos P y
  chosen : ∀ y ∈ Y, s.supply y ⊆ s.sample.image pos
  card : ∀ y ∈ Y, (s.supply y).card = logK k ^ 740
  same : ∀ y ∈ Y, ∀ i ∈ s.supply y, ∀ l ∈ s.supply y, A.group i = A.group l
  good : ∀ y ∈ Y, s.anchor y ∈ B.good (s.supply y)
  support : ∀ y ∈ Y, s.anchor y ∈ locations pos P y
  valid : ∀ y ∈ Y, (s.draw B N y).Valid A N
  cost : (∑ i ∈ s.sample, f i) * m * k ≤ (∑ i, f i) * Y.card *
      (k : ℝ)^(0.65 * η (slack k))

theorem pull (pos : Fin m ↪ ℕ) (A : Finset (Fin m)) (Q : Finset ℕ)
    (sub : Q ⊆ A.image pos) :
    ∃ B ⊆ A, B.card = Q.card ∧ B.image pos = Q := by
  let B := A.filter fun i => pos i ∈ Q
  have eq : B.image pos = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hx)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  exact ⟨B,filter_subset _ _,(card_image_of_injective B pos.injective).symm.trans
    (congrArg card eq),eq⟩

theorem cheap_rows (pos : Fin m ↪ ℕ) (digits : 10 ≤ logK k)
    (u : ℕ → ℕ → ℝ) (hu : ∀ y ∈ Y, ∀ v ∈ locations pos P y, 0 ≤ u y v)
    (positive : 0 < Δ) (deg : ∀ y ∈ Y, (P y).card = Δ) :
    ∃ Q : ℕ → Finset (Fin m), (∀ y ∈ Y, Q y ⊆ P y) ∧
      (∀ y ∈ Y, Δ / (2*logK k^8) ≤ (Q y).card) ∧
      ∀ y ∈ Y, ∀ v ∈ (Q y).image pos, u y v ≤
        (1+Atlas.tol k) * ((∑ i ∈ locations pos P y, u y i) / ((locations pos P y).card:ℝ)) := by
  have localChoice : ∀ y ∈ Y, ∃ B ⊆ P y, Δ/(2*logK k^8) ≤ B.card ∧
      ∀ v ∈ B.image pos, u y v ≤
        (1+Atlas.tol k) * ((∑ i ∈ locations pos P y, u y i) / ((locations pos P y).card:ℝ)) := by
    intro y hy
    have size : (locations pos P y).card = Δ :=
      (card_image_of_injective _ pos.injective).trans (deg _ hy)
    obtain ⟨Q,sub,many,low⟩ := quantile digits (card_pos.mp (positive.trans_eq size.symm))
      (u y) (hu y hy)
    obtain ⟨B,inside,eq,rep⟩ := pull pos (P y) Q sub
    exact ⟨B,inside,eq.symm ▸ (size ▸ many),by rwa [rep]⟩
  choose! Q sub many low using localChoice
  exact ⟨Q,sub,many,low⟩

theorem oracle (A : Panel j) (pos : Fin m ↪ ℕ)
    (B : Book k (univ.image pos) rank loJ hiJ)
    (reg : Regular k) (scl : Cube.Sampling.Scale (slack k) k)
    (ord : ParentOrder k (univ.image pos) rank loJ hiJ)
    (data : Cube.Sampling.Data (slack k) k Δ Y P (A.group ∘ pos))
    (depth : j ≤ logK k) (digits : 10 ≤ logK k) (bound : ∀ p ∈ univ.image pos, hiJ p ≤ N)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    DrawOracle k Y N (locations pos P) (draw B N) (Ok B A pos Y P N f) := by
  intro u t hu ht
  obtain ⟨Q,sub,many,low⟩ := cheap_rows pos digits u hu
    (Spread.degree reg scl data).1 data.degree
  obtain ⟨W⟩ := Spread.cover reg scl data Q many f hf
  let S := fun y => (W.options y).image pos
  have ss (y : ℕ) : S y ⊆ univ.image pos := image_subset_image (subset_univ _)
  have inside (y : ℕ) (hy : y ∈ Y) : S y ⊆ (Q y).image pos :=
    image_subset_image (W.source y hy)
  have eq (y : ℕ) (hy : y ∈ Y) : (S y).card = logK k ^ 740 :=
    (card_image_of_injective _ pos.injective).trans (W.card y hy)
  have same (y : ℕ) (hy : y ∈ Y) :
      ∀ i ∈ S y, ∀ l ∈ S y, A.group i = A.group l := by
    intro i hi l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
    exact W.same y hy _ hx _ hz
  choose! p good valid load using fun y hy => B.weightedAnchor A ord (eq y hy) (ss y)
    (same y hy) depth digits bound (t y) (ht y hy)
  have anchors (y : ℕ) (hy : y ∈ Y) : p y ∈ (Q y).image pos := by
    have sample : Sample k (univ.image pos) (S y) :=
      ⟨ss y,by rw [eq y hy]; omega,by rw [eq y hy]; omega⟩
    exact inside y hy (B.sub sample (good y hy))
  refine ⟨⟨W.sample,S,p⟩,⟨?_,?_,eq,same,good,?_,valid,W.cost⟩,?_⟩
  · exact fun y hy => (inside y hy).trans (image_subset_image (sub y hy))
  · exact fun y hy => image_subset_image (W.chosen y hy)
  · exact fun y hy => image_subset_image (sub y hy) (anchors y hy)
  · exact fun y hy => ⟨low y hy _ (anchors y hy),load y hy⟩

end Slate

end LargeTransversals.Upper.Poly

end
