module
public import Six.Tree
public import Six.Fill

@[expose] public section
namespace Six
open Finset
variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]

structure MaskLift (f : Rank Ω) (P C : Pattern Ω) (n : ℕ) (Z T : Node Ω) : Prop where
  sub : Z ⊆ T
  good : Good f C (1 / ((n^20 : ℕ) : ℝ)^2) T
  gain : f.cond T Z ≤ 3 / (n:ℝ)^12 * Fintype.card Ω
  added : ((T \ Z).card : ℝ) ≤ 3 / (n:ℝ)^10 * Fintype.card Ω
  keeps : ∀ u ∈ P, u ⊆ T ↔ u ⊆ Z

structure MaskUpdate (f : Rank Ω) (P C masks : Pattern Ω) (n c : ℕ) where
  fresh : Pattern Ω
  slots : Pattern Ω
  ctrl : Node Ω → Node Ω → Pattern Ω
  star : Node Ω → Node Ω
  omitMask : Node Ω → Node Ω → Node Ω
  count : fresh.card ≤ (n^20)^2
  slots_sub : slots ⊆ C
  slots_count : slots.card ≤ 2*n^8
  ctrl_sub : ∀ Z ∈ masks, ∀ u ∈ P, ¬ u ⊆ Z → ctrl Z u ⊆ kids C u ∩ slots
  ctrl_count : ∀ Z ∈ masks, ∀ u ∈ P, ¬ u ⊆ Z → (ctrl Z u).card = c
  fresh_good : ∀ T ∈ fresh, Good f C (1 / ((n^20 : ℕ) : ℝ)^2) T
  star_mem : ∀ Z ∈ masks, star Z ∈ fresh
  star_lift : ∀ Z ∈ masks, MaskLift f P C n Z (star Z)
  star_all : ∀ Z ∈ masks, ∀ v ∈ slots, v ⊆ star Z
  omit_mem : ∀ Z ∈ masks, ∀ v ∈ slots, omitMask Z v ∈ fresh
  omit_lift : ∀ Z ∈ masks, ∀ v ∈ slots, MaskLift f P C n Z (omitMask Z v)
  omit_other : ∀ Z ∈ masks, ∀ v ∈ slots, ∀ w ∈ slots, w ≠ v → w ⊆ omitMask Z v
  omit_self : ∀ Z ∈ masks, ∀ u ∈ P, ¬ u ⊆ Z → ∀ v ∈ ctrl Z u, ¬ v ⊆ omitMask Z v

end Six

