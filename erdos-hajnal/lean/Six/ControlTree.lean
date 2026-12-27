module

public import Six.Control
public import Six.Fill

/-!
The uniform numerical budget gives a decoder at every layer. For a subsequent
mask argument, the selected omissions form a subfamily of any ambient set that
already contains the candidate masks.
-/

@[expose] public section
namespace Six

open Finset
variable {Ω : Type} [DecidableEq Ω]

namespace Control

variable {P C : Pattern Ω} {n : ℕ}

theorem selected_subset (a : Control P C n) (x : ↥P → Finset (Fin n))
    {M : Pattern Ω} (hM : ∀ u ∈ a.active, ∀ i, a.omitMask u i ∈ M) :
    a.selected x ⊆ M := by
  intro Z hZ
  obtain ⟨u,hu,i,_,rfl⟩ := (a.mem_selected _ _).mp hZ
  exact hM u hu i

theorem Works.choose_masks {labels : Finset (Pattern Ω)}
    {dec : Node Ω → Pattern Ω → Pattern Ω} (hw : Works P C labels n dec)
    {L : Pattern Ω} (hL : L ∈ labels) (a : Control P C n) {M : Pattern Ω}
    (hM : ∀ u ∈ a.active, ∀ i, a.omitMask u i ∈ M) :
    ∃ Z ⊆ M, ∀ u ∈ a.active, dec u.val
      (kids (kids C u.val) (a.base.filter fun i => ∀ A ∈ Z, i ∈ A)) = L := by
  obtain ⟨x,hx⟩ := hw L hL a
  exact ⟨a.selected x, a.selected_subset x hM, hx⟩

/-- A convenient polynomial bound for the budget when the number of control
positions is smaller than the number of leaves. -/
theorem budget_le {D c : ℕ} (hc : c ≤ D) (L : ℕ) :
    budget D c L ≤ 12 * (D + 1)^3 * (L + 1) := by
  unfold budget
  calc
    _ ≤ 4 * L * (D + 1) + (L + (D + (D + (D * (2*D) * D + D * (2*D) * D)))) := by
      have ht := Nat.mul_le_mul_right D (Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 hc))
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add ht ht) _) _) _) _
    _ ≤ _ := by
      have h : 4 * L * (D + 1) + (L + (D + (D + (D * (2*D) * D + D * (2*D) * D)))) +
          (12*D^3*L + 8*D^3 + 36*D^2*L + 36*D^2 + 32*D*L + 34*D + 7*L + 12)
          = 12 * (D + 1)^3 * (L + 1) := by ring
      exact Nat.le.intro h

end Control

/-- The decoder for the whole tree can be fixed before the masks are generated. -/
theorem Tree.exists_control_decoder [Fintype Ω] {d R : ℕ} (T : Tree Ω d R)
    (labels : Finset (Pattern Ω)) {D c : ℕ} (hΩ : Fintype.card Ω ≤ D)
    (hL : labels.Nonempty) (hbig : Control.budget D c labels.card < 2 ^ c) :
    ∃ dec : Decoder Ω, ∀ j < R, Control.Works (T.layer j) (T.layer (j+1))
      labels (2*c) (dec j) := by
  have h (j : ℕ) : ∃ dec : Node Ω → Pattern Ω → Pattern Ω,
      j < R → Control.Works (T.layer j) (T.layer (j+1)) labels (2*c) dec := by
    by_cases hj : j < R
    · have hP : (T.layer j).card ≤ D := by
        have hLayer := T.layers j hj.le
        have hcount := hLayer.size
        rw [hLayer.count]
        exact (Nat.le_mul_of_pos_right _ hLayer.pos).trans (hcount.symm.trans_le hΩ)
      obtain ⟨dec,hw⟩ := Six.exists_control_decoder (T.layer j) (T.layer (j+1))
        labels hΩ hP hL hbig
      exact ⟨dec, fun _ => hw⟩
    · exact ⟨fun _ _ => ∅,fun h' => (hj h').elim⟩
  exact ⟨fun j => Classical.choose (h j), fun j => Classical.choose_spec (h j)⟩

end Six
