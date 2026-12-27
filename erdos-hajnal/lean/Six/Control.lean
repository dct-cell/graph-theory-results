module

public import Six.ControlDefs
public import Six.Decoder
public import Mathlib.Data.Fintype.EquivFin

/-!
# Simultaneous control of a layer

Only finite masks and designated children enter the count of descriptions.
Labels and entropy witnesses can be chosen later. The decoder is common to
all admissible control data, including the case of no active parent.
-/

@[expose] public section
namespace Six

open Finset
noncomputable section

variable {Ω : Type} [DecidableEq Ω] {P C : Pattern Ω} {n : ℕ}

namespace Control

theorem mem_selected (a : Control P C n) (x : ↥P → Finset (Fin n)) (Z : Node Ω) :
    Z ∈ a.selected x ↔ ∃ u ∈ a.active, ∃ i ∈ x u, a.omitMask u i = Z := by
  simp only [selected, mem_biUnion, mem_image]

theorem mem_meet (a : Control P C n) (x : ↥P → Finset (Fin n)) (i : Ω) :
    i ∈ a.meet x ↔ i ∈ a.base ∧ ∀ Z ∈ a.selected x, i ∈ Z :=
  mem_filter

theorem meet_subset_base (a : Control P C n) (x : ↥P → Finset (Fin n)) :
    a.meet x ⊆ a.base :=
  filter_subset _ _

theorem meet_subset_mask (a : Control P C n) (x : ↥P → Finset (Fin n))
    {Z : Node Ω} (hZ : Z ∈ a.selected x) : a.meet x ⊆ Z :=
  fun _ hi => ((a.mem_meet _ _).mp hi).2 Z hZ

/-- Nothing else in the layer can conceal which local choices were made. -/
theorem child_subset_iff (a : Control P C n) (x : ↥P → Finset (Fin n))
    {u : ↥P} (hu : u ∈ a.active) (i : Fin n) :
    a.child u i ⊆ a.meet x ↔ i ∉ x u := by
  constructor
  · intro h hi
    have hz : a.omitMask u i ∈ a.selected x :=
      (a.mem_selected _ _).mpr ⟨u,hu,i,hi,rfl⟩
    exact a.missing u hu i (h.trans (a.meet_subset_mask x hz))
  · intro hi j hj
    apply (a.mem_meet _ _).mpr
    refine ⟨a.in_base u hu i hj, ?_⟩
    intro Z hZ
    obtain ⟨v,hv,k,hk,rfl⟩ := (a.mem_selected _ _).mp hZ
    have hne : (u,i) ≠ (v,k) := by
      intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hi hk
    exact a.other u hu i v hv k hne hj

theorem child_mem_iff (a : Control P C n) (x : ↥P → Finset (Fin n))
    {u : ↥P} (hu : u ∈ a.active) (i : Fin n) :
    a.child u i ∈ kids (kids C u.val) (a.meet x) ↔ i ∉ x u := by
  rw [kids, mem_filter, and_iff_right (a.child_mem u hu i)]
  exact a.child_subset_iff x hu i

theorem recover (a : Control P C n) (x y : ↥P → Finset (Fin n))
    {u : ↥P} (hu : u ∈ a.active)
    (he : kids (kids C u.val) (a.meet x) = kids (kids C u.val) (a.meet y)) :
    x u = y u := by
  apply Finset.ext
  intro i
  apply not_iff_not.mp
  rw [← a.child_mem_iff x hu, ← a.child_mem_iff y hu, he]

/-- The two coordinates of a local choice are the batch and the choice within
that batch. All subsets of the 2c control positions are available. -/
def bits (c : ℕ) : Fin (2 ^ c) × Fin (2 ^ c) ≃ Finset (Fin (2*c)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin,
      two_mul, pow_add])

def scene {c : ℕ} (a : Control P C (2*c)) {labels : Finset (Pattern Ω)}
    (L : ↥labels) : DecoderScene (↥P) (Node Ω) (↥labels) (Fin (2^c)) (Fin (2^c)) where
  active := a.active
  target := L
  pattern x u := kids (kids C u.val) (a.meet (fun v => bits c (x v)))

theorem scene_recovers {c : ℕ} (a : Control P C (2*c)) {labels : Finset (Pattern Ω)}
    (L : ↥labels) : (a.scene L).Recoverable := by
  intro u hu x y he
  exact (bits c).injective
    (a.recover (fun v => bits c (x v)) (fun v => bits c (y v)) hu he)

abbrev Encoding (Ω : Type) (P : Pattern Ω) (n : ℕ) :=
  Node Ω × Finset ↥P × (↥P → Fin n → Node Ω) × (↥P → Fin n → Node Ω)

def data (a : Control P C n) : Encoding Ω P n :=
  (a.base, a.active, a.omitMask, a.child)

theorem data_injective :
    Function.Injective (data (P := P) (C := C) (n := n)) := by
  intro a b h
  cases a
  cases b
  simp only [data, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

variable [Fintype Ω]

instance : Fintype (Control P C n) :=
  Fintype.ofInjective data data_injective

theorem card_le {D : ℕ} (hΩ : Fintype.card Ω ≤ D) (hP : P.card ≤ D) :
    Fintype.card (Control P C n) ≤ 2 ^ (D + (D + (D * n * D + D * n * D))) := by
  refine (Fintype.card_le_of_injective data data_injective).trans ?_
  simp only [Encoding, Node, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_coe, ← Nat.pow_mul, ← Nat.pow_add]
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right n hΩ) hP
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add hΩ
    (Nat.add_le_add hP (Nat.add_le_add hh hh)))

theorem scene_count {labels : Finset (Pattern Ω)} {D c : ℕ}
    (hΩ : Fintype.card Ω ≤ D) (hP : P.card ≤ D)
    (hbig : budget D c labels.card < 2 ^ c) :
    Fintype.card (↥labels × Control P C (2*c)) < 2 ^ (2 ^ c) := by
  rw [Fintype.card_prod, Fintype.card_coe]
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := labels.card)))
    (card_le hΩ hP)) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt (Nat.le_add_left ..) hbig)

end Control

/-- One decoder works for every target and every system of genuine omissions
at this layer. A bound for the number of children is unnecessary. -/
theorem exists_control_decoder [Fintype Ω] (P C : Pattern Ω) (labels : Finset (Pattern Ω))
    {D c : ℕ} (hΩ : Fintype.card Ω ≤ D) (hP : P.card ≤ D) (hL : labels.Nonempty)
    (hbig : Control.budget D c labels.card < 2 ^ c) :
    ∃ dec, Control.Works P C labels (2*c) dec := by
  let : Nonempty ↥labels := by
    obtain ⟨L,hL⟩ := hL
    exact ⟨L,hL⟩
  let scenes (s : ↥labels × Control P C (2*c)) := s.2.scene s.1
  have hc : 4 * Fintype.card (↥labels) * (Fintype.card (↥P) + 1) <
      Fintype.card (Fin (2 ^ c)) := by
    rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_fin]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hP 1)).trans
      (Nat.le_add_right ..)) hbig
  have hb : Fintype.card (↥labels × Control P C (2*c)) <
      2 ^ Fintype.card (Fin (2 ^ c)) := by
    rw [Fintype.card_fin]
    exact Control.scene_count hΩ hP hbig
  obtain ⟨d,hd⟩ := exists_decoder scenes (fun s => s.2.scene_recovers s.1) hc hb
  let dec (u : Node Ω) (t : Pattern Ω) : Pattern Ω :=
    if hu : u ∈ P then (d ⟨u,hu⟩ t).val else ∅
  refine ⟨dec, ?_⟩
  intro L hl a
  obtain ⟨x,hx⟩ := hd (⟨L,hl⟩,a)
  refine ⟨fun u => Control.bits c (x u), ?_⟩
  intro u hu
  have h := congrArg Subtype.val (hx u hu)
  dsimp only [scenes, Control.scene] at h
  simpa [dec, u.property] using h

end
end Six
