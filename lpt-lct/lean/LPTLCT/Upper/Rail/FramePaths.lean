module

public import LPTLCT.Upper.Conditioning
public import LPTLCT.Upper.Rail.EulerianLayout
public import LPTLCT.Upper.Rail.SparseChoice
public import Mathlib.Data.Finset.Sort

@[expose] public section

section

/-!
# Disjoint paths in an expanding piece

The degree and cut inequalities give the connection laws. Their forbidden
marks and vertex loads are small enough to apply the finite local lemma.
-/

namespace LargeTransversals.Upper.LocalLemma

open Finset

/-- Simultaneous paths with private, nonempty interiors off the terminals.
The terminals may occur twice, with repetitions counted across both ends. -/
theorem paths {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {d L t : ℕ} (hL : 0 < L) (ht : 128 ≤ t) (hd : t^4 ≤ d)
    (hN : Fintype.card V ≤ 2^L)
    (htime : 4 * (16*L)^2 * (2*(L+3)+2) ≤ t)
    (degLo : ∀ v, d ≤ 8 * G.degree v) (degHi : ∀ v, G.degree v ≤ d)
    (cut : ∀ A : Finset V, d * min A.card Aᶜ.card ≤
      16 * L * ∑ v ∈ A, (G.neighborFinset v ∩ Aᶜ).card)
    (hS : ∀ v, (G.neighborFinset v ∩ S).card ≤ d / t^4 + 1) :
    Routable G S I :=
  routable_of_routes ht (fun a b =>
    Mix.routes G S a b hL ht hd hN htime degLo degHi cut hS)

end LargeTransversals.Upper.LocalLemma

end

section

/-!
# Expanding selected transitions into physical cuts

Read a subset of one rail in cyclic order. Each transition uses the cuts
after its initial retained block through the cut before its final retained
block. The convention also works when a single block is retained.
-/

namespace LargeTransversals.Upper.Rail.FrameArc

open Finset

variable {n : ℕ} (R : Finset (Fin n))

/-- Ordinal among retained blocks. -/
noncomputable def rank : R ≃ Fin R.card := (R.orderIsoOfFin rfl).symm.toEquiv

/-- Cyclic successor, including the possible wrap. -/
noncomputable def nextBlock : Equiv.Perm R := rotation (rank R)

theorem orbit (x y : R) : ∃ k : ℕ, (nextBlock R ^ k) x = y :=
  rotation_orbit (rank R) x y

theorem rank_lt (x y : R) :
    x.val.val < y.val.val ↔ (rank R x).val < (rank R y).val :=
  (R.orderIsoOfFin rfl).symm.lt_iff_lt.symm

/-- Physical cuts in a transition, including both the cut after the first
block and the cut before the next block. -/
def Arc (v : R) (j : ℕ) : Prop :=
  if v.val.val < (nextBlock R v).val.val then
    v.val.val < j ∧ j ≤ (nextBlock R v).val.val
  else
    v.val.val < j ∨ j ≤ (nextBlock R v).val.val

theorem at_right (v : R) : Arc R v (v.val.val + 1) := by
  unfold Arc
  split <;> omega

theorem at_left (v : R) : Arc R v (nextBlock R v).val.val := by
  unfold Arc
  split <;> omega

theorem only_left (v x : R) (h : Arc R v x.val.val) : x = nextBlock R v := by
  have step : (rank R (nextBlock R v)).val = (rank R v).val + 1 ∨
      ((rank R v).val + 1 = R.card ∧ (rank R (nextBlock R v)).val = 0) :=
    rotation_step (rank R) v
  have h₁ := rank_lt R v x
  have h₂ := rank_lt R (nextBlock R v) x
  have h₃ := rank_lt R v (nextBlock R v)
  by_contra hn
  have hne : (rank R x).val ≠ (rank R (nextBlock R v)).val :=
    fun e => hn ((rank R).injective (Fin.ext e))
  unfold Arc at h
  split at h <;> omega

theorem only_right (v x : R) (h : Arc R v (x.val.val + 1)) : x = v := by
  have step : (rank R (nextBlock R v)).val = (rank R v).val + 1 ∨
      ((rank R v).val + 1 = R.card ∧ (rank R (nextBlock R v)).val = 0) :=
    rotation_step (rank R) v
  have h₁ := rank_lt R x v
  have h₂ := rank_lt R x (nextBlock R v)
  have h₃ := rank_lt R v (nextBlock R v)
  by_contra hn
  have hne : (rank R x).val ≠ (rank R v).val :=
    fun e => hn ((rank R).injective (Fin.ext e))
  unfold Arc at h
  split at h <;> omega

/-- The union of the cut intervals selected by `E`. -/
def Mask (E : Finset R) (j : ℕ) : Prop := ∃ v ∈ E, Arc R v j

variable (E : Finset R)

theorem wrap : Mask R E 0 ↔ Mask R E n := by
  unfold Mask
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  unfold Arc
  split <;> omega

theorem mask_right (x : R) : Mask R E (x.val.val + 1) ↔ x ∈ E := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact (only_right R v x h).symm ▸ hv
  · exact fun h => ⟨x, h, at_right R x⟩

theorem mask_left (x : R) : Mask R E x.val.val ↔ (nextBlock R).symm x ∈ E := by
  constructor
  · rintro ⟨v, hv, h⟩
    rw [only_left R v x h, Equiv.symm_apply_apply]
    exact hv
  · intro h
    refine ⟨_, h, ?_⟩
    simpa only [Equiv.apply_symm_apply] using at_left R ((nextBlock R).symm x)

theorem skip (x : Fin n) (hx : x ∉ R) : Mask R E x.val ↔ Mask R E (x.val + 1) := by
  have hn (v : R) : x.val ≠ v.val.val := fun h => hx ((Fin.ext h : x = v.val).symm ▸ v.property)
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  have h₁ := hn v
  have h₂ := hn (nextBlock R v)
  unfold Arc
  split <;> omega

private theorem interval (u : ℕ → Prop) {l r : ℕ} (h : l ≤ r)
    (step : ∀ j, l ≤ j → j < r → (u j ↔ u (j+1))) : u l ↔ u r := by
  induction r, h using Nat.le_induction with
  | base => rfl
  | succ r h ih =>
    exact (ih (fun j h₁ h₂ => step j h₁ (by omega))).trans (step r h (by omega))

/-- A colouring unchanged through skipped blocks is constant from the
right port of one retained block to the left port of its successor. -/
theorem propagate (u : ℕ → Prop) (seam : u 0 ↔ u n)
    (step : ∀ i : Fin n, i ∉ R → (u i.val ↔ u (i.val+1))) (v : R) :
    u (v.val.val+1) ↔ u (nextBlock R v).val.val := by
  have go (j : ℕ) (hj : j < n) (ha : Arc R v j) (hne : j ≠ (nextBlock R v).val.val) :
      u j ↔ u (j+1) := by
    apply step ⟨j, hj⟩
    intro hr
    have he := only_left R v ⟨⟨j, hj⟩, hr⟩ ha
    exact hne (congrArg (fun x : R => x.val.val) he)
  by_cases hv : v.val.val < (nextBlock R v).val.val
  · apply interval u hv
    intro j h₁ h₂
    exact go j (by omega) (by rw [Arc, ite_eq_left hv]; omega) (by omega)
  · have high : u (v.val.val+1) ↔ u n := by
      apply interval u v.val.isLt
      intro j h₁ h₂
      exact go j h₂ (by rw [Arc, ite_eq_right hv]; omega) (by omega)
    have low : u 0 ↔ u (nextBlock R v).val.val := by
      apply interval u (Nat.zero_le _)
      intro j _ h₂
      exact go j (by omega) (by rw [Arc, ite_eq_right hv]; omega) (by omega)
    exact high.trans (seam.symm.trans low)

end LargeTransversals.Upper.Rail.FrameArc

end

section

/-!
# First-rail representatives of the expanding pieces

A piece has at most eight times as many second-rail blocks as first-rail
blocks, by counting the edges from its second rail. Thus reading only the
first rail costs a factor at most nine in the number of blocks.
-/

namespace LargeTransversals.Upper.Rail.FrameData

open Finset Sparse
open scoped Classical
noncomputable section

variable {n d L : ℕ} {p : Position n d → Position n d} (q : Pieces p L)

/-- First-rail ordinals in a given piece. -/
def keys (X : Finset (Block n)) : Finset (Fin n) := univ.filter fun i => (false, i) ∈ X

@[simp] theorem mem_keys {X : Finset (Block n)} {i : Fin n} :
    i ∈ keys X ↔ (false, i) ∈ X := by
  simp [keys]

/-- All retained first-rail ordinals, in their original order. -/
def base : Finset (Fin n) := q.parts.biUnion keys

theorem mem_base {i : Fin n} : i ∈ base q ↔ ∃ X ∈ q.parts, (false, i) ∈ X := by
  simp [base]

private theorem keys_mass (flip : ∀ x, x.1.1 ≠ (p x).1.1) (hd : 0 < d)
    {X : Finset (Block n)} (hX : X ∈ q.parts) : X.card ≤ 9 * (keys X).card := by
  let G := pieceGraph p X
  let A : Finset X := univ.filter fun x => x.val.1 = false
  have le : A.card ≤ (keys X).card := by
    refine card_le_card_of_injOn (fun x : X => x.val.2) ?_ ?_
    · intro x hx
      apply mem_keys.mpr
      rw [← (mem_filter.mp hx).2]
      exact x.property
    · intro x hx y hy eq
      exact Subtype.ext (Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) eq)
  have full (x : X) (hx : x ∈ Aᶜ) : G.neighborFinset x ∩ A = G.neighborFinset x := by
    apply inter_eq_left.mpr
    intro y hy
    have hxy := (G.mem_neighborFinset _ _).mp hy
    obtain ⟨i, hi⟩ := pieceGraph_edge hxy
    have h : x.val.1 ≠ y.val.1 := by
      rw [← hi]
      exact flip (x.val, i)
    have hx' : x.val.1 ≠ false := fun e => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, e⟩)
    have sem (s t : Bool) (h₁ : s ≠ false) (h₂ : s ≠ t) : t = false := by
      cases s <;> cases t <;> first | rfl | exact (h₁ rfl).elim | exact (h₂ rfl).elim
    exact mem_filter.mpr ⟨mem_univ _, sem _ _ hx' h⟩
  have comp : Aᶜ.card ≤ 8 * A.card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = ∑ _x ∈ Aᶜ, d := by simp
      _ ≤ ∑ x ∈ Aᶜ, 8 * (G.neighborFinset x ∩ A).card := by
        apply sum_le_sum
        intro x hx
        rw [full x hx, SimpleGraph.card_neighborFinset_eq_degree]
        exact q.minimum X hX x
      _ ≤ 8 * ∑ x, (G.neighborFinset x ∩ A).card := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      _ = 8 * ∑ y ∈ A, G.degree y := by rw [incidences]
      _ ≤ 8 * ∑ _y ∈ A, d := Nat.mul_le_mul_left _ (sum_le_sum fun y _ => q.maximum X hX y)
      _ = _ := by simp [mul_assoc]
  have total := card_compl_add_card A
  rw [Fintype.card_coe] at total
  omega

theorem base_mass (invol : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (hd : 0 < d) : n ≤ 9 * (base q).card := by
  have hflip (x) : x.1.1 ≠ (p x).1.1 := by
    simpa only [invol x] using flip (p x)
  have separate : (q.parts : Set (Finset (Block n))).PairwiseDisjoint keys := by
    intro X hx Y hy hne
    exact disjoint_left.mpr fun i hi hj =>
      disjoint_left.mp (q.disj hx hy hne) (mem_keys.mp hi) (mem_keys.mp hj)
  rw [base, card_biUnion separate, mul_sum]
  exact q.large.trans (sum_le_sum fun _ hX => keys_mass q hflip hd hX)

theorem base_le : (base q).card ≤ n := by
  simpa using card_le_univ (base q)

/-- Every block can be used as a test vertex. Blocks outside the retained
pieces get an empty label. -/
def label (u : Block n) : Finset (Block n) :=
  if h : ∃ X ∈ q.parts, u ∈ X then h.choose else ∅

theorem label_eq {X : Finset (Block n)} {u : Block n} (hX : X ∈ q.parts)
    (hu : u ∈ X) : label q u = X := by
  have h : ∃ Y ∈ q.parts, u ∈ Y := ⟨X, hX, hu⟩
  rw [label, dite_eq_left h]
  by_contra ne
  exact disjoint_left.mp (q.disj h.choose_spec.1 hX ne) h.choose_spec.2 hu

/-- The block of a retained ordinal. -/
def block (x : base q) : Block n := (false, x.val)

theorem block_inj : Function.Injective (block q) :=
  fun _ _ h => Subtype.ext (congrArg Prod.snd h)

/-- Piece label used to identify first-rail blocks in the cyclic system. -/
def piece (x : base q) : Finset (Block n) := label q (block q x)

theorem piece_spec (x : base q) : piece q x ∈ q.parts ∧ block q x ∈ piece q x := by
  obtain ⟨X, hX, hx⟩ := (mem_base q).mp x.property
  change block q x ∈ X at hx
  rw [piece, label_eq q hX hx]
  exact ⟨hX, hx⟩

theorem piece_iff {X : Finset (Block n)} (hX : X ∈ q.parts) (x : base q) :
    piece q x = X ↔ block q x ∈ X := by
  exact ⟨fun h => h ▸ (piece_spec q x).2, fun h => label_eq q hX h⟩

/-- The first-rail neighbours belonging to the test block's own piece. -/
def nearby (u : Block n) : Finset (base q) :=
  univ.filter fun x => piece q x = label q u ∧ (graph p).Adj u (block q x)

theorem nearby_bound (u : Block n) : (nearby q u).card ≤ d := by
  apply le_trans _ (max_degree p u)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (block q) ?_ (block_inj q).injOn
  intro x hx
  exact ((graph p).mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.2

theorem nearby_piece (u : Block n) (x : base q) (hx : x ∈ nearby q u) :
    piece q x = label q u :=
  (mem_filter.mp hx).2.1

end
end LargeTransversals.Upper.Rail.FrameData

end

section

/-!
# Ports and transitions on the retained pieces

The right port of a retained first-rail block is used exactly when its
outgoing transition is selected. The corresponding left port belongs to
the next block. Even for loops these are different ports. We transport
the degree and terminal sparsity bounds through this description.
-/

namespace LargeTransversals.Upper.Rail.FrameData

open Finset Sparse FrameArc
open scoped Classical
noncomputable section

variable {n d L J t : ℕ} {p : Position n d → Position n d} (q : Pieces p L)
    (E : Finset (base q))

/-- The pieces having an outgoing selected transition. -/
def active : Finset (Finset (Block n)) := E.image (piece q)

/-- End piece of a transition in the original cyclic order. -/
def dest (v : base q) : Finset (Block n) := piece q (nextBlock (base q) v)

/-- Right port at the origin, and left port at the destination. -/
def source (v : base q) : Port n := (block q v, true)

def target (v : base q) : Port n := (block q (nextBlock (base q) v), false)

def edges : Finset (Port n × Port n) := E.image fun v => (source q v, target q v)

theorem active_sub : active q E ⊆ q.parts := by
  intro X hX
  obtain ⟨v, _, rfl⟩ := mem_image.mp hX
  exact (piece_spec q v).1

theorem dest_active (h : Selected (nextBlock (base q)) (piece q) (nearby q) J t E)
    {v : base q} (hv : v ∈ E) : dest q v ∈ active q E := by
  have hpos : 0 < (E.filter fun w => dest q w = dest q v).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
  have e : (E.filter fun w => piece q w = dest q v).card =
      (E.filter fun w => dest q w = dest q v).card := h.balanced (dest q v)
  obtain ⟨w, hw⟩ := card_pos.mp (hpos.trans_eq e.symm)
  exact mem_image.mpr ⟨w, mem_filter.mp hw⟩

theorem source_inj : Function.Injective (source q) :=
  fun _ _ h => block_inj q (congrArg Prod.fst h)

theorem target_inj : Function.Injective (target q) :=
  fun _ _ h => (nextBlock (base q)).injective (block_inj q (congrArg Prod.fst h))

theorem separate (A B : Finset (base q)) :
    Disjoint (A.image (source q)) (B.image (target q)) := by
  apply disjoint_left.mpr
  intro a h₁ h₂
  obtain ⟨x, _, rfl⟩ := mem_image.mp h₁
  obtain ⟨y, _, e⟩ := mem_image.mp h₂
  exact Bool.false_ne_true (congrArg Prod.snd e)

theorem source_gate (v : base q) :
    gate (Mask (base q) E) (block q v, true) ↔ v ∈ E := by
  simpa [gate, cut, block] using mask_right (base q) E v

theorem left_gate (v : base q) :
    gate (Mask (base q) E) (block q v, false) ↔ (nextBlock (base q)).symm v ∈ E := by
  simpa [gate, cut, block] using mask_left (base q) E v

theorem source_mem {v : base q} (hv : v ∈ E) :
    source q v ∈ ports (Mask (base q) E) (piece q v) :=
  mem_ports.mpr ⟨(piece_spec q v).2, (source_gate q E v).mpr hv⟩

theorem target_mem {v : base q} (hv : v ∈ E) :
    target q v ∈ ports (Mask (base q) E) (dest q v) := by
  refine mem_ports.mpr ⟨(piece_spec q _).2, (left_gate q E _).mpr ?_⟩
  rwa [Equiv.symm_apply_apply]

theorem live {X : Finset (Block n)} (hX : X ∈ active q E) :
    (ports (Mask (base q) E) X).Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hX
  exact ⟨_, source_mem q E hv⟩

private theorem representative {X : Finset (Block n)} {u : Block n}
    (hX : X ∈ q.parts) (hu : u ∈ X) (hf : u.1 = false) :
    ∃ v : base q, block q v = u := by
  have hx : (false, u.2) ∈ X := by rw [← hf]; exact hu
  exact ⟨⟨u.2, (mem_base q).mpr ⟨X, hX, hx⟩⟩, Prod.ext hf.symm rfl⟩

/-- Split the ports of a piece according to their direction. -/
theorem ports_eq {X : Finset (Block n)} (hX : X ∈ q.parts) :
    ports (Mask (base q) E) X =
      (E.filter (fun v => piece q v = X)).image (source q) ∪
        (E.filter (fun v => dest q v = X)).image (target q) := by
  ext a
  constructor
  · rintro ha
    obtain ⟨u, s⟩ := a
    obtain ⟨hu, hg⟩ := mem_ports.mp ha
    obtain ⟨v, rfl⟩ := representative q hX hu hg.1
    have e := (piece_iff q hX v).mpr hu
    cases s with
    | false =>
      refine mem_union_right _ (mem_image.mpr
        ⟨(nextBlock (base q)).symm v, mem_filter.mpr ⟨(left_gate q E v).mp hg, ?_⟩, ?_⟩)
      · rwa [dest, Equiv.apply_symm_apply]
      · rw [target, Equiv.apply_symm_apply]
    | true =>
      exact mem_union_left _ (mem_image.mpr
        ⟨v, mem_filter.mpr ⟨(source_gate q E v).mp hg, e⟩, rfl⟩)
  · intro ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨v, hfilter, rfl⟩ := mem_image.mp ha
      obtain ⟨hv, rfl⟩ := mem_filter.mp hfilter
      exact source_mem q E hv
    · obtain ⟨v, hfilter, rfl⟩ := mem_image.mp ha
      obtain ⟨hv, rfl⟩ := mem_filter.mp hfilter
      exact target_mem q E hv

theorem even (h : Selected (nextBlock (base q)) (piece q) (nearby q) J t E)
    {X : Finset (Block n)} (hX : X ∈ active q E) :
    (ports (Mask (base q) E) X).card % 2 = 0 := by
  rw [ports_eq q E (active_sub q E hX), card_union_of_disjoint (separate q _ _),
    card_image_of_injective _ (source_inj q), card_image_of_injective _ (target_inj q)]
  have e : (E.filter fun v => piece q v = X).card =
      (E.filter fun v => dest q v = X).card := h.balanced X
  omega

theorem sparse (h : Selected (nextBlock (base q)) (piece q) (nearby q) J t E)
    (hd : d = t^(2*J)) {X : Finset (Block n)} (hX : X ∈ active q E) (v : X) :
    ((pieceGraph p X).neighborFinset v ∩ terminals (Mask (base q) E) X).card ≤ d / t^4 := by
  let B := (nearby q v.val).filter fun w => w ∈ E ∨ (nextBlock (base q)).symm w ∈ E
  have hi : X ∈ q.parts := active_sub q E hX
  have cover : Sparse.ambient ((pieceGraph p X).neighborFinset v ∩
      terminals (Mask (base q) E) X) ⊆ B.image (block q) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hn, ht⟩ := mem_inter.mp hu
    obtain ⟨s, hs⟩ := (mem_filter.mp ht).2
    obtain ⟨w, hw⟩ := representative q hi u.property hs.1
    refine mem_image.mpr ⟨w, mem_filter.mpr ⟨?_, ?_⟩, hw⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [label_eq q hi v.property, piece_iff q hi, hw]
        exact u.property
      · rw [hw]
        exact ((pieceGraph p X).mem_neighborFinset _ _).mp hn
    · rw [← hw] at hs
      cases s
      · exact Or.inr ((left_gate q E w).mp hs)
      · exact Or.inl ((source_gate q E w).mp hs)
  have count := (card_le_card cover).trans (card_image_le.trans (h.sparse v.val))
  rw [Sparse.ambient_card] at count
  exact count.trans (Nat.div_le_div_right hd.ge)

end
end LargeTransversals.Upper.Rail.FrameData

end

section

/-!
# Colour and size identities for a selected frame

Summing over pieces counts both ends of every chosen transition. This gives
parity of every compatible colour class. Connectedness on pieces then gives
a single colour once each piece is constant.
-/

namespace LargeTransversals.Upper.Rail.FrameData

open Finset Sparse FrameArc
open scoped Classical
noncomputable section

variable {n d L J t : ℕ} {p : Position n d → Position n d} (q : Pieces p L)
    (E : Finset (base q))

/-- Read a compatible colouring along each selected transition. -/
theorem respects_iff (c : Port n → Prop) :
    Respects (edges q E) c ↔ ∀ v ∈ E, c (source q v) ↔ c (target q v) := by
  constructor
  · exact fun h v hv => h _ (mem_image_of_mem _ hv)
  · intro h e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact h v hv

theorem follow (u : ℕ → Prop) (seam : u 0 ↔ u n)
    (step : ∀ i : Fin n, (∀ X ∈ active q E, (false, i) ∉ X) →
      (u i.val ↔ u (i.val+1))) :
    Respects (edges q E) (fun a => u (cut a)) := by
  have hskip (i : Fin n) (hi : i ∉ base q) : u i.val ↔ u (i.val+1) := by
    apply step
    intro X hX hv
    exact hi ((mem_base q).mpr ⟨X, active_sub q E hX, hv⟩)
  apply (respects_iff q E _).mpr
  intro v _
  simpa only [source, target, cut, block, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] using
    propagate (base q) u seam hskip v

variable (h : Selected (nextBlock (base q)) (piece q) (nearby q) J t E)
include h

/-- There is no change in the mask at blocks of unselected pieces. -/
theorem skip (i : Fin n) (hi : ∀ X ∈ active q E, (false, i) ∉ X) :
    Mask (base q) E i.val ↔ Mask (base q) E (i.val+1) := by
  by_cases hb : i ∈ base q
  · let x : base q := ⟨i, hb⟩
    have miss : piece q x ∉ active q E := fun hx => hi _ hx (piece_spec q x).2
    have out : x ∉ E := fun hx => miss (mem_image_of_mem _ hx)
    have inn : (nextBlock (base q)).symm x ∉ E := by
      intro hx
      apply miss
      simpa only [dest, Equiv.apply_symm_apply] using dest_active q E h hx
    exact (mask_left _ _ x).trans ((iff_of_false inn out).trans (mask_right _ _ x).symm)
  · exact FrameArc.skip (base q) E i hb

theorem sum_ports (f : Port n → ℕ) :
    ∑ X ∈ active q E, ∑ a ∈ ports (Mask (base q) E) X, f a =
      (∑ v ∈ E, f (source q v)) + ∑ v ∈ E, f (target q v) := by
  have h₁ : ∀ v ∈ E, piece q v ∈ active q E := fun _ hv => mem_image_of_mem _ hv
  have h₂ : ∀ v ∈ E, dest q v ∈ active q E := fun _ hv => dest_active q E h hv
  rw [← sum_fiberwise_of_maps_to h₁ (fun v => f (source q v)),
    ← sum_fiberwise_of_maps_to h₂ (fun v => f (target q v)), ← sum_add_distrib]
  apply sum_congr rfl
  intro X hX
  rw [ports_eq q E (active_sub q E hX), sum_union (separate q _ _),
    sum_image (source_inj q).injOn, sum_image (target_inj q).injOn]

theorem parity (c : Port n → Prop) (hc : Respects (edges q E) c) :
    (∑ X ∈ active q E, count (ports (Mask (base q) E) X) c) % 2 = 0 := by
  have hs : (∑ v ∈ E, bit (c (source q v))) = ∑ v ∈ E, bit (c (target q v)) :=
    sum_congr rfl fun v hv => congrArg bit (propext ((respects_iff q E c).mp hc v hv))
  unfold count
  rw [sum_ports q E h (fun a => bit (c a)), hs]
  omega

theorem joined (c : Port n → Prop) (hc : Respects (edges q E) c)
    (flat : ∀ X ∈ active q E, Constant (ports (Mask (base q) E) X) c) :
    ∃ f : Prop, ∀ X ∈ active q E, ∀ a ∈ ports (Mask (base q) E) X, c a ↔ f := by
  let colour := fun X => ∀ a ∈ ports (Mask (base q) E) X, c a
  have read (X) (hX : X ∈ active q E) (a) (ha : a ∈ ports (Mask (base q) E) X) :
      colour X ↔ c a := by
    exact ⟨fun h => h a ha, fun ca b hb => (flat X hX a ha b hb).mp ca⟩
  have pass : ∀ v ∈ E, colour (piece q v) ↔ colour (piece q (nextBlock (base q) v)) := by
    intro v hv
    have src := read _ (mem_image_of_mem (piece q) hv) _ (source_mem q E hv)
    have dst := read _ (dest_active q E h hv) _ (target_mem q E hv)
    exact src.trans (((respects_iff q E c).mp hc v hv).trans dst.symm)
  obtain ⟨v, hv⟩ := h.nonempty
  refine ⟨colour (piece q v), ?_⟩
  intro X hX a ha
  have e := (read X hX a ha).symm
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hX
  exact e.trans (h.connected colour pass w hw v hv)

theorem large (hb : n ≤ 9 * (base q).card) :
    n ≤ 32 * t^(8*J) * ∑ X ∈ active q E, X.card := by
  let H := univ.filter fun v : base q => ∃ w ∈ E, piece q w = piece q v
  have sub : H.card ≤ ((active q E).biUnion id).card := by
    refine card_le_card_of_injOn (block q) ?_ (block_inj q).injOn
    intro x hx
    have hpiece : piece q x ∈ active q E := mem_image.mpr (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨piece q x, hpiece, (piece_spec q x).2⟩
  have count : (base q).card ≤ 2 * t^(8*J) * H.card := by
    simpa only [Fintype.card_coe] using h.covered
  have hsum : H.card ≤ ∑ X ∈ active q E, X.card := sub.trans card_biUnion_le
  calc
    n ≤ 9 * (2 * t^(8*J) * H.card) := hb.trans (Nat.mul_le_mul_left _ count)
    _ = 18 * t^(8*J) * H.card := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 18 ≤ 32)) hsum

end
end LargeTransversals.Upper.Rail.FrameData

end

section

/-!
# Choosing a physical frame for two matched rails

Use the cyclic order on just the first rail. The piece decomposition ensures
enough first-rail blocks survive. The selected system joins many pieces,
with two actual ports per chosen transition and sparse terminal sets.
-/

namespace LargeTransversals.Upper.Rail

open Finset Sparse FrameArc FrameData

/-- Choose transitions, expand them through skipped blocks, and keep exactly
the pieces touched by the connected selected system. -/
theorem frame {n d L : ℕ} {p : Position n d → Position n d} (q : Pieces p L)
    (invol : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)
    (J t : ℕ) (hJ : 32 ≤ J) (ht : 16 + J^2 ≤ t)
    (hd : d = t^(2*J)) (hm : n*d = t^(J^2)) : Nonempty (Frame q J t) := by
  have ht' : 0 < t := by omega
  have hd' : 2 ≤ d := by
    calc
      _ ≤ t := by omega
      _ = t^1 := (pow_one _).symm
      _ ≤ t^(2*J) := Nat.pow_le_pow_right ht' (by omega)
      _ = d := hd.symm
  have hn : 0 < n := Nat.pos_of_mul_pos_right (show 0 < n*d by rw [hm]; positivity)
  have hu : Fintype.card (Block n) ≤ t^(J^2) := by
    rw [← hm]
    simpa only [Block, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.mul_comm 2 n] using Nat.mul_le_mul_left n hd'
  have hb := base_mass q invol flip (by omega)
  have hpos : 0 < Fintype.card (base q) := by
    rw [Fintype.card_coe]
    omega
  have hsize : Fintype.card (base q) ≤ t^(J^2) := by
    rw [Fintype.card_coe, ← hm]
    exact (base_le q).trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨E, h⟩ := sparsify (nextBlock (base q)) (piece q) (nearby q) (label q)
    J t hJ ht hpos hsize hu (orbit (base q))
    (fun u => (nearby_bound q u).trans_eq hd) (nearby_piece q)
  exact ⟨{
    parts := active q E
    sub := active_sub q E
    large := FrameData.large q E h hb
    mask := Mask (base q) E
    wrap := wrap (base q) E
    skip := FrameData.skip q E h
    live := fun _ hx => live q E hx
    even := fun _ hx => even q E h hx
    sparse := fun _ hx => sparse q E h hd hx
    edges := edges q E
    parity := FrameData.parity q E h
    joined := joined q E h
    follow := follow q E
  }⟩

end LargeTransversals.Upper.Rail

end
