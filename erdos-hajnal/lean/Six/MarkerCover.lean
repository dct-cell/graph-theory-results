module

public import Six.MarkerCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Double counting for a greedy step of the marker construction. -/

@[expose] public section
namespace Six.MarkerGreedy
open Finset
open scoped Classical
noncomputable section

variable {C V : Type}

abbrev Request (C V : Type) := Finset V × Finset V × C
abbrev Move (C V : Type) := V × V × C

def covers (e : Move C V) (r : Request C V) : Prop :=
  e.1 ∈ r.1 ∧ e.2.1 ∈ r.2.1 ∧ e.2.2 = r.2.2

/-- Averaging in a finite bipartite incidence relation. -/
theorem choose_cover {α β : Type} (L : Finset α) (R : Finset β)
    (inc : α → β → Prop) (k step : ℕ)
    (pos : 0 < k) (non : R.Nonempty)
    (dense : ∀ y ∈ R, k^2 ≤ 4 * (L.filter (fun x => inc x y)).card)
    (size : 4 * L.card ≤ step * k^2) :
    ∃ x ∈ L, R.card ≤ step * (R.filter (fun y => inc x y)).card := by
  obtain ⟨y,hy⟩ := non
  have ne : L.Nonempty := by
    apply card_pos.mp
    have h := dense y hy
    have h' := card_filter_le L (fun z => inc z y)
    have hp : 0 < k^2 := pow_pos pos _
    omega
  obtain ⟨x,hx,hmax⟩ := exists_max_image L
    (fun z => (R.filter (fun y => inc z y)).card) ne
  refine ⟨x,hx, ?_⟩
  have swap : (∑ y ∈ R, (L.filter (fun z => inc z y)).card) =
      ∑ z ∈ L, (R.filter (fun y => inc z y)).card := by
    simp only [card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 from pow_pos pos _)
  calc
    _ = ∑ _y ∈ R, k^2 := by rw [sum_const_nat (m := k^2) (fun _ _ => rfl), mul_comm]
    _ ≤ ∑ y ∈ R, 4 * (L.filter (fun z => inc z y)).card := sum_le_sum dense
    _ = 4 * ∑ z ∈ L, (R.filter (fun y => inc z y)).card := by rw [← mul_sum, swap]
    _ ≤ 4 * ∑ _z ∈ L, (R.filter (fun y => inc x y)).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = 4 * L.card * (R.filter (fun y => inc x y)).card := by
      rw [sum_const_nat (m := (R.filter (fun y => inc x y)).card) (fun _ _ => rfl),mul_assoc]
    _ ≤ step * k^2 * (R.filter (fun y => inc x y)).card :=
      Nat.mul_le_mul_right _ size
    _ = _ := by ring

namespace Graph
variable [Fintype V] (G : Graph C V)

def saturated (Δ : ℕ) : Finset V := univ.filter fun x => Δ ≤ (G.nbr x).card

theorem saturated_le {Δ count s : ℕ} (hb : G.budget Δ count) (pos : 0 < Δ)
    (h : 2*count ≤ Δ * s) : (G.saturated Δ).card ≤ s := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _x ∈ G.saturated Δ, Δ := by
      rw [sum_const_nat (m := Δ) (fun _ _ => rfl),mul_comm]
    _ ≤ ∑ x ∈ G.saturated Δ, (G.nbr x).card :=
      sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x : V, (G.nbr x).card := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := hb.2.trans h

variable [Fintype C]

def moves (Δ : ℕ) : Finset (Move C V) :=
  univ.filter (fun e => (G.nbr e.1).card < Δ ∧ (G.nbr e.2.1).card < Δ ∧ G.Apart e.1 e.2.1)

def pending (k : ℕ) : Finset (Request C V) :=
  univ.filter (fun r => k ≤ r.1.card ∧ k ≤ r.2.1.card ∧
    ¬ ∃ x ∈ r.1, ∃ y ∈ r.2.1, G.rel x y r.2.2)

theorem moves_le (Δ : ℕ) :
    (G.moves Δ).card ≤ Fintype.card V * (Fintype.card V * Fintype.card C) := by
  unfold moves
  refine (card_filter_le _ _).trans ?_
  simp [Move,Fintype.card_prod]

theorem pending_le (k : ℕ) :
    (G.pending k).card ≤ 2^Fintype.card V * (2^Fintype.card V * Fintype.card C) := by
  unfold pending
  refine (card_filter_le _ _).trans ?_
  simp [Request,Fintype.card_prod,Fintype.card_finset]

theorem cover_rich {k Δ count s : ℕ} (hb : G.budget Δ count) (pos : 0 < Δ)
    (tot : 2*count ≤ Δ*s) (room : 2 * (s+(Δ+1)^3) ≤ k)
    (r : Request C V) (hr : r ∈ G.pending k) :
    k^2 ≤ 4 * ((G.moves Δ).filter (fun e => covers e r)).card := by
  obtain ⟨ha,hb',_⟩ := (mem_filter.mp hr).2
  let A := r.1 \ G.saturated Δ
  let B := fun x => r.2.1 \ (G.saturated Δ ∪ G.ball x 3)
  have hs := G.saturated_le hb pos tot
  have hA : k ≤ 2*A.card := by
    have hh : r.1.card ≤ A.card + (G.saturated Δ).card := card_le_card_sdiff_add_card
    omega
  have hB : ∀ x, k ≤ 2*(B x).card := by
    intro x
    have hh : r.2.1.card ≤ (B x).card + (G.saturated Δ ∪ G.ball x 3).card :=
      card_le_card_sdiff_add_card
    have hu := card_union_le (G.saturated Δ) (G.ball x 3)
    have hc := G.ball_le hb.1 x 3
    omega
  have hcnt : k^2 ≤ 4 * (A.sigma B).card := by
    rw [card_sigma]
    have he : A.card * k ≤ 2 * ∑ x ∈ A, (B x).card := by
      rw [mul_sum, ← sum_const_nat (f := fun _ => k) (s := A) (m := k) (fun _ _ => rfl)]
      exact sum_le_sum (fun x _ => hB x)
    calc
      _ = k*k := sq k
      _ ≤ 2*A.card*k := Nat.mul_le_mul_right _ hA
      _ = 2*(A.card*k) := mul_assoc .. 
      _ ≤ 2*(2 * ∑ x ∈ A, (B x).card) := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  refine hcnt.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun v : Sigma (fun _ : V => V) => (v.1,v.2,r.2.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hxa,hxs⟩ := mem_sdiff.mp hx
    obtain ⟨hyb,hyu⟩ := mem_sdiff.mp hy
    have hys : y ∉ G.saturated Δ := fun h => hyu (mem_union_left _ h)
    have hyf : y ∉ G.ball x 3 := fun h => hyu (mem_union_right _ h)
    have hxd : (G.nbr x).card < Δ := Nat.lt_of_not_ge fun hh => hxs (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have hyd : (G.nbr y).card < Δ := Nat.lt_of_not_ge fun hh => hys (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxd,hyd,G.apart_of_notMem hyf⟩,
      hxa,hyb,rfl⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    simp only [Prod.mk.injEq, and_true] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl

theorem pending_add_le {k : ℕ} (e : Move C V) (hxy : G.Apart e.1 e.2.1) :
    ((G.add e.1 e.2.1 e.2.2 hxy).pending k).card +
    ((G.pending k).filter (fun r => covers e r)).card ≤ (G.pending k).card := by
  let U := G.pending k
  let H := U.filter (fun r => covers e r)
  have sub : (G.add e.1 e.2.1 e.2.2 hxy).pending k ⊆ U \ H := by
    intro r hr
    obtain ⟨ha,hb,hn⟩ := (mem_filter.mp hr).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha,hb,?_⟩,?_⟩
    · rintro ⟨x,hx,y,hy,hc⟩
      exact hn ⟨x,hx,y,hy,.inl hc⟩
    · intro h
      obtain ⟨hx,hy,hc⟩ := (mem_filter.mp h).2
      exact hn ⟨e.1,hx,e.2.1,hy,.inr ⟨.inl ⟨rfl,rfl⟩,hc.symm⟩⟩
  exact (Nat.add_le_add_right (card_le_card sub) H.card).trans
    (card_sdiff_add_card_eq_card (filter_subset _ _)).le

theorem one_step {k Δ count s step : ℕ} (hb : G.budget Δ count) (pos : 0 < Δ)
    (tot : 2*count ≤ Δ*s) (room : 2*(s+(Δ+1)^3) ≤ k)
    (kp : 0 < k)
    (size : 4*(Fintype.card V * (Fintype.card V * Fintype.card C)) ≤ step*k^2) :
    ∃ G' : Graph C V, G'.budget Δ (count+1) ∧
      (G'.pending k).card ≤ (G.pending k).card ∧
      (G.pending k).card ≤ step*((G.pending k).card - (G'.pending k).card) := by
  by_cases hn : (G.pending k).Nonempty
  · obtain ⟨e,he,hc⟩ := choose_cover (G.moves Δ) (G.pending k) covers k step kp hn
      (G.cover_rich hb pos tot room) ((Nat.mul_le_mul_left _ (G.moves_le Δ)).trans size)
    obtain ⟨hx,hy,hxy⟩ := (mem_filter.mp he).2
    have hnew := G.add_budget hb _ _ e.2.2 hxy hx hy
    have hcnt := G.pending_add_le (k := k) e hxy
    refine ⟨_,hnew,?_,hc.trans (Nat.mul_le_mul_left _ ?_)⟩ <;> omega
  · refine ⟨G,G.budget_mono hb (Nat.le_succ _),le_rfl,?_⟩
    have hz : (G.pending k).card = 0 := by
      by_contra hr
      exact hn (card_pos.mp (Nat.pos_of_ne_zero hr))
    simp [hz]

end Graph
end
end Six.MarkerGreedy
