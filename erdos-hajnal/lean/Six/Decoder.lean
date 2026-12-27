module

public import Six.DecoderMoment
public import Mathlib.Data.Fintype.Powerset

/-!
# Simultaneous finite decoders

For a fixed scene the trial in each batch uses independent table entries.
Recoverability makes the sets of entries read by distinct batches disjoint.
A union bound over the scenes completes the argument.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Six

namespace Decoder

variable {U V P B C : Type}

/-- Fixed inactive choices make the trial space exactly the product over the
active parents. They never require a query at an inactive parent. -/
private def extendChoice (s : DecoderScene U V P B C) (c : C)
    (b : B) (x : s.active → C) (u : U) : B × C :=
  (b, if hu : u ∈ s.active then x ⟨u,hu⟩ else c)

private def key (s : DecoderScene U V P B C) (c : C)
    (b : B) (x : s.active → C) (u : s.active) : U × Finset V :=
  (u, s.pattern (extendChoice s c b x) u)

private theorem key_eq {s : DecoderScene U V P B C} (hs : s.Recoverable)
    {c : C} {b b' : B} {x y : s.active → C} {u v : s.active}
    (h : key s c b x u = key s c b' y v) :
    b = b' ∧ u = v ∧ x u = y v := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain rfl : u = v := Subtype.ext h₁
  have he := hs u u.property (extendChoice s c b x) (extendChoice s c b' y) h₂
  simpa [extendChoice, u.property] using he

theorem scene_bound [Fintype U] [Fintype V] [Fintype P] [Fintype B] [Fintype C]
    (s : DecoderScene U V P B C) (hs : s.Recoverable)
    (hc : 4 * Fintype.card P * (Fintype.card U + 1) < Fintype.card C) :
    2 ^ Fintype.card B *
      mass (fun d : U × Finset V → P => ¬ s.Wins (fun u v => d (u,v))) ≤
      Fintype.card (U × Finset V → P) := by
  let : Nonempty P := ⟨s.target⟩
  let c : C := Classical.choice (Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hc))
  let k := key s c
  let bad (b : B) (d : U × Finset V → P) := ¬ ∃ x, trial (k b) s.target x d
  let keys (b : B) := univ.biUnion (queried (k b))
  have hr (b : B) : Reads (keys b) (bad b) := by
    intro d e h
    refine not_congr (exists_congr fun x => ?_)
    exact forall_congr' fun i => forall_congr' fun hi =>
      iff_of_eq (congrArg (· = s.target) (h i (mem_biUnion.mpr ⟨x,mem_univ _,hi⟩)))
  have hd (b b' : B) (hne : b ≠ b') : Disjoint (keys b) (keys b') := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hi
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hi'
    obtain ⟨u,_,hu⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    exact hne (key_eq hs (hu.trans hv.symm)).1
  have hb (b : B) : 2 * mass (bad b) ≤ Fintype.card (U × Finset V → P) := by
    refine half (k := k b) (fun _ _ _ _ h => (key_eq hs h).2) s.target ?_
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_univ _) 1)) hc
  have bound := many_misses univ bad keys hr hd hb
  rw [card_univ] at bound
  refine le_trans (Nat.mul_le_mul_left _ ?_) bound
  unfold mass
  refine sum_le_sum fun d _ => ?_
  by_cases hw : s.Wins (fun u v => d (u,v))
  · simp [bit,hw]
  have hh : ∀ b ∈ (univ : Finset B), bad b d := by
    rintro b _ ⟨x,hx⟩
    apply hw
    refine ⟨extendChoice s c b x, fun u hu => ?_⟩
    exact hx _ (mem_image.mpr ⟨⟨u,hu⟩,mem_univ _,rfl⟩)
  exact le_of_eq ((show bit (¬ s.Wins (fun u v => d (u,v))) = 1 from
    ite_eq_left hw).trans (show bit (∀ b ∈ (univ : Finset B), bad b d) = 1 from ite_eq_left hh).symm)

end Decoder

open Decoder

/-- A single decoding table simultaneously admits successful choices for
every discrete scene whose active coordinates can recover their own choices. -/
theorem exists_decoder {U V P B C S : Type}
    [Fintype U] [Fintype V] [Fintype P] [Fintype B] [Fintype C] [Fintype S]
    [Nonempty P] : DecoderExistence U V P B C S := by
  intro scenes hrecover hchoice hbatch
  let fail (s : S) (d : U × Finset V → P) :=
    ¬ (scenes s).Wins (fun u v => d (u,v))
  by_contra hn
  have hall (d : U × Finset V → P) : 1 ≤ ∑ s, bit (fail s d) := by
    have he : ∃ s, fail s d := by
      by_contra! he
      exact hn ⟨fun u v => d (u,v), fun s => not_not.mp (he s)⟩
    obtain ⟨s,hs⟩ := he
    have h : bit (fail s d) ≤ ∑ i, bit (fail i d) :=
      single_le_sum (f := fun i => bit (fail i d)) (fun _ _ => Nat.zero_le _) (mem_univ s)
    simpa [bit,hs] using h
  have htotal : Fintype.card (U × Finset V → P) ≤ ∑ s, mass (fail s) := by
    unfold mass
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun d _ => hall d)
  have hbad :
      2 ^ Fintype.card B * Fintype.card (U × Finset V → P) ≤
        Fintype.card S * Fintype.card (U × Finset V → P) := by
    refine le_trans (Nat.mul_le_mul_left _ htotal) ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ _s : S, Fintype.card (U × Finset V → P) :=
        sum_le_sum fun s _ => scene_bound (scenes s) (hrecover s) hchoice
      _ = _ := by rw [sum_const, card_univ, Nat.nsmul_eq_mul]
  exact hbatch.not_ge (Nat.le_of_mul_le_mul_right hbad Fintype.card_pos)

end Six
