module

public import Six.DirectionHash

/-!
The two colours are independent indices of two bounded-collision hash families.
The second colour is itself one small set; carrying it costs just one hash value
per slot, even though it is compared to many first colours.
-/

@[expose] public section

namespace Six.Direction

open Finset

abbrev Key (T I B : Type) (k : ℕ) :=
  T × Small k × Large k × (I → B) × (I → B)

variable {T I J Q B : Type} {k : ℕ}

def Allows (h₁ : Small k → Q → B) (h₂ : Large k → Q → B)
    (key : Key T I B k) (t : T) (s : I → Q) (x y : J → Q) : Prop :=
  key.1 = t ∧
  (∀ i, h₁ key.2.1 (s i) = key.2.2.2.1 i) ∧
  (∀ i, h₂ key.2.2.1 (s i) = key.2.2.2.2 i) ∧
  (∀ a, Spoils h₁ x y a → a ∈ key.2.2.1.1) ∧
  (∀ b, Spoils h₂ x y b → key.2.1 ∉ b.1)

variable {h₁ : Small k → Q → B} {h₂ : Large k → Q → B}
    {c d : Key T I B k} {t t' u u' : T} {s s' r r' : I → Q}
    {x y x' y' a b a' b' : J → Q}

theorem Allows.symm (h : Allows h₁ h₂ c t s x y) : Allows h₁ h₂ c t s y x := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩
  · rintro i ⟨j,ne,e⟩
    exact h.2.2.2.1 i ⟨j,ne.symm,e.symm⟩
  · rintro i ⟨j,ne,e⟩
    exact h.2.2.2.2 i ⟨j,ne.symm,e.symm⟩

theorem Allows.congr (h : Allows h₁ h₂ c t s x y)
    (he : ∀ j, x' j ≠ y' j → x' j = x j ∧ y' j = y j) :
    Allows h₁ h₂ c t s x' y' := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩
  · rintro i ⟨j,ne,e⟩
    obtain ⟨ex,ey⟩ := he j ne
    rw [ex,ey] at ne e
    exact h.2.2.2.1 i ⟨j,ne,e⟩
  · rintro i ⟨j,ne,e⟩
    obtain ⟨ex,ey⟩ := he j ne
    rw [ex,ey] at ne e
    exact h.2.2.2.2 i ⟨j,ne,e⟩

theorem Allows.cross (h : Allows h₁ h₂ c t s x y) (h' : Allows h₁ h₂ c t' s' x' y')
    (g : Allows h₁ h₂ d u r a b) (g' : Allows h₁ h₂ d u' r' a' b')
    (hp : DirectionMeet s s' a b) (hq : DirectionMeet r r' x y) : False := by
  obtain ⟨i,j,hi,hj,hne⟩ := hp
  obtain ⟨l,m,hl,hm,hne'⟩ := hq
  have hit : c.2.1 ∈ d.2.2.1.1 := by
    apply g.2.2.2.1
    refine ⟨j,hne,?_⟩
    rw [← hi,← hj,h.2.1 i,h'.2.1 i]
  apply h.2.2.2.2 d.2.2.1 _ hit
  refine ⟨m,hne',?_⟩
  rw [← hl,← hm,g.2.2.1 l,g'.2.2.1 l]

theorem exists_allows [Fintype J] (m : ℕ)
    {f : Small (Fintype.card J * m) → Q → B}
    {g : Large (Fintype.card J * m) → Q → B}
    (hf : GoodHash f m) (hg : GoodHash g m) (t : T) (s : I → Q) (x y : J → Q) :
    ∃ key, Allows f g key t s x y := by
  classical
  obtain ⟨α,β,hα,hβ⟩ := exists_palette _ _ _ (hf.spoils x y) (hg.spoils x y)
  exact ⟨(t,α,β,(fun i => f α (s i)),fun i => g β (s i)),
    rfl,fun _ => rfl,fun _ => rfl,hα,hβ⟩

end Six.Direction
