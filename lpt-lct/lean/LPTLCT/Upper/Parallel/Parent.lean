module

public import LPTLCT.Upper.Quantitative.Scale

@[expose] public section

/-!
# Ordered choices of parents
-/

namespace LargeTransversals.Upper.Poly
open Finset Filter Search

structure ParentOrder (k : ℕ) (U : Finset ℕ) (rank loJ hiJ : ℕ → ℕ) : Prop where
  track : ∀ x ∈ U, x ≤ k^3
  bound : ∀ x ∈ U, rank x ≤ k^3
  inj : Set.InjOn rank U
  low : ∀ x ∈ U, loJ x ≤ x
  high : ∀ x ∈ U, x ≤ hiJ x
  apart : ∀ x ∈ U, ∀ y ∈ U, x < y → hiJ x < loJ y

abbrev Code (k : ℕ) := Fin (logK k ^ 288)

structure Sample (k : ℕ) (U V : Finset ℕ) : Prop where
  sub : V ⊆ U
  lower : logK k ^ 740 / 2 ≤ V.card
  upper : V.card ≤ 3 * logK k ^ 740

structure TableBook (k r b : ℕ) (U : Finset ℕ) (rank loJ hiJ : ℕ → ℕ) where
  good : Finset ℕ → Finset ℕ
  code : Finset ℕ → ℕ → Fin r
  row : Finset ℕ → ℕ → Fin 144 → Fin 120 → ℕ
  lo : ℕ → Fin r → ℕ
  hi : ℕ → Fin r → ℕ
  down : Fin r → Bool
  sub : ∀ {V}, Sample k U V → good V ⊆ V
  many : ∀ {V}, Sample k U V → (V.card - (good V).card) * logK k ^ 8 ≤ V.card
  load : ∀ {V}, Sample k U V → ∀ z,
    ((good V).filter fun p => lo p (code V p) ≤ z ∧ z ≤ hi p (code V p)).card ≤ b
  anchor : ∀ {V p}, Sample k U V → p ∈ good V → row V p 0 0 = p
  mem : ∀ {V p}, Sample k U V → p ∈ good V → ∀ j i, row V p j i ∈ V
  inj : ∀ {V p}, Sample k U V → p ∈ good V → ∀ j, Function.Injective (row V p j)
  left : ∀ {V p}, Sample k U V → p ∈ good V → ∀ j i,
    lo p (code V p) ≤ loJ (row V p j i)
  right : ∀ {V p}, Sample k U V → p ∈ good V → ∀ j i,
    hiJ (row V p j i) ≤ hi p (code V p)
  across : ∀ {V V' p}, Sample k U V → Sample k U V' → p ∈ good V → p ∈ good V' →
    code V p = code V' p → ∀ a b : Fin 144, a < b → ∀ i j,
    row V p a i < row V' p b j ∧
    (if down (code V p) then rank (row V' p b j) < rank (row V p a i)
     else rank (row V p a i) < rank (row V' p b j))

abbrev Book (k : ℕ) (U : Finset ℕ) (rank loJ hiJ : ℕ → ℕ) :=
  TableBook k (logK k ^ 288) (logK k ^ 700) U rank loJ hiJ

def Deterministic : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ (U : Finset ℕ) (rank loJ hiJ : ℕ → ℕ),
    ParentOrder k U rank loJ hiJ → Nonempty (Book k U rank loJ hiJ)

end LargeTransversals.Upper.Poly
