module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Six

/-- One discrete set of queries to the common decoding table.
The queried set of children at a parent may depend on all choices. -/
structure DecoderScene (U V P B C : Type) where
  active : Finset U
  target : P
  pattern : (U → B × C) → U → Finset V

namespace DecoderScene

variable {U V P B C : Type}

/-- At an active parent the pattern determines that parent's own choice. -/
def Recoverable (s : DecoderScene U V P B C) : Prop :=
  ∀ (u : U), u ∈ s.active → ∀ (x y : U → B × C),
    s.pattern x u = s.pattern y u → x u = y u

/-- Some simultaneous choice makes every active query read the desired label. -/
def Wins (s : DecoderScene U V P B C) (decoder : U → Finset V → P) : Prop :=
  ∃ x : U → B × C, ∀ u ∈ s.active, decoder u (s.pattern x u) = s.target

end DecoderScene

/-- The interface for the finite simultaneous decoder theorem. -/
def DecoderExistence (U V P B C S : Type)
    [Fintype U] [Fintype V] [Fintype P] [Fintype B] [Fintype C] [Fintype S] : Prop :=
  ∀ scenes : S → DecoderScene U V P B C,
    (∀ s, (scenes s).Recoverable) →
    4 * Fintype.card P * (Fintype.card U + 1) < Fintype.card C →
    Fintype.card S < 2 ^ Fintype.card B →
    ∃ decoder : U → Finset V → P, ∀ s, (scenes s).Wins decoder

end Six
