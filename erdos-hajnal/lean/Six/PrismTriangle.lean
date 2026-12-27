module

public import Six.PrismDefs
public import Mathlib.Combinatorics.Pigeonhole

namespace Six
open SimpleGraph Finset

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
variable {x y z w : V}

public theorem PrismLabels.P_eq (h : D.tag x y = D.tag z w) : D.P x y = D.P z w :=
  congrArg Prod.fst h

public theorem PrismLabels.micro_eq (h : D.tag x y = D.tag z w) :
    D.fullMicro x y = D.fullMicro z w := congrArg Prod.snd h

namespace PrismGeometry

public theorem P_symm (g : PrismGeometry G D) (a b : V) : D.P a b = D.P b a :=
  PrismLabels.P_eq (g.symm a b)

public theorem micro_symm (g : PrismGeometry G D) (a b : V) :
    D.fullMicro a b = D.fullMicro b a := PrismLabels.micro_eq (g.symm a b)

public theorem through (g : PrismGeometry G D) (h : D.P x y ⊆ D.P x z) :
    D.P x y ⊆ D.P y z := fun _ hi => g.trans hi (h hi)

private theorem tie (g : PrismGeometry G D)
    (hxy : G.Adj x y) (h : D.P x y ⊆ D.P x z) :
    D.P x y = D.P x z ∨ D.P y z = D.P y x := by
  rcases g.compare (x := z) hxy with h'|h'
  · left
    apply Finset.Subset.antisymm h
    rw [g.P_symm x z]
    exact g.through h'
  · right
    rw [g.P_symm y x]
    apply Finset.Subset.antisymm _ (g.through h)
    rw [g.P_symm y z, g.P_symm x y]
    exact g.through h'

private theorem apex_of_tie (g : PrismGeometry G D) (m : PrismMarks G D)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (h : D.P x y = D.P x z) : D.apex x y z := by
  obtain ⟨ht, hp⟩ := m.triangle hxy hxz hyz h (g.through (le_of_eq h))
  exact ⟨ht, hp, g.triangleLeaves hxy hxz hyz ht hp⟩

public theorem triangle (g : PrismGeometry G D) (m : PrismMarks G D)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    D.apex x y z ∨ D.apex y z x ∨ D.apex z x y := by
  rcases g.compare (x := x) hyz with h|h
  · rcases g.tie hxy h with ht|ht
    · exact Or.inl (g.apex_of_tie m hxy hxz hyz ht)
    · exact Or.inr (Or.inl (g.apex_of_tie m hyz hxy.symm hxz.symm ht))
  · rcases g.tie hxz h with ht|ht
    · exact Or.inl (g.apex_of_tie m hxy hxz hyz ht.symm)
    · exact Or.inr (Or.inr (g.apex_of_tie m hxz.symm hyz.symm hxy ht.symm))

end PrismGeometry

end Six
