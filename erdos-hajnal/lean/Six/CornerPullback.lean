module

public import Six.PrismDefs

/-! The three corner conditions are hereditary. -/

@[expose] public section
namespace Six
open SimpleGraph

/-- The three labelling conditions can be satisfied simultaneously. -/
def HasCornerLabels {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (Ω : Type) (D : PrismLabels Ω V), CornerRules G D

namespace Intervals

variable {Ω V W : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
  {F : SimpleGraph W}

def pulled (D : PrismLabels Ω V) (e : W → V) : PrismLabels Ω W where
  P x y := D.P (e x) (e y)
  T x y := D.T (e x) (e y)
  fullMicro x y := D.fullMicro (e x) (e y)

theorem pullback (r : CornerRules G D) (e : F ↪g G) :
    CornerRules F (pulled D e) where
  symm x y := r.symm (e x) (e y)
  triangle hxy hxz hyz := r.triangle (e.map_rel_iff.mpr hxy)
    (e.map_rel_iff.mpr hxz) (e.map_rel_iff.mpr hyz)
  nested hxy hxz h := e.map_rel_iff.mp
    (r.nested (e.map_rel_iff.mpr hxy) (e.map_rel_iff.mpr hxz) h)
  square {x y z w} s := r.square (x := e x) (y := e y) (z := e z) (w := e w)
    ⟨e.map_rel_iff.mpr s.xy, e.map_rel_iff.mpr s.yz, e.map_rel_iff.mpr s.zw,
      e.map_rel_iff.mpr s.wx, fun h => s.xz (e.map_rel_iff.mp h),
      fun h => s.yw (e.map_rel_iff.mp h), e.injective.ne s.neXZ, e.injective.ne s.neYW⟩

end Intervals
end Six
