module

public import Six.MaskTowerDefs
public import Six.MaskStepDefs
public import Six.ControlTree
import Mathlib.Tactic.Choose

/-! A simultaneous decoder and a global update yield a valid subfamily for
each requested label. The global family does not depend on the request. -/

@[expose] public section
open Finset
namespace Six.MaskTower

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {P C masks A : Pattern Ω} {f : Rank Ω} {n c W w : ℕ}

/-- Auxiliary masks available from the parent subfamily. -/
def available (m : MaskUpdate f P C masks n c) (A : Pattern Ω) : Pattern Ω :=
  A.biUnion fun Z => m.slots.image (m.omitMask Z)

/-- Enumerate the private control slots of a suitable mother at every active
parent. Different active parents have disjoint, nonempty children. -/
theorem control_for (m : MaskUpdate f P C masks n c)
    (lp : Layer P n W) (lc : Layer C (n^20) w) (hA : A ⊆ masks) (ha : A.Nonempty) :
    ∃ a : Control P C c, a.base = maskInter (A.image m.star) ∧
      (∀ u : ↥P, u ∈ a.active ↔ ¬ u.val ⊆ maskInter A) ∧
      ∀ u ∈ a.active, ∀ i, a.omitMask u i ∈ available m A := by
  classical
  let Q := univ.filter fun u : ↥P => ¬ u.val ⊆ maskInter A
  have hQ (u : ↥P) : u ∈ Q ↔ ¬ u.val ⊆ maskInter A := by simp [Q]
  have hm (u : ↥P) : ∃ Z ∈ A, u ∈ Q → ¬ u.val ⊆ Z := by
    by_cases hu : u ∈ Q
    · have hn := (hQ u).mp hu
      rw [subset_maskInter] at hn
      push Not at hn
      obtain ⟨Z,hz,hn⟩ := hn
      exact ⟨Z,hz,fun _ => hn⟩
    · obtain ⟨Z,hz⟩ := ha
      exact ⟨Z,hz,fun h => (hu h).elim⟩
  choose mother hmother misses using hm
  have hc (u : ↥P) : ∃ g : Fin c → Node Ω, u ∈ Q →
      Function.Injective g ∧ ∀ i, g i ∈ m.ctrl (mother u) u.val := by
    by_cases hu : u ∈ Q
    · let e := (Finset.equivFinOfCardEq
        (m.ctrl_count _ (hA (hmother u)) _ u.property (misses u hu))).symm
      exact ⟨fun i => (e i).val, fun _ =>
        ⟨fun _ _ h => e.injective (Subtype.ext h),fun i => (e i).property⟩⟩
    · exact ⟨fun _ => ∅, fun h => (hu h).elim⟩
  choose child hchild using hc
  have hk (u : ↥P) (hu : u ∈ Q) (i : Fin c) :
      child u i ∈ kids C u.val ∩ m.slots :=
    m.ctrl_sub _ (hA (hmother u)) _ u.property (misses u hu) ((hchild u hu).2 i)
  have hd (u : ↥P) (hu : u ∈ Q) (i : Fin c) (v : ↥P) (hv : v ∈ Q) (j : Fin c)
      (hne : (u,i) ≠ (v,j)) : child u i ≠ child v j := by
    intro he
    obtain ⟨hi,hsub⟩ := mem_filter.mp (mem_inter.mp (hk u hu i)).1
    have hsub' := (mem_filter.mp (mem_inter.mp (hk v hv j)).1).2
    obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (child u i).card from
      (lc.width _ hi).symm ▸ lc.pos)
    have heuv : u = v := by
      apply Subtype.ext
      by_contra hne'
      exact disjoint_left.mp (lp.disj _ u.property _ v.property hne') (hsub hl)
        (hsub' (he ▸ hl))
    subst v
    exact hne (congrArg (Prod.mk u) ((hchild u hu).1 he))
  let a : Control P C c := {
    base := maskInter (A.image m.star)
    active := Q
    omitMask := fun u i => m.omitMask (mother u) (child u i)
    child := child
    child_mem := fun u hu i => (mem_inter.mp (hk u hu i)).1
    in_base := by
      intro u hu i
      refine subset_maskInter.mpr ?_
      intro Z hZ
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hZ
      exact m.star_all V (hA hv) _ (mem_inter.mp (hk u hu i)).2
    missing := fun u hu i =>
      m.omit_self _ (hA (hmother u)) _ u.property (misses u hu) _ ((hchild u hu).2 i)
    other := fun u hu i v hv j hne =>
      m.omit_other _ (hA (hmother v)) _ (mem_inter.mp (hk v hv j)).2 _
        (mem_inter.mp (hk u hu i)).2 (hd u hu i v hv j hne)
  }
  refine ⟨a,rfl,hQ,?_⟩
  intro u hu i
  exact mem_biUnion.mpr ⟨mother u,hmother u,
    mem_image_of_mem _ (mem_inter.mp (hk u hu i)).2⟩

/-- The subfamily retains a descendant of each previously chosen mask.
Consequently its intersection gives exactly the same tests at the old level. -/
theorem step (m : MaskUpdate f P C masks n c) (lp : Layer P n W) (lc : Layer C (n^20) w)
    {labels : Finset (Pattern Ω)} {dec : Node Ω → Pattern Ω → Pattern Ω}
    (hw : Control.Works P C labels c dec) {L : Pattern Ω} (hL : L ∈ labels)
    (hA : A ⊆ masks) (ha : A.Nonempty) :
    ∃ B ⊆ m.fresh, B.Nonempty ∧ A.image m.star ⊆ B ∧
      (∀ u ∈ P, u ⊆ maskInter B ↔ u ⊆ maskInter A) ∧
      ∀ u ∈ P, ¬ u ⊆ maskInter A → dec u (kids (kids C u) (maskInter B)) = L := by
  obtain ⟨a,hb,hactive,hav⟩ := control_for m lp lc hA ha
  obtain ⟨x,hdec⟩ := hw L hL a
  let X := a.selected x
  have hX : X ⊆ available m A := a.selected_subset x hav
  let B := A.image m.star ∪ X
  have hb' : A.image m.star ⊆ B := subset_union_left
  refine ⟨B, ?_, (ha.image m.star).mono hb', hb', ?_, ?_⟩
  · intro T hT
    rcases mem_union.mp hT with h | h
    · obtain ⟨Z,hz,rfl⟩ := mem_image.mp h
      exact m.star_mem _ (hA hz)
    · obtain ⟨Z,hz,ht⟩ := mem_biUnion.mp (hX h)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact m.omit_mem _ (hA hz) _ hv
  · intro u hu
    rw [subset_maskInter, subset_maskInter]
    constructor
    · intro h Z hz
      exact ((m.star_lift Z (hA hz)).keeps u hu).mp
        (h _ (hb' (mem_image_of_mem _ hz)))
    · intro h T hT
      rcases mem_union.mp hT with hx | hx
      · obtain ⟨Z,hz,rfl⟩ := mem_image.mp hx
        exact (h Z hz).trans (m.star_lift Z (hA hz)).sub
      · obtain ⟨Z,hz,ht⟩ := mem_biUnion.mp (hX hx)
        obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
        exact (h Z hz).trans (m.omit_lift Z (hA hz) v hv).sub
  · intro u hu hmiss
    refine Eq.trans (congrArg (fun z : Node Ω => dec u (kids (kids C u) z)) ?_)
      (hdec ⟨u,hu⟩ ((hactive _).mpr hmiss))
    ext i
    rw [mem_maskInter, Control.mem_meet, hb, mem_maskInter]
    exact forall_mem_union

end Six.MaskTower
