module

public import LPTLCT.Upper.Rail.Color

@[expose] public section

section

noncomputable section

namespace PolyRail

open Finset LargeTransversals.Upper.Rail
open scoped Classical

/-!
## Reading the boxes on the rail

The two chosen marks of each box are consecutive in the selected order.
Inside a hidden cell, both cuts immediately surrounding that pair are
odd. Their colour tests identify the colours of the two marks. The
abstract path through the hidden boxes then identifies the colours at
each visible box too.
-/

namespace Weaving

variable {I : Type} [Fintype I] [DecidableEq I] {h d L : ℕ}
    {z : I × Fin h → ℕ} {T : Table z L d}

def jumps (A : Lines T) : Finset I := T.jumps \ A.visible

def used (A : Lines T) : Finset I := A.active ∪ jumps A

def group (A : Lines T) (x : I × Fin 2) : Box I := A.port x.1 x.2

def take (A : Lines T) (i : I) (a : Fin 2) : Fin h :=
  if i ∈ A.active then T.mark (A.port i a) i else
  if a = 0 then T.low i else T.high i

def loc (A : Lines T) (x : I × Fin 2) : ℕ := z (x.1,take A x.1 x.2)

def pair (A : Lines T) (b : Box I) : Finset (I × Fin 2) :=
  (tokens A.active).filter fun x => group A x = b

variable {A : Lines T} {i : I} {x y : I × Fin 2} {b : Box I}

theorem off (hi : i ∈ T.jumps) : i ∉ A.active :=
  fun ha => Finset.disjoint_left.mp T.disjoint (A.sub ha) hi

theorem loc_active (hx : x ∈ tokens A.active) :
    loc A x = z (x.1,T.mark (group A x) x.1) :=
  congrArg (fun a => z (x.1,a)) (ite_eq_left (mem_tokens.mp hx))

theorem loc_low (A : Lines T) (hi : i ∈ T.jumps) :
    loc A (i,0) = z (i,T.low i) := by
  simp [loc,take,off (A := A) hi]

theorem loc_high (A : Lines T) (hi : i ∈ T.jumps) :
    loc A (i,1) = z (i,T.high i) := by
  simp [loc,take,off (A := A) hi]

theorem incident (hx : x ∈ tokens A.active) :
    group A x ∈ A.boxes ∧ x.1 ∈ (group A x).2 :=
  A.incident _ (mem_tokens.mp hx) _

theorem inside (hx : x ∈ tokens A.active) :
    z ((group A x).1,T.low (group A x).1) < loc A x ∧
    loc A x < z ((group A x).1,T.high (group A x).1) := by
  rw [loc_active hx]
  exact T.inside _ (A.kept (incident hx).1) _ (incident hx).2

theorem distinct (hi : i ∈ used A) : Function.Injective (take A i) := by
  rcases mem_union.mp hi with ha | hj
  · intro a a' eq
    simp only [take,ite_eq_left ha] at eq
    by_contra bad
    have n := (A.inj _ ha).ne bad
    obtain ⟨hb,hb'⟩ := A.incident _ ha a
    obtain ⟨hc,hc'⟩ := A.incident _ ha a'
    rcases T.separate _ (A.kept hb) _ (A.kept hc) n with h | h <;>
      exact (h i hb' i hc').ne (by rw [eq])
  have jt := (mem_sdiff.mp hj).1
  have ne : T.low i ≠ T.high i :=
    fun e => (T.order _ jt).ne (by rw [e])
  intro a a'
  fin_cases a <;> fin_cases a' <;> simp [take,off (A := A) jt,ne,ne.symm]

theorem loc_inj (hz : Function.Injective z) (A : Lines T) :
    Set.InjOn (loc A) ↑(tokens (used A)) := by
  rintro ⟨i,a⟩ hi ⟨j,a'⟩ _ eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj (hz eq)
  exact Prod.ext rfl (distinct (mem_tokens.mp hi) e)

theorem pair_two (hb : b ∈ A.boxes) : (pair A b).card = 2 := by
  have image : (pair A b).image Prod.fst =
      A.active.filter fun i => ∃ a, A.port i a = b := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨j,a⟩,hja,rfl⟩ := mem_image.mp hi
      obtain ⟨hj,e⟩ := mem_filter.mp hja
      exact mem_filter.mpr ⟨mem_tokens.mp hj, a, e⟩
    intro hi
    obtain ⟨ha,a,e⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨(i,a),mem_filter.mpr ⟨mem_tokens.mpr ha,e⟩,rfl⟩
  have inj : Set.InjOn (Prod.fst : I × Fin 2 → I) ↑(pair A b) := by
    rintro ⟨i,a⟩ h ⟨j,a'⟩ h' (e : i = j)
    subst j
    obtain ⟨hi,e₁⟩ := mem_filter.mp h
    have e₂ := (mem_filter.mp h').2
    exact Prod.ext rfl (A.inj _ (mem_tokens.mp hi) (e₁.trans e₂.symm))
  rw [← card_image_of_injOn inj,image,A.two b hb]

/-- No box is split by the cut just before position `k`. -/
def Gap (A : Lines T) (k : ℕ) : Prop :=
  ∀ x ∈ tokens A.active, ∀ y ∈ tokens A.active, group A x = group A y →
    loc A x < k → loc A y < k

def Same (A : Lines T) (c : I → Prop) : Prop :=
  ∀ x ∈ tokens A.active, ∀ y ∈ tokens A.active, group A x = group A y →
    (c x.1 ↔ c y.1)

variable {k : ℕ} {c : I → Prop}

theorem count_marks (gap : Gap A k) (same : Same A c) :
    count (before (tokens A.active) (loc A) k) (fun x => c x.1) % 2 = 0 := by
  let M := before (tokens A.active) (loc A) k
  have maps : ∀ x ∈ M, group A x ∈ A.boxes :=
    fun _ hx => (incident (mem_before.mp hx).1).1
  rw [count,← sum_fiberwise_of_maps_to (g := group A) maps]
  apply LargeTransversals.Upper.Rail.even_sum
  intro b hb
  let F := M.filter fun x => group A x = b
  change count F (fun x => c x.1) % 2 = 0
  have even : F.card % 2 = 0 := by
    rcases F.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · simp [e]
    obtain ⟨ht,hg⟩ := mem_filter.mp hx
    obtain ⟨ha,hl⟩ := mem_before.mp ht
    have e : F = pair A b := by
      ext y
      simp only [F,M,pair,mem_filter,mem_before]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,gap x ha y h.1 (hg.trans h.2.symm) hl⟩,h.2⟩⟩
    rw [e,pair_two hb]
  apply constant_even even
  intro x hx y hy
  obtain ⟨hx',e⟩ := mem_filter.mp hx
  obtain ⟨hy',e'⟩ := mem_filter.mp hy
  exact same x (mem_before.mp hx').1 y (mem_before.mp hy').1 (e.trans e'.symm)

def earlier (A : Lines T) (k : ℕ) : Finset I :=
  (jumps A).filter fun j => z (j,T.high j) < k

theorem jump_prefix (A : Lines T) (hi : i ∈ T.jumps) (lo : z (i,T.low i) < k)
    (high : k ≤ z (i,T.high i)) :
    before (tokens (jumps A)) (loc A) k =
      if i ∈ A.visible then tokens (earlier A k)
      else insert (i,0) (tokens (earlier A k)) := by
  have eq : before (tokens (jumps A)) (loc A) k =
      tokens (earlier A k) ∪ (({(i,0)} : Finset (I × Fin 2)).filter fun _ => i ∉ A.visible) := by
    ext ⟨j,a⟩
    simp only [mem_before,mem_union,mem_tokens,earlier,mem_filter,mem_singleton,
      Prod.mk.injEq]
    by_cases e : j = i
    · subst j
      fin_cases a <;> simp [jumps,hi,loc_low A hi,loc_high A hi,lo,high.not_gt]
    by_cases hj : j ∈ jumps A
    · have jt := (mem_sdiff.mp hj).1
      have lt := T.order j jt
      have iff : loc A (j,a) < k ↔ z (j,T.high j) < k := by
        fin_cases a
        · change loc A (j,0) < k ↔ _
          rw [loc_low A jt]
          rcases T.apart _ jt _ hi e with l | l <;> omega
        exact (loc_high A jt) ▸ Iff.rfl
      simp [iff,e]
    simp [e,hj]
  by_cases hv : i ∈ A.visible <;> simp [eq,hv]

/-- The only possible unmatched end at a cut between boxes inside cell
`i` is the low end of the jump of `i` itself. -/
theorem count_before (hi : i ∈ T.jumps) (lo : z (i,T.low i) < k)
    (high : k ≤ z (i,T.high i)) (gap : Gap A k) (same : Same A c) :
    count (before (tokens (used A)) (loc A) k) (fun x => c x.1) % 2 =
      bit (i ∉ A.visible ∧ c i) := by
  have split : before (tokens (used A)) (loc A) k =
      before (tokens A.active) (loc A) k ∪ before (tokens (jumps A)) (loc A) k := by
    ext x
    simp only [mem_before,mem_tokens,used,mem_union,or_and_right]
  have dis : Disjoint (before (tokens A.active) (loc A) k)
      (before (tokens (jumps A)) (loc A) k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact off (mem_sdiff.mp (mem_tokens.mp (mem_before.mp hx').1)).1
      (mem_tokens.mp (mem_before.mp hx).1)
  have add : count (before (tokens (used A)) (loc A) k) (fun x => c x.1) =
      count (before (tokens A.active) (loc A) k) (fun x => c x.1) +
      count (before (tokens (jumps A)) (loc A) k) (fun x => c x.1) := by
    rw [split,count,count,count,sum_union dis]
  have even := count_marks gap same
  rw [add,jump_prefix A hi lo high]
  by_cases hv : i ∈ A.visible
  · rw [ite_eq_left hv,count_tokens,bit_neg (fun h => h.1 hv)]
    omega
  have fresh : (i,0) ∉ tokens (earlier A k) := by simp [earlier,high.not_gt]
  rw [ite_eq_right hv,count_insert fresh,count_tokens]
  simp only [hv,not_false_eq_true,true_and]
  have := bit_mod (c i)
  omega

theorem card_before (hi : i ∈ T.jumps) (lo : z (i,T.low i) < k)
    (high : k ≤ z (i,T.high i)) (gap : Gap A k) :
    (before (tokens (used A)) (loc A) k).card % 2 = bit (i ∉ A.visible) := by
  have same : Same A (fun _ => True) := fun _ _ _ _ _ => Iff.rfl
  simpa [count] using count_before hi lo high gap same

theorem gap_low (A : Lines T) (hi : i ∈ T.jumps) :
    Gap A (z (i,T.low i)+1) := by
  intro x hx y hy e lt
  have lx := (inside hx).1
  have ry := (inside hy).2
  rw [← e] at ry
  by_cases eq : (group A x).1 = i
  · rw [eq] at lx
    omega
  have jt := T.jump _ (A.kept (incident hx).1)
  have ord := T.order _ hi
  rcases T.apart _ jt _ hi eq with l | l <;> omega

theorem separate {u v : I × Fin 2} (hx : x ∈ tokens A.active) (hy : y ∈ tokens A.active)
    (hu : u ∈ tokens A.active) (hv : v ∈ tokens A.active)
    (xy : group A x = group A y) (uv : group A u = group A v)
    (ne : group A x ≠ group A u) : loc A x < loc A u ∨ loc A v < loc A y := by
  have iy := (incident hy).2
  have iv := (incident hv).2
  rw [← xy] at iy
  rw [← uv] at iv
  rw [loc_active hx,loc_active hu,loc_active hv,loc_active hy,← xy,← uv]
  rcases T.separate _ (A.kept (incident hx).1) _ (A.kept (incident hu).1) ne with h | h
  · exact Or.inl (h _ (incident hx).2 _ (incident hu).2)
  exact Or.inr (h _ iy _ iv)

theorem gap_box (eq : pair A b = {x,y}) (lt : loc A x < loc A y) :
    Gap A (loc A x) := by
  have fx : x ∈ pair A b := by simp [eq]
  obtain ⟨hx,xb⟩ := mem_filter.mp fx
  intro u hu v hv e l
  have ne : group A u ≠ group A x := by
    intro bad
    have hit : u ∈ pair A b := mem_filter.mpr ⟨hu,bad.trans xb⟩
    rw [eq,mem_insert,mem_singleton] at hit
    rcases hit with rfl | rfl <;> omega
  exact (separate hv hu hx hx e.symm rfl (e ▸ ne)).resolve_right l.asymm

theorem active_used (hx : x ∈ tokens A.active) : x ∈ tokens (used A) :=
  mem_tokens.mpr (mem_union_left _ (mem_tokens.mp hx))

theorem jump_outside (hx : x ∈ tokens A.active) (hy : y ∈ tokens A.active)
    (xy : group A x = group A y) (hi : i ∈ T.jumps) (a : Fin 2) :
    loc A (i,a) < loc A x ∨ loc A y < loc A (i,a) := by
  have lx := (inside hx).1
  have ry := (inside hy).2
  rw [← xy] at ry
  by_cases eq : (group A x).1 = i
  · rw [eq] at lx ry
    fin_cases a
    · exact Or.inl ((loc_low A hi).trans_lt lx)
    exact Or.inr (ry.trans_eq (loc_high A hi).symm)
  have jt := T.jump _ (A.kept (incident hx).1)
  have ord := T.order _ hi
  fin_cases a
  · change loc A (i,0) < loc A x ∨ loc A y < loc A (i,0)
    rw [loc_low A hi]
    rcases T.apart _ jt _ hi eq with l | l <;> omega
  change loc A (i,1) < loc A x ∨ loc A y < loc A (i,1)
  rw [loc_high A hi]
  rcases T.apart _ jt _ hi eq with l | l <;> omega

/-- The two marks of a box are consecutive among all chosen ends. -/
theorem consecutive (eq : pair A b = {x,y}) :
    ∀ t ∈ tokens (used A), t ≠ x → t ≠ y → loc A t < loc A x ∨ loc A y < loc A t := by
  obtain ⟨hx,xb⟩ := mem_filter.mp (show x ∈ pair A b by simp [eq])
  obtain ⟨hy,yb⟩ := mem_filter.mp (show y ∈ pair A b by simp [eq])
  intro t ht nx ny
  rcases mem_union.mp (mem_tokens.mp ht) with ha | hj
  · have he : t ∈ tokens A.active := mem_tokens.mpr ha
    have ne : group A t ≠ group A x := by
      intro bad
      have hit : t ∈ pair A b := mem_filter.mpr ⟨he,bad.trans xb⟩
      simp [eq,nx,ny] at hit
    exact separate he he hx hy rfl (xb.trans yb.symm) ne
  exact jump_outside hx hy (xb.trans yb.symm) (mem_sdiff.mp hj).1 t.2

variable {start : Prop}

theorem initial (A : Lines T) (k : ℕ) :
    First (tokens (used A)) (loc A) (before (tokens (used A)) (loc A) k) := by
  refine ⟨fun _ h => (mem_before.mp h).1,?_⟩
  intro x hx y hy ny
  exact (mem_before.mp hx).2.trans_le
    (le_of_not_gt (fun l => ny (mem_before.mpr ⟨hy,l⟩)))

/-- With an odd initial count the two colours agree. With even initial
counts for the marks and for the colour, the first mark agrees with the start. -/
theorem pair_test (test : Tester (used A) (loc A) c start)
    (eq : pair A b = {x,y}) (lt : loc A x < loc A y) :
    let Q := before (tokens (used A)) (loc A) (loc A x)
    (Q.card % 2 = 1 → (c x.1 ↔ c y.1)) ∧
    (Q.card % 2 = 0 → count Q (fun t => c t.1) % 2 = 0 → (c x.1 ↔ start)) := by
  intro Q
  have hx := active_used (mem_filter.mp (show x ∈ pair A b by simp [eq])).1
  have hy := active_used (mem_filter.mp (show y ∈ pair A b by simp [eq])).1
  have nx : x ∉ Q := fun h => lt_irrefl _ (mem_before.mp h).2
  have ny : y ∉ insert x Q := by
    intro h
    rcases mem_insert.mp h with e | e
    · exact lt.ne (congrArg (loc A) e.symm)
    exact lt.asymm (mem_before.mp e).2
  have init : First (tokens (used A)) (loc A) Q := initial A (loc A x)
  have two : ∀ t ∈ tokens (used A), t ∉ insert x Q → t ≠ y → loc A y < loc A t := by
    intro t ht nt n
    exact (consecutive eq t ht (fun e => nt (mem_insert.mpr (Or.inl e))) n).resolve_left
      (fun l => nt (mem_insert_of_mem (mem_before.mpr ⟨ht,l⟩)))
  have one : First (tokens (used A)) (loc A) (insert x Q) := by
    refine ⟨insert_subset hx init.sub,?_⟩
    intro t ht u hu nu
    rcases mem_insert.mp ht with rfl | h
    · by_cases e : u = y
      · exact e.symm ▸ lt
      exact lt.trans (two u hu nu e)
    exact init.lt _ h u hu (fun h => nu (mem_insert_of_mem h))
  have both : First (tokens (used A)) (loc A) (insert y (insert x Q)) := by
    refine ⟨insert_subset hy one.sub,?_⟩
    intro t ht u hu nu
    have miss : u ∉ insert x Q := fun h => nu (mem_insert_of_mem h)
    rcases mem_insert.mp ht with rfl | h
    · exact two _ hu miss (fun e => nu (mem_insert.mpr (Or.inl e)))
    exact one.lt _ h u hu miss
  constructor
  · intro odd
    have a := test _ init odd
    have d := test _ both (by rw [card_insert_of_notMem ny,card_insert_of_notMem nx]; omega)
    rw [count_insert ny,count_insert nx] at d
    apply bit_sum_even.mp
    omega
  intro even zero
  have a := test _ one (by rw [card_insert_of_notMem nx]; omega)
  rw [count_insert nx] at a
  apply bit_equal.mp
  have := bit_mod (c x.1)
  omega

theorem ordered (hz : Function.Injective z) (hb : b ∈ A.boxes) :
    ∃ x y, pair A b = {x,y} ∧ loc A x < loc A y := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (pair_two hb)
  have hx := active_used (mem_filter.mp (show x ∈ pair A b by simp [eq])).1
  have hy := active_used (mem_filter.mp (show y ∈ pair A b by simp [eq])).1
  rcases lt_or_gt_of_ne (fun e => ne (loc_inj hz A hx hy e)) with lt | lt
  · exact ⟨x,y,eq,lt⟩
  exact ⟨y,x,eq.trans (pair_comm x y),lt⟩

theorem box_bounds (eq : pair A b = {x,y}) :
    z (b.1,T.low b.1) < loc A x ∧ loc A x ≤ z (b.1,T.high b.1) := by
  obtain ⟨hx,xb⟩ := mem_filter.mp (show x ∈ pair A b by simp [eq])
  obtain ⟨lo,high⟩ := inside hx
  rw [xb] at lo high
  exact ⟨lo,high.le⟩

theorem hidden (hz : Function.Injective z) (test : Tester (used A) (loc A) c start)
    (hb : b ∈ A.boxes) (hid : b.1 ∉ A.visible) :
    Constant (pair A b) (fun t => c t.1) := by
  obtain ⟨x,y,eq,lt⟩ := ordered hz hb
  obtain ⟨lo,high⟩ := box_bounds eq
  have odd := card_before (T.jump _ (A.kept hb)) lo high (gap_box eq lt)
  rw [bit_pos hid] at odd
  have e := (pair_test test eq lt).1 odd
  intro t ht u hu
  simp only [eq,mem_insert,mem_singleton] at ht hu
  rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> tauto

theorem same_of_test (hz : Function.Injective z) (test : Tester (used A) (loc A) c start) :
    Same A c := by
  have imp := A.flat c (by
    intro i hi j hj a a' e hid
    have hb := (A.incident i hi a).1
    have left : (i,a) ∈ pair A (A.port i a) := mem_filter.mpr ⟨mem_tokens.mpr hi,rfl⟩
    have right : (j,a') ∈ pair A (A.port i a) := mem_filter.mpr ⟨mem_tokens.mpr hj,e.symm⟩
    exact (hidden hz test hb hid _ left _ right).mp)
  intro x hx y hy e
  exact ⟨imp _ (mem_tokens.mp hx) _ (mem_tokens.mp hy) _ _ e,
    imp _ (mem_tokens.mp hy) _ (mem_tokens.mp hx) _ _ e.symm⟩

theorem visible (hz : Function.Injective z) (test : Tester (used A) (loc A) c start)
    (same : Same A c) (hb : b ∈ A.boxes) (vis : b.1 ∈ A.visible) :
    ∀ t ∈ pair A b, c t.1 ↔ start := by
  obtain ⟨x,y,eq,lt⟩ := ordered hz hb
  obtain ⟨lo,high⟩ := box_bounds eq
  have jt := T.jump _ (A.kept hb)
  have gap := gap_box eq lt
  have even := card_before jt lo high gap
  have zero := count_before jt lo high gap same
  rw [bit_neg (fun h => h vis)] at even
  rw [bit_neg (fun h => h.1 vis)] at zero
  have e := (pair_test test eq lt).2 even zero
  intro t ht
  obtain ⟨ha,tb⟩ := mem_filter.mp ht
  obtain ⟨hx,xb⟩ := mem_filter.mp (show x ∈ pair A b by simp [eq])
  exact (same t ha x hx (tb.trans xb.symm)).trans e

theorem all_active (hz : Function.Injective z) (test : Tester (used A) (loc A) c start)
    (same : Same A c) : ∀ i ∈ A.active, c i ↔ start := by
  refine A.reaches (fun i => c i ↔ start) ?_ ?_
  · intro i hi a vis
    exact visible hz test same (A.incident i hi a).1 vis (i,a)
      (mem_filter.mpr ⟨mem_tokens.mpr hi,rfl⟩)
  intro i hi j hj a a' e _ h
  exact (same (j,a') (mem_tokens.mpr hj) (i,a) (mem_tokens.mpr hi) e.symm).trans h

theorem all_jumps (test : Tester (used A) (loc A) c start) (same : Same A c)
    (hi : i ∈ jumps A) : c i ↔ start := by
  obtain ⟨jt,hid⟩ := mem_sdiff.mp hi
  have lo := Nat.lt_succ_self (z (i,T.low i))
  have high : z (i,T.low i)+1 ≤ z (i,T.high i) := T.order _ jt
  have gap := gap_low A jt
  have odd := card_before jt lo high gap
  rw [bit_pos hid] at odd
  have hit := test _ (initial A _) odd
  rw [count_before jt lo high gap same, and_iff_right hid] at hit
  exact bit_equal.mp hit

theorem assembled (hz : Function.Injective z) (A : Lines T) :
    LargeTransversals.Upper.Rail.Weave (used A) (loc A) := by
  intro c start test i hi
  have same := same_of_test hz test
  rcases mem_union.mp hi with ha | hj
  · exact all_active hz test same _ ha
  exact all_jumps test same hj

end Weaving

/-- Use all the active labels and all the hidden jumps. -/
theorem weave : PolyRail.Weave := by
  intro I _ _ h L d z hz T A
  refine ⟨⟨Weaving.used A,Weaving.take A,fun _ hi => Weaving.distinct hi,
    (Weaving.assembled hz A).woven⟩,?_⟩
  exact card_le_card (show A.active ⊆ Weaving.used A from subset_union_left)

end PolyRail

end

end

section

noncomputable section

/-!
# Repeated contacts on one rail

Each retained piece of a color class gives an excursion leading back
to the exposed box. A maximal disjoint collection must be large in
at least one class.
-/
namespace PolyRail
open Finset LargeTransversals.Upper.Rail

private theorem estimate {L d r s X Y : ℕ} (l : 1 ≤ L) (hd : d = 64*L)
    (mass : d*r ≤ 8*(r+L*r+d*X+d*Y))
    (left : X ≤ 4*d*s) (right : Y ≤ 4*d*s) :
    r ≤ 10^4*L*s := by
  have lower : r ≤ L*r := Nat.le_mul_of_pos_left _ l
  have a := Nat.mul_le_mul_left d left
  have b := Nat.mul_le_mul_left d right
  have size : (d-16*L)*r ≤ 64*d*d*s := by
    have base : d*r ≤ 16*L*r+64*d*d*s := by
      nlinarith only [lower,mass,a,b]
    rw [Nat.sub_mul]
    omega
  have final : L*r ≤ L*(10^4*L*s) := by
    rw [hd,show 64*L - 16*L = 48*L by omega] at size
    nlinarith only [size,Nat.zero_le (L*L*s)]
  exact Nat.le_of_mul_le_mul_left final l

variable {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ}
    {T : Table z L d}

theorem Painting.Selections.collect {a : Painting T} (P : a.Selections)
    (l : 1 ≤ L) (hd : d = 64*L) (upper : T.labels.card ≤ 2^L) :
    Nonempty (Lines T) := by
  have hd0 : 0 < 4*d := by omega
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c => (P.atColor c).tags.card)
    ⟨⟨0,hd0⟩,mem_univ _⟩
  let p := P.atColor c
  have size : P.labels.card ≤ 4*d*p.tags.card := by
    refine card_biUnion_le.trans ((sum_le_sum hc).trans ?_)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have size' : P.boxes.card ≤ 4*d*p.tags.card := by
    refine card_biUnion_le.trans ?_
    simp_rw [Pack.size]
    refine (sum_le_sum hc).trans ?_
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  refine ⟨⟨p.tags,a.visible c,p.boxes,p.port,?_,P.sub c,?_,p.inj,p.two,p.flat,p.reaches,
    estimate l hd (P.account upper) size size'⟩⟩
  · intro i hi
    obtain ⟨hb,hit⟩ := p.incident i hi 0
    exact T.sub _ (P.sub c hb) (a.sub _ (P.sub c hb) hit)
  · intro i hi t
    obtain ⟨hb,hit⟩ := p.incident i hi t
    exact ⟨hb,a.sub _ (P.sub c hb) hit⟩

theorem makeLines : MakeLines := by
  intro I _ _ h L d z l hd bounds hh T
  obtain ⟨a⟩ := paint (by omega) T
  obtain ⟨p⟩ := a.select
  exact p.collect l hd (T.num.trans (T.upper.trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < h)).trans bounds)))

theorem manyPattern : ManyPattern := by
  intro I _ _ h L z inj l large count
  rcases makeTable z inj l large count with yes | more
  · exact yes
  obtain ⟨T⟩ := more
  have hh : 2 ≤ h := by
    have := Nat.pow_le_pow_left l 2
    omega
  obtain ⟨A⟩ := makeLines l rfl count hh T
  obtain ⟨p,hp⟩ := weave inj T A
  refine ⟨p,T.scale.trans ((Nat.mul_le_mul_left L A.many).trans ?_)⟩
  calc
    _ = 10^4*L^2*A.active.card := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp

end PolyRail

end

end
