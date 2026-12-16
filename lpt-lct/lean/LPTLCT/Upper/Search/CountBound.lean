module

public import LPTLCT.Upper.Search.ClearAccount
public import LPTLCT.Upper.Search.FormBound

@[expose] public section

section

noncomputable section

/-! # Selecting a common terminal set and low-cost surviving rows -/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {q loss volume : ℕ}

/-- All counts and tests include the tags of retired labels. The time
is selected before choosing the common terminal matching. -/
theorem solve : Goal A F B r q loss volume := by
  intro fam budget test fits
  obtain ⟨d,lo,hd,front⟩ := slice budget test (Clear.slots_rate budget test) fits.time
  obtain ⟨pool,cap⟩ := capture budget test hd
  have cost := cut_sum budget test hd cap (Clear.ordinary_rate budget test hd cap) front
  obtain ⟨K,active,enough,small,size,leave⟩ := prune fam budget test fits _ d cost
  refine ⟨⟨d,lo,hd,pool,cap.contacts,cap.sparse,?_,K,active,enough,cut A d pool,small,size,
    fun i _ => ban_subset A d pool i,fun _ hi => issued test.safe.toRecorded (active hi),
    fun i _ => free test hd pool i,?_,leave⟩⟩
  · intro x hx j
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp (cap.contacts hx)
    exact test.safe.contact_out hd h j
  · exact fun _ hi _ hu _ adj => border test hd (active hi) hu adj pool

/-- Direct entry from the search invariants and the first-arrival
estimate. The latter is applied to a set of actual offers. -/
theorem solve_of_bound (fam : Intersecting F) (budget : Budget C F B r)
    (safe : A.Safe B.walls)
    (split : Clear.Cuts A.points C.block C.slot (C.labels.biUnion B.walls))
    (none : ∀ e ∈ A.occupied, e.2 ∉ B.pref)
    (bound : Bound A B r)
    (exterior : ∀ d < C.T, (A.active.biUnion fun i => off A i d).card ≤ r.wall)
    (fits : r.Fits q loss volume) : Nonempty (Solution A F r q loss volume) :=
  solve fam budget (tests_of_bound budget safe split none bound exterior) fits

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Coordinate changes for the physical supports
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Shape

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g i x n : ℕ}
    {rev ini : Bool}

theorem align_length (eq : t = if rev then base.reverse else base) :
    t.p.length = base.p.length := by
  cases rev
  · change t = base at eq
    subst t
    rfl
  · change t = base.reverse at eq
    subst t
    exact Walk.length_reverse _

theorem align_vert (eq : t = if rev then base.reverse else base) (x : ℕ) :
    base.p.getVert (Pattern.flip rev base.p.length x) = t.p.getVert x := by
  cases rev
  · change t = base at eq
    subst t
    rfl
  · change t = base.reverse at eq
    subst t
    exact (Walk.getVert_reverse base.p x).symm

theorem double_flip (rev ini : Bool) (hx : x ≤ n) :
    Pattern.flip (sight ini rev) n (view ini n x) = Pattern.flip rev n x := by
  cases ini <;> cases rev <;> simp [sight,view,Pattern.flip,Nat.sub_sub_self hx]

theorem turn_coord (eq : t = if rev then base.reverse else base) (ini : Bool)
    (hx : x ≤ t.p.length) :
    Pattern.flip (sight ini rev) base.p.length (view ini t.p.length x) =
      Pattern.flip rev base.p.length x := by
  rw [align_length eq] at hx ⊢
  exact double_flip _ _ hx

theorem turn_vert (eq : t = if rev then base.reverse else base) (ini : Bool)
    (hx : x ≤ t.p.length) :
    base.p.getVert (Pattern.flip (sight ini rev) base.p.length (view ini t.p.length x)) =
      t.p.getVert x := by
  rw [turn_coord eq ini hx,align_vert eq]

theorem turn_band (eq : t = if rev then base.reverse else base) (ini : Bool)
    (hi : i ≤ t.p.length) (hl : (W i).lo ≤ t.p.length) (hr : (W i).hi ≤ t.p.length) :
    Form.reflectBand (sight ini rev) base.p.length
      (windows ini t.p.length W (view ini t.p.length i)) = band base rev W i := by
  rw [windows_view ini W hi]
  unfold Form.reflectBand
  dsimp only
  rw [turn_coord eq ini hi,turn_coord eq ini hl,turn_coord eq ini hr]
  rfl

theorem flip_inj (rev : Bool) (hx : x ≤ n) (hi : i ≤ n) :
    Pattern.flip rev n x = Pattern.flip rev n i ↔ x = i :=
  ⟨fun h => (Pattern.flip_flip rev hx).symm.trans
    ((congrArg (Pattern.flip rev n) h).trans (Pattern.flip_flip rev hi)), congrArg _⟩

theorem flip_card (rev : Bool) {X : Finset ℕ} (hx : ∀ x ∈ X, x ≤ n) :
    (X.image (Pattern.flip rev n)).card = X.card := by
  apply card_image_of_injOn
  exact fun _ h _ h' => (flip_inj _ (hx _ h) (hx _ h')).mp

theorem reflected_twice (rev dir : Bool) {b : Inherit.Band}
    (hn : b.hi ≤ n) (hd : b.Directed dir) :
    Form.reflectBand rev n (Form.reflectBand rev n b) = b := by
  have hr : b.root ≤ n := (le_max_left _ _).trans hn
  have hl : b.last ≤ n := (le_max_right _ _).trans hn
  have hp : b.port ≤ n := by
    cases dir <;> simp only [Inherit.Band.Directed, Bool.false_eq_true, ite_false,ite_true] at hd <;>
      omega
  simp only [Form.reflectBand,Pattern.flip_flip rev hr,Pattern.flip_flip rev hl,
    Pattern.flip_flip rev hp]

theorem reflected_direction (rev : Bool) {b : Inherit.Band} (hn : b.hi ≤ n)
    (hd : b.Directed rev) : (Form.reflectBand (!rev) n b).Directed true := by
  cases rev <;> simp [Form.reflectBand,Pattern.flip,Inherit.Band.Directed,Inherit.Band.hi]
    at hd hn ⊢ <;> omega

theorem reflected_width (rev : Bool) {b : Inherit.Band} (hn : b.hi ≤ n) :
    (Form.reflectBand rev n b).hi - (Form.reflectBand rev n b).lo = b.hi - b.lo := by
  cases rev <;> simp [Form.reflectBand,Pattern.flip,Inherit.Band.lo,Inherit.Band.hi] at hn ⊢
  omega

theorem reflected_hi (rev : Bool) {b : Inherit.Band} (hn : b.hi ≤ n) :
    (Form.reflectBand rev n b).hi ≤ n := by
  exact max_le (Pattern.flip_le rev ((le_max_left _ _).trans hn))
    (Pattern.flip_le rev ((le_max_right _ _).trans hn))

theorem in_reflected (rev : Bool) {b : Inherit.Band} (h : x ∈ b.points) :
    Pattern.flip rev n x ∈ (Form.reflectBand rev n b).points := by
  cases rev <;> simp [Form.reflectBand,Pattern.flip,Inherit.Band.points,
    Inherit.Band.lo,Inherit.Band.hi] at h ⊢ <;> omega

theorem on_area {frame : Inherit.Frame base} {X : Finset ℕ} {b : ℕ → Inherit.Band}
    {R : ℕ → Finset V} (held : Form.Areas base frame D rev X b R) (hi : i ∈ X)
    (h : x ∈ (b i).points) :
    base.p.getVert (Pattern.flip rev base.p.length x) ∈ R i := by
  obtain ⟨lo,hr⟩ := mem_Icc.mp (in_reflected (n := base.p.length) rev h)
  exact held.held _ hi (base.mem_span.mpr ⟨_,lo,hr,rfl⟩)

theorem on_area_unique {X : Finset ℕ} {R : ℕ → Finset V} {z : V}
    (apart : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (R i) (R j)) :
    (X.filter fun i => z ∈ R i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  by_contra ne
  exact Finset.disjoint_left.mp (apart i a j c ne) b d

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Distinct first arrivals in comparison coordinates

This step supplies the blocked word estimate with its actual
distinctness and positional hypotheses. An occupied block receives
at most one start exclusion because every base is a singleton.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Shape

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g d cap k i j x y b : ℕ}
    {frame : Inherit.Frame base} {old : Previous V} {ini rev : Bool} {M : Form.Edges}

theorem mem_starters : i ∈ starters C W ini b ↔ i ∈ Active C ini ∧
    ∃ x ∈ (windows ini t.p.length W i).points, grid ini t.p.length C.block x = b := by
  classical
  exact mem_filter

theorem active_le {x : ℕ} (h : Core C B W g) (hx : x ∈ Active C ini) : x ≤ t.p.length := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact view_le _ (h.root_le hi)

theorem height (h : Core C B W g) (hi : i ∈ C.labels) : i ≤ (W i).hi :=
  (h.forward _ hi).le.trans (h.bounds _ hi).1

theorem entry_bounds (h : Core C B W g) (first : ∀ e ∈ M, First A B e) :
    ∀ e ∈ M, e.1 ≤ t.p.length ∧ e.2 ≤ t.p.length := by
  rintro ⟨i,x⟩ he
  exact ⟨h.root_le (first _ he).label,(first _ he).length⟩

theorem current_apart (h : Core C B W g) (rec : A.Recorded) :
    ∀ x ∈ Active C ini, ∀ y ∈ Active C ini, x ≠ y →
      Disjoint (current A W ini x) (current A W ini y) := by
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  unfold current
  rw [view_view ini (h.root_le hi),view_view ini (h.root_le hj)]
  exact h.separate rec hi hj (fun e => ne (congrArg _ e))

namespace Geometry
variable (q : Geometry C B W g d cap k)
include q

theorem name_fixed (hi : i ∈ Active C ini) :
    grid ini t.p.length C.block i = i := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact grid_fixed _ (q.toCore.root_le ha) (q.single _ ha)

theorem start_locate (hi : i ∈ starters C W ini b) :
    ∃ a ∈ C.labels, i = view ini t.p.length a ∧
      ∃ x, a ≤ x ∧ x ≤ (W a).hi ∧ grid ini t.p.length C.block (view ini t.p.length x) = b := by
  obtain ⟨act,x,hx,eq⟩ := mem_starters.mp hi
  have le := (mem_Icc.mp hx).2.trans ((windows_bands ini q.toCore q.narrow).within _ act)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp act
  have h := (windows_mem ini (q.toCore.root_le ha) (q.bounds _ ha).2
    (height q.toCore ha) (view_le ini le)).mp (by rw [view_view ini le]; exact hx)
  exact ⟨a,ha,rfl,_,h.1,h.2,by rw [view_view ini le]; exact eq⟩

theorem split_starts (hi : i ∈ C.labels) (hj : j ∈ C.labels)
    (_xx : i ≤ x) (hi' : x ≤ (W i).hi) (yy : j ≤ y) (hj' : y ≤ (W j).hi)
    (same : C.block x = C.block y) : ¬ i < j := by
  intro lt
  have before := hi'.trans_lt (q.separation _ hi _ hj lt)
  exact before.ne (q.single j hj x (hi'.trans (q.bounds _ hi).2)
    (q.convex x j y before.le yy (hj'.trans (q.bounds _ hj).2) same))

theorem starts_le (ini : Bool) (b : ℕ) : (starters C W ini b).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨a,ha,rfl,x,xa,xb,ex⟩ := q.start_locate hi
  obtain ⟨c,hc,rfl,y,ya,yb,ey⟩ := q.start_locate hj
  have e := (grid_eq ini (xb.trans (q.bounds _ ha).2)
    (yb.trans (q.bounds _ hc).2)).mp (ex.trans ey.symm)
  exact congrArg _ (le_antisymm (le_of_not_gt (q.split_starts hc ha ya yb xa xb e.symm))
    (le_of_not_gt (q.split_starts ha hc xa xb ya yb e)))

end Geometry

namespace Stage
variable (st : Stage C B W g base frame old ini rev d cap k)
include st

theorem root_rank :
    Set.InjOn (scene A W base frame old ini rev).detour
      (previousRoots ini (Active C ini) old : Set ℕ) := by
  have bd : ∀ p ∈ previousRoots ini (Active C ini) old, p ≤ base.p.length := by
    intro p hp
    rw [← align_length st.reading]
    by_cases initial : ini = true
    · have eq : previousRoots ini (Active C ini) old = Active C ini :=
        ite_eq_left initial
      exact active_le st.toCore (eq ▸ hp)
    · have left : ini = false := Bool.eq_false_iff.mpr initial
      have eq : previousRoots ini (Active C ini) old = (Active C ini).biUnion old.parents :=
        ite_eq_right initial
      have h := st.bands left
      exact (h.root _ (eq ▸ hp)) ▸ (le_max_left _ _).trans (h.within _ (eq ▸ hp))
  intro x hx y hy e
  exact (flip_inj (sight ini rev) (bd x hx) (bd y hy)).mp
    (frame.distinct (st.roots x hx) (st.roots y hy) e)

theorem ready : Form.Ready (scene A W base frame old ini rev) (Active C ini) k 1 ini := by
  cases ini
  · refine ⟨st.sectors rfl,st.options rfl,?_,st.root_rank⟩
    intro p hp
    have h := st.bands rfl
    have le : p ≤ t.p.length := by
      rw [← h.root p hp]
      exact (le_max_left _ _).trans (h.within _ hp)
    refine ⟨le.trans_lt st.length,?_⟩
    have e := grid_fixed false (view_le false le) (st.stationary rfl p hp)
    rw [view_view false le] at e
    exact e
  · exact st.root_rank

theorem distinct (rec : A.Recorded) (first : ∀ e ∈ M, First A B e)
    (ind : Independent C.block M) :
    Form.Distinct (scene A W base frame old ini rev) (Active C ini)
      (entries ini t.p.length M) k 1 := by
  have bd := entry_bounds st.toCore first
  have me := entries_independent ini bd ind
  refine ⟨?_,fun _ hx => (active_le st.toCore hx).trans_lt st.length,?_,
    fun _ _ => grid_le _ _ _ _,fun _ hx => st.toGeometry.name_fixed hx,
    grid_mono _ st.convex,me.1,me.2,fun _ _ => st.toGeometry.starts_le ini _,?_,?_⟩
  · intro e he
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp he
    exact mem_image_of_mem _ (first _ h).label
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (view_le _ (bd a ha).2).trans_lt st.length
  · intro e _
    exact on_area_unique (current_apart st.toCore rec)
  · intro e _
    cases ini
    · exact on_area_unique (st.past rfl).apart
    · exact Nat.zero_le _

end Stage
end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Populating a comparison with actual histories

The full territory of each label misses the preceding reservations.
The final position of a first arrival can be inside that territory
at the end of the search. Its earlier history still avoids the stop.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Shape

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g d cap k i j x y : ℕ}
    {frame : Inherit.Frame base} {old : Previous V} {ini rev : Bool} {M : Form.Edges}

theorem Core.safe_area {R : Finset V} (q : Core C B W g) (rec : A.Recorded)
    (miss : Disjoint P C.D) (wall : ∀ v ∈ R, v ∉ C.D → v ∈ C.stop)
    (free : Disjoint (t.span i (W i).hi) R) :
    Disjoint (area A W i) (C.D ∪ R) := by
  apply Finset.disjoint_left.mpr
  intro v ha hv
  rcases mem_area.mp ha with (h | ⟨z,⟨_,s,r⟩,rfl⟩) | ⟨own,_,_⟩
  · exact (mem_union.mp hv).elim (Finset.disjoint_left.mp miss (t.span_subset _ _ h))
      (Finset.disjoint_left.mp free h)
  · have reg := (q.toTerrain.range rec r).1
    have nd := Finset.disjoint_left.mp miss (t.mem z)
    exact reg.2.1 (wall _ ((mem_union.mp hv).resolve_left nd) nd)
  · obtain ⟨_,ns,op,_⟩ := rec.valid _ own
    exact ns (wall _ ((mem_union.mp hv).resolve_left op.1) op.1)

theorem Geometry.receiver_short (q : Geometry C B W g d cap k) (hx : x ≤ t.p.length)
    (hy : y ≤ t.p.length) (eq : C.block x = C.block y) (ini : Bool) :
    50 * (view ini t.p.length y - view ini t.p.length x) ≤ d := by
  have h : y - x ≤ g := by
    rcases le_total x y with h | h
    · exact q.short _ _ h hy eq
    · omega
  have h' : x - y ≤ g := by
    rcases le_total y x with b | b
    · exact q.short _ _ b hx eq.symm
    · omega
  refine (Nat.mul_le_mul_left 50 ?_).trans q.shortBlock
  cases ini <;> simp only [view,Pattern.flip,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true] <;> omega

namespace Stage
variable (st : Stage C B W g base frame old ini rev d cap k)
include st

theorem active_areas (rec : A.Recorded) :
    Form.Areas base frame C.D (sight ini rev) (Active C ini)
      (windows ini t.p.length W) (current A W ini) := by
  refine ⟨?_,current_apart st.toCore rec,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' := st.toCore.root_le hi
    have lim := st.bounds _ hi
    rw [turn_band st.reading ini hi' (lim.1.trans lim.2) lim.2,
      band_span st.reading (height st.toCore hi) lim.2]
    unfold current
    rw [view_view ini hi']
    exact fun _ hv => area_of_start hv
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    unfold current
    rw [view_view ini (st.toCore.root_le hi)]
    exact st.toCore.safe_area rec st.miss st.reserved (st.unreserved _ hi)

theorem apart_past (rec : A.Recorded) (left : ini = false) (hx : x ∈ Active C ini)
    (hp : i ∈ (Active C ini).biUnion old.parents) :
    Disjoint (current A W ini x) (old.area i) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  unfold current
  rw [view_view ini (st.toCore.root_le ha)]
  exact (st.toCore.safe_area rec st.miss (st.stopped left _ hp)
    (st.separate left _ ha _ hp)).mono_right subset_union_right

theorem no_old_tail (rec : A.Recorded)
    {job : Restore.Work (base.p.map (Splice.embed G))}
    (he : job.exterior = (outside A i).image (Splice.embed G)) :
    Form.OffTails base frame (sight ini rev) (previousRoots ini (Active C ini) old) job := by
  intro p hp v hv hm
  rw [he] at hm
  obtain ⟨u,hu,e⟩ := mem_image.mp hm
  obtain rfl := Sum.inl.inj e
  obtain ⟨own,np,_⟩ := outside_mem.mp hu
  obtain ⟨_,ns,op,_⟩ := rec.valid _ own
  exact ns (st.tails _ hp _ hv np op.1)

theorem live (rec : A.Recorded) (first : ∀ e ∈ M, First A B e) :
    Form.Live base frame C.D cap (scene A W base frame old ini rev)
      (Active C ini) (entries ini t.p.length M) ini (sight ini rev)
      (windows ini t.p.length W) old.anchors (current A W ini) old.area := by
  refine ⟨st.roots,fun _ _ => rfl,st.active_areas rec,st.past,?_,?_,?_,?_,st.gate⟩
  · exact fun left _ hx _ hp => st.apart_past rec left hx hp
  · exact fun _ _ _ hx h => mem_filter.mpr ⟨hx,h⟩
  · intro left e _ p hp hit
    unfold scene
    dsimp only
    rw [ite_eq_right (show ¬ ini = true by simp [left])]
    exact mem_filter.mpr ⟨hp,hit⟩
  · intro e he notin
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp he
    have f : First A B (i,x) := first _ hx
    have lim := st.bounds _ f.label
    have le := st.toCore.root_le f.label
    have ne : x ≠ (W i).lo := by
      intro e
      apply notin
      apply (windows_mem ini le lim.2 (height st.toCore f.label) f.length).mpr
      exact e.symm ▸ And.intro (st.forward _ f.label).le lim.1
    obtain ⟨job,ok⟩ := f.registered st.toCore rec st.reading ne (st.covered _ f.label)
    dsimp only
    rw [turn_band st.reading ini le (lim.1.trans lim.2) lim.2,turn_coord st.reading ini f.length]
    unfold current
    rw [view_view ini le]
    exact ⟨job,ok.toRegistered,ok.clear,st.no_old_tail rec ok.external⟩

theorem geometry (rec : A.Recorded) (first : ∀ e ∈ M, First A B e) :
    Shape.Geometry (scene A W base frame old ini rev) (Active C ini)
      (entries ini t.p.length M) ini base.p.length d (windows ini t.p.length W) old.anchors := by
  rw [← align_length st.reading]
  refine ⟨?_,?_,windows_bands ini st.toCore st.narrow,?_,st.bands,?_,?_⟩
  · intro e he
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp he
    exact view_le ini (first _ h).length
  · intro e he f hf eq
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨⟨j,y⟩,hy,rfl⟩ := mem_image.mp hf
    have a := (first _ hx).length
    have b := (first _ hy).length
    exact st.toGeometry.receiver_short a b ((grid_eq _ a b).mp eq) ini
  · exact fun e _ _ hx mem => mem_starters.mpr ⟨hx,e.2,mem,rfl⟩
  · intro left x hx p hp
    apply Finset.disjoint_left.mpr
    intro j h₁ h₂
    exact Finset.disjoint_left.mp (st.apart_past rec left hx hp)
      (on_area (st.active_areas rec) hx h₁) (on_area (st.past left) hp h₂)
  · intro left e _ p hp hit
    unfold scene
    dsimp only
    rw [ite_eq_right (show ¬ ini = true by simp [left])]
    exact mem_filter.mpr ⟨hp,on_area (st.past left) hp hit⟩

end Stage
end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# A search stage from a genuine parent supply

The comparison order is the order in which the older starts point
forwards. The support of a parent includes its original tail. The
associated history still avoids the tails of every sampled label.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {σ : ℕ} {t base : Track G P σ} {C : Config t} {frame : Inherit.Frame base}
    {B : Barriers} {W : ℕ → Window} {g d cap k : ℕ} {rev : Bool}
    {S : Inherit.Supply base frame D cap} {X : Finset ℕ} {p i : ℕ}

namespace Previous

theorem opt_bound (S : Inherit.Supply base frame D cap) (i : ℕ) :
    ∀ p ∈ S.parents i, p ≤ base.p.length :=
  fun _ hp => frame.valid _ (S.sampled (S.options _ hp))

theorem member (h : p ∈ (ofSupply S rev).parents i) :
    p ≤ base.p.length ∧ Pattern.flip (!rev) base.p.length p ∈
      S.parents (Pattern.flip (!rev) base.p.length i) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have le := opt_bound S _ _ hj
  rw [Pattern.flip_flip (!rev) le]
  exact ⟨Pattern.flip_le _ le,hj⟩

theorem pooled (h : p ∈ X.biUnion (ofSupply S rev).parents) :
    p ≤ base.p.length ∧ Pattern.flip (!rev) base.p.length p ∈ S.pool := by
  obtain ⟨i,_,hp⟩ := mem_biUnion.mp h
  exact ⟨(member hp).1,S.options _ (member hp).2⟩

theorem reflected (h : p ∈ X.biUnion (ofSupply S rev).parents) :
    Form.reflectBand (!rev) base.p.length ((ofSupply S rev).anchors p) =
      S.band (Pattern.flip (!rev) base.p.length p) := by
  have hp := (pooled h).2
  obtain ⟨dir,hd⟩ := S.aligned _ hp
  exact reflected_twice _ _ (S.length _ hp) hd

theorem past (S : Inherit.Supply base frame D cap) (rev : Bool) (X : Finset ℕ) :
    Form.Areas base frame D (!rev) (X.biUnion (ofSupply S rev).parents)
      (ofSupply S rev).anchors (ofSupply S rev).area := by
  constructor
  · intro i hi
    rw [reflected hi]
    exact S.held _ (pooled hi).2
  · intro i hi j hj ne
    obtain ⟨a,b⟩ := pooled hi
    obtain ⟨c,d⟩ := pooled hj
    exact S.separate _ b _ d (fun he => ne ((flip_inj _ a c).mp he))
  · exact fun _ hi => S.away _ (pooled hi).2

theorem windows (X : Finset ℕ)
    (dir : ∀ p ∈ S.pool, (S.band p).Directed rev)
    (width : ∀ p ∈ S.pool, 50 * ((S.band p).hi - (S.band p).lo) ≤ d) :
    Shape.Bands (X.biUnion (ofSupply S rev).parents) (ofSupply S rev).anchors
      true base.p.length d := by
  constructor
  · intro p hp
    obtain ⟨le,h⟩ := pooled hp
    change Pattern.flip (!rev) base.p.length (S.band (Pattern.flip (!rev) base.p.length p)).root = p
    rw [S.root _ h,Pattern.flip_flip _ le]
  · intro p hp
    have h := (pooled hp).2
    exact reflected_direction _ (S.length _ h) (dir _ h)
  · intro p hp
    exact reflected_hi _ (S.length _ (pooled hp).2)
  · intro p hp
    have h := (pooled hp).2
    exact (congrArg (50 * ·) (reflected_width (!rev) (S.length _ h))).le.trans (width _ h)
  · intro p hp q hq ne
    have a := past S rev X
    apply Finset.disjoint_left.mpr
    intro y hy hz
    exact Finset.disjoint_left.mp (a.apart _ hp _ hq ne)
      (on_area a hp hy) (on_area a hq hz)

theorem gate (hi : i ∈ X) (hp : p ∈ (ofSupply S rev).parents i) :
    ∃ job, Inherit.Registered base
      (Form.reflectBand (!rev) base.p.length ((ofSupply S rev).anchors p))
      ((ofSupply S rev).area p) (Pattern.flip (!rev) base.p.length i) cap job ∧
      Form.OffTails base frame (!rev) (X.biUnion (ofSupply S rev).parents) job := by
  have pooledP := mem_biUnion.mpr ⟨i,hi,hp⟩
  rw [reflected pooledP]
  obtain ⟨job,reg,no⟩ := S.offTails (member hp).2
  exact ⟨job,reg,fun _ h => no _ (pooled h).2⟩

end Previous

theorem supply_stage {S : Inherit.Supply base frame C.D cap}
    (s : Supplied C B W g d cap k S rev) :
    Stage C B W g base frame (Previous.ofSupply S rev) false rev d cap k := by
  have len := align_length s.reading
  refine ⟨s.toGeometry,s.reading,?_,s.miss,s.reserved,s.unreserved,?_,?_,?_,?_,?_,?_,
    fun _ => s.sectors,?_,?_⟩
  · intro p hp
    exact S.sampled (Previous.pooled hp).2
  · intro p hp v hv _ nd
    have h := (Previous.pooled hp).2
    exact s.stopped _ h _ (S.links _ h hv) nd
  · intro _
    have a := Previous.windows (Active C false) s.direction s.width
    exact (show Shape.Bands _ _ true t.p.length d from len.symm ▸ a)
  · exact fun _ => Previous.past S rev _
  · intro _ p hp
    obtain ⟨le,h⟩ := Previous.pooled hp
    have hs := s.stationary _ h
    have e : Shape.view false t.p.length p =
        Pattern.flip rev base.p.length (Pattern.flip (!rev) base.p.length p) := by
      rw [len]
      cases rev <;> simp [Shape.view,Pattern.flip]
    rw [e]
    exact hs
  · exact fun _ _ hp => s.stopped _ (Previous.pooled hp).2
  · exact fun _ _ hi _ hp => s.separate _ hi _ (Previous.pooled hp).2
  · intro _ x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have e := turn_coord s.reading false (s.toCore.root_le hi)
    change Pattern.flip (!rev) base.p.length (Shape.view false t.p.length i) = _ at e
    unfold Previous.ofSupply
    dsimp only
    rw [e,flip_card _ (Previous.opt_bound S _)]
    exact s.many i hi
  · exact fun _ _ hi _ hp => Previous.gate hi hp

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# The first-arrival and common-terminal estimates on a physical search

The only circuit input here is the realization of the older class.
The forbidden-arrival test is applied to genuine records extracted
from the search, also when the last offer was not accepted.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow Forbid Shape

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {frame : Inherit.Frame z.t}
    {t : Track G z.P σ} {C : Config t} {A : State C}
    {B : Barriers} {W : ℕ → Window} {g cap k K j : ℕ}
    {old : Previous V} {ini rev : Bool} {r : Rates}

theorem Stage.bound (st : Stage C B W g z.t frame old ini rev z.d.length cap k)
    (safe : A.Safe B.walls) (D_eq : C.D = z.d.support.toFinset)
    (labels : C.labels.card = r.m) (factor : Form.factor k 1 ≤ r.factor)
    (real : Inherit.Realization z K cap j frame)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length) :
    Bound A B r := by
  intro M first ind
  have live := st.live safe.toRecorded first
  rw [D_eq] at live
  have hn : z.t.p.length ≤ 2 ^ k := (align_length st.reading).ge.trans st.length.le
  have bound := Form.bound (st.distinct safe.toRecorded first ind) st.ready
    (st.geometry safe.toRecorded first) live hn real gain
  have bd := entry_bounds st.toCore first
  rw [entries_card ini bd,Rates.first,← labels,
    keys_card ini (fun _ hi => st.toCore.root_le hi),
    receivers_card ini (fun e h => (bd e h).2) C.block]
  exact bound.trans (Nat.mul_le_mul_left _ factor)

/-- Combined statement including the time slice and deletion of
expensive labels. -/
theorem Stage.solve (st : Stage C B W g z.t frame old ini rev z.d.length cap k)
    (safe : A.Safe B.walls) (D_eq : C.D = z.d.support.toFinset)
    (factor : Form.factor k 1 ≤ r.factor)
    (real : Inherit.Realization z K cap j frame)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length)
    (fam : Intersecting F) (budget : Budget C F B r)
    (exterior : ∀ d < C.T, (A.active.biUnion fun i => off A i d).card ≤ r.wall)
    {q loss volume : ℕ} (fits : r.Fits q loss volume) :
    Nonempty (Solution A F r q loss volume) :=
  solve_of_bound fam budget safe (st.toTerrain.cuts safe.toRecorded)
    (st.toTerrain.unoccupied safe.toRecorded)
    (st.bound safe D_eq budget.labels factor real gain) exterior fits

end LargeTransversals.Upper.Search.Count

end

end
