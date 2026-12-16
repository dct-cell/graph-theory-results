module

public import LPTLCT.Upper.Search.Initial
public import LPTLCT.Upper.Search.InheritReplay

@[expose] public section

section

noncomputable section

/-! # The first attempted overlap of two ranges -/

namespace LargeTransversals.Upper.Search.Grow.State
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
  {B : Count.Barriers} {W : ℕ → Forbid.Window} {g i j x y z s : ℕ} {u v : V}

theorem range_gap (hy : ¬ A.Covers i y) (xy : x < y) (yz : y < z)
    (blank : ∀ w ∈ A.coords i, w ≤ x ∨ z ≤ w) :
    ∀ w, x < w → w < z → ¬ A.Covers i w := by
  rintro w xw wz ⟨r,l,hl,b,hb,lw,wb⟩
  have a := blank l (mem_tags.mp hl).1
  have c := blank b (mem_tags.mp hb).1
  exact hy ⟨r,l,hl,b,hb,by omega⟩

/-- Restrict an attempted enclosure to the closest facing tags. -/
theorem Clean.enclosed (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (ne : i ≠ j) (hx : A.Hit i x) (hy : y ∈ A.coords j) (hz : A.Hit i z)
    (xy : x < y) (yz : y < z) (blk : C.block x = C.block z)
    (dis : Disjoint (Icc x z) (B.walls i ∪ B.walls j))
    (left : ¬ A.Covers j x) (right : ¬ A.Covers j z) : False := by
  let L := insert x ((A.coords i).filter (fun w => x < w ∧ w < y))
  let R := insert z ((A.coords i).filter (fun w => y < w ∧ w < z))
  have hl : L.Nonempty := ⟨x,mem_insert_self _ _⟩
  have hr : R.Nonempty := ⟨z,mem_insert_self _ _⟩
  let l := L.max' hl
  let r := R.min' hr
  have ll : l ∈ L := max'_mem _ _
  have rr : r ∈ R := min'_mem _ _
  have la : x ≤ l ∧ l < y ∧ A.Hit i l ∧ ¬ A.Covers j l := by
    rcases mem_insert.mp ll with e | o
    · rw [e]
      exact ⟨le_rfl,xy,hx,left⟩
    · obtain ⟨a,b,c⟩ := mem_filter.mp o
      exact ⟨b.le,c,Or.inl a,h.covers_disjoint ne (coords_covers a)⟩
  have ra : y < r ∧ r ≤ z ∧ A.Hit i r ∧ ¬ A.Covers j r := by
    rcases mem_insert.mp rr with e | o
    · rw [e]
      exact ⟨yz,le_rfl,hz,right⟩
    · obtain ⟨a,b,c⟩ := mem_filter.mp o
      exact ⟨b,c.le,Or.inl a,h.covers_disjoint ne (coords_covers a)⟩
  have blank : ∀ w ∈ A.coords i, w ≤ l ∨ r ≤ w := by
    intro w hw
    rcases lt_trichotomy w y with b | e | b
    · left
      rcases le_or_gt w x with c | c
      · exact c.trans la.1
      · exact le_max' L w (mem_insert_of_mem (mem_filter.mpr ⟨hw,c,b⟩))
    · subst w
      exact False.elim (ne (coords_unique hw hy))
    · right
      rcases le_or_gt z w with c | c
      · exact ra.2.1.trans c
      · exact min'_le R w (mem_insert_of_mem (mem_filter.mpr ⟨hw,b,c⟩))
  have inside := range_gap (h.covers_disjoint ne.symm (coords_covers hy)) la.2.1 ra.1 blank
  have ix := q.convex x l z la.1 (la.2.1.trans yz).le hz.bound blk
  have iy := q.convex x y z xy.le yz.le hz.bound blk
  have iz := q.convex x r z (xy.trans ra.1).le ra.2.1 hz.bound blk
  have ns := (h.regular hy).2.2
  exact cl.gap i j l y r ne la.2.2.1 (Or.inl hy) ra.2.2.1 la.2.1 ra.1
    (ix.symm.trans iy) (iy.symm.trans iz) (dis.mono_left (Icc_subset_Icc la.1 ra.2.1))
    (fun e => ns (Config.mem_starts.mpr ⟨i,hx.label h,e⟩))
    (fun e => ns (Config.mem_starts.mpr ⟨j,h.coords_label hy,e⟩))
    inside la.2.2.2 ra.2.2.2

theorem Clean.noTriple (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g) :
    Clear.NoTriple A.points C.block B.walls := by
  intro i j x y z ne a b c xy yz e f dis
  have m := (mem_points.mp a).2
  have n := (mem_points.mp c).2
  exact cl.enclosed h q ne (Or.inl m) (mem_points.mp b).2 (Or.inl n) xy yz (e.trans f) dis
    (h.covers_disjoint ne (coords_covers m)) (h.covers_disjoint ne (coords_covers n))

theorem Clean.extended_tag (cl : A.Clean B) (h : A.Recorded) (e : A.Pending u v)
    (ne : i ≠ j) (hx : x ∈ (A.extend u v).tags i s) :
    C.Regular x ∧ A.Hit i x ∧ ¬ A.Covers j x := by
  have bd := (mem_coords.mp (mem_tags.mp hx).1).1
  rcases tags_split hx with ⟨eq,ie⟩ | old
  · subst v i
    exact ⟨⟨bd,e.move,e.not_start h⟩,e.hit bd,cl.pending_miss e bd ne⟩
  · exact ⟨h.tag_regular old,Or.inl (mem_tags.mp old).1,
      h.covers_disjoint ne ⟨_,Clock.inRange_of_mem old⟩⟩

theorem Clean.no_overlap (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (e : A.Pending u v) (ne : A.owner u ≠ j) (diff : (i,s) ≠ (j,x))
    (a : Clock.InRange ((A.extend u v).tags i s) z)
    (b : Clock.InRange ((A.extend u v).tags j x) z) : False := by
  have old : (A.extend u v).tags j x ⊆ A.tags j x :=
    fun _ hx => (tags_split hx).resolve_left (fun h => ne h.2)
  have m := b.mono old
  obtain ⟨l,hl,r,hr,lz,zr⟩ := a
  have reg : ∀ k ∈ (A.extend u v).tags i s, C.Regular k := by
    intro k hk
    rcases tags_split hk with ⟨eq,_⟩ | h'
    · subst v
      exact ⟨(mem_coords.mp (mem_tags.mp hk).1).1,e.move,e.not_start h⟩
    · exact h.tag_regular h'
  have ls := (mem_tags.mp hl).2
  have rs := (mem_tags.mp hr).2
  have ss := ls.trans rs.symm
  have same := (q.slot _ _ _ (reg _ hl) (reg _ hr) ss lz zr).2.1
  have eq : s = x := ls.symm.trans (same.trans (q.range h m).2)
  have ij : i ≠ j := fun a => diff (Prod.ext a eq)
  obtain ⟨rl,hitl,missl⟩ := cl.extended_tag h e ij hl
  obtain ⟨rr,hitr,missr⟩ := cl.extended_tag h e ij hr
  obtain ⟨a,ha,b,hb,az,zb⟩ := m
  have la : l < a := by
    by_contra! bad
    exact missl ⟨x,a,ha,b,hb,bad,lz.trans zb⟩
  have ar : a < r := by
    by_contra! bad
    exact missr ⟨x,a,ha,b,hb,az.trans zr,by omega⟩
  have blank : Disjoint (Icc l r) (B.walls i ∪ B.walls j) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have regular := (q.slot l w r rl rr ss (mem_Icc.mp hw).1 (mem_Icc.mp hw).2).1
    rcases mem_union.mp hw' with a' | b'
    · exact q.clear (hitl.label h) regular a'
    · exact q.clear (h.coords_label (mem_tags.mp ha).1) regular b'
  exact cl.enclosed h q ij hitl (mem_tags.mp ha).1 hitr la ar (q.same_block rl rr ss)
    blank missl missr

theorem Clean.extend_apart (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (e : A.Pending u v) : (A.extend u v).Apart := by
  intro i s j r diff z hi hj
  by_cases ne : A.owner u ≠ j
  · exact cl.no_overlap h q e ne diff hi hj
  · have he := Classical.not_not.mp ne
    by_cases eq : A.owner u ≠ i
    · exact cl.no_overlap h q e eq diff.symm hj hi
    · have hj' := Classical.not_not.mp eq
      have sc : ∀ b y, Clock.InRange ((A.extend u v).tags b y) z → C.slot z = y := by
        intro b y m
        obtain ⟨l,hl,w,hw,lz,zw⟩ := m
        have reg : ∀ a ∈ (A.extend u v).tags b y, C.Regular a := by
          intro k hk
          rcases tags_split hk with ⟨ee,_⟩ | old
          · subst v
            exact ⟨(mem_coords.mp (mem_tags.mp hk).1).1,e.move,e.not_start h⟩
          · exact h.tag_regular old
        have ls := (mem_tags.mp hl).2
        have rs := (mem_tags.mp hw).2
        exact ((q.slot l z w (reg _ hl) (reg _ hw) (ls.trans rs.symm) lz zw).2.1).symm.trans ls
      exact diff (Prod.ext (hj'.symm.trans he) ((sc _ _ hi).symm.trans (sc _ _ hj)))

end LargeTransversals.Upper.Search.Grow.State

end

end

section

noncomputable section

/-! # Boundary contacts and the simultaneous search -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
  {B : Count.Barriers} {W : ℕ → Forbid.Window} {g i j x y z w d : ℕ}

namespace State

/-- A free subinterval avoids a given label's range once any one
coordinate of the subinterval is known to do so. -/
theorem clearance (hi : i ∈ C.labels) (xy : x ≤ y) (yz : y ≤ z)
    (dis : Disjoint (Icc x z) (Clear.extend A.points C.slot B.walls i))
    (miss : ¬ A.Covers i y) (xw : x ≤ w) (wz : w ≤ z) :
    ¬ A.Covers i w := by
  rintro ⟨s,l,hl,r,hr,lw,wr⟩
  have occ : (A.tags i s).Nonempty := ⟨l,hl⟩
  let a := (A.tags i s).min' occ
  let b := (A.tags i s).max' occ
  have ha : a ∈ A.tags i s := min'_mem _ _
  have hb : b ∈ A.tags i s := max'_mem _ _
  have aa : a ≤ l := min'_le _ _ hl
  have bb : r ≤ b := le_max' _ _ hr
  have na : a ∉ Icc x z := by
    intro hp
    exact Finset.disjoint_left.mp dis hp ((Clear.mem_extend_points A hi).mpr
      (Or.inr ⟨s,occ,Or.inl (by rw [Clock.low,dite_eq_left occ])⟩))
  have nb : b ∉ Icc x z := by
    intro hp
    exact Finset.disjoint_left.mp dis hp ((Clear.mem_extend_points A hi).mpr
      (Or.inr ⟨s,occ,Or.inr (by rw [Clock.high,dite_eq_left occ])⟩))
  rw [mem_Icc] at na nb
  exact miss ⟨s,a,ha,b,hb,by omega⟩

theorem Clean.noDouble (cl : A.Clean B) (h : A.Recorded) (q : Terrain C B W g)
    (hd : d < C.T) :
    Clear.NoDouble (A.contacts d) C.block (Clear.extend A.points C.slot B.walls) := by
  intro i j x y z ne hx hy hz hm xy yz bl br free
  obtain ⟨ia,cx⟩ := mem_contacts.mp hx
  obtain ⟨ja,cy⟩ := mem_contacts.mp hy
  have cz := (mem_contacts.mp hz).2
  have cm := (mem_contacts.mp hm).2
  have il := (mem_active.mp ia).1
  have jl := (mem_active.mp ja).1
  have dis : Disjoint (Icc x z) (B.walls i ∪ B.walls j) := by
    apply free.mono_right
    exact union_subset_union subset_union_left subset_union_left
  have ns : y ∉ B.walls i ∪ B.walls j :=
    Finset.disjoint_left.mp dis (mem_Icc.mpr ⟨xy.le,yz.le⟩)
  have nyi : t.p.getVert y ∉ C.I i := fun hn =>
    cl.bare _ _ _ ne.symm il (cy.hit h hd) hn (fun hf => ns (mem_union_left _ hf))
  have nyj : t.p.getVert y ∉ C.I j := fun hn =>
    cl.bare _ _ _ ne jl (cm.hit h hd) hn (fun hf => ns (mem_union_right _ hf))
  have sepj := free.mono_right (show Clear.extend A.points C.slot B.walls j ⊆ _ from subset_union_right)
  exact cl.gap i j x y z ne (cx.hit h hd) (cy.hit h hd) (cz.hit h hd) xy yz bl br dis nyi nyj
    (fun _ a b => clearance il xy.le yz.le (free.mono_right subset_union_left)
      (cl.miss h q hd cm) a.le b.le)
    (clearance jl xy.le yz.le sepj (cl.miss h q hd cy) le_rfl (xy.trans yz).le)
    (clearance jl xy.le yz.le sepj (cl.miss h q hd cy) (xy.trans yz).le le_rfl)

theorem Done.safe (h : A.Done) (cl : A.Clean B) (q : Terrain C B W g) :
    A.Safe B.walls where
  toDone := h
  contact_tip _ hd _ _ hc := cl.tip h.toRecorded q hd (mem_contacts.mp hc).2
  off_unique _ hd _ _ _ _ _ _ _ e f ny stop :=
    cl.meet _ _ _ (e.delivered hd) (f.delivered hd) ny (fun hm => (h.valid _ hm).2.1 stop)
  off_agree _ hd _ _ _ _ e := cl.seen _ _ (e.delivered hd)
  noTriple := cl.noTriple h.toRecorded q
  noDouble _ hd := cl.noDouble h.toRecorded q hd

end State

/-- A local exclusion for every partial record suffices. In particular,
the counting argument is not part of the inductive invariant. -/
theorem run_clean [Fintype V] (q : Terrain C B W g)
    (screen : ∀ A : State C, A.Recorded → A.Clean B) :
    ∃ A : State C, A.Safe B.walls := by
  obtain ⟨A,h⟩ := run q.toSetup (fun A h _ _ e => (screen _ h).extend_apart h q e)
  exact ⟨A,h.safe (screen A h.toRecorded) q⟩

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # Combining two retained histories and a possible extra test -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j d x s exc : ℕ} {v : V}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V} {m : Mask V}

/-- The inputs from the geometric setup and the physical impossibility
of the corresponding operations. -/
structure Screen (C : Config t) (B : Count.Barriers) (W : ℕ → Window) (g : ℕ)
    (pool : Finset ℕ) (key : ℕ → Finset V) (R : Finset V) (fixed : Finset ℕ)
    (exc : ℕ) : Prop where
  terrain : Terrain C B W g
  old : Reservations C B W pool key R fixed
  original : 3 ≤ exc ∨ ∃ link, Original C W R fixed link
  exclude : Forbid.Exclusion t C.labels W pool key C.D R fixed C.block C.T g C.Z exc

/-- The part beyond the two histories. It is either empty or consists
of one exterior meeting, one extra initial source, or a bracket. -/
structure Extra (C : Config t) (W : ℕ → Window) (pool : Finset ℕ)
    (key : ℕ → Finset V) (R : Finset V) (fixed : Finset ℕ)
    (exc i j : ℕ) (m : Mask V) : Prop where
  valid : m.Valid t.p (W i) (W j)
  allowed : Allowed t.p C.D R fixed C.block exc m
  miss : Disjoint (m.used t.p) (key i ∪ key j)
  one : (m.body.image C.block).card ≤ 1
  avoid : AvoidPrefixes W pool i j m

namespace State

def paired (A : State C) (i j : ℕ) (m : Mask V) : Mask V :=
  ⟨A.issuers i ∪ A.issuers j ∪ m.starts,
   A.zone i ∪ A.zone j ∪ m.body,
   A.zone i ∪ A.zone j ∪ m.incident,
   A.exterior i ∪ A.exterior j ∪ m.outside⟩

theorem AtHead.bounded_pair {H : Head t.p v} {l : ℕ} (a : A.AtHead l v d H)
    (h : A.Recorded) (q : Terrain C B W g) (pos : l = i ∨ l = j) (m : Mask V) :
    H.Bounded (A.paired i j m) (W l) C.T := by
  have old := a.bounded h q
  have inj : ∀ (F : ℕ → Finset ℕ), F l ⊆ F i ∪ F j := by
    intro F
    rcases pos with rfl | rfl
    · exact subset_union_left
    · exact subset_union_right
  have ext : A.exterior l ⊆ (A.paired i j m).outside := by
    rcases pos with rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
  refine ⟨⟨old.early,?_,?_,fun _ e => ext (old.exterior _ e)⟩,old.length,old.last.trans ext⟩
  · intro x hx
    exact ⟨(old.source _ hx).1,mem_union_left _ (inj A.issuers (old.source _ hx).2)⟩
  · exact fun _ e => mem_union_left _ (inj A.zone (old.ordinary _ e))

theorem Recorded.paired_valid (h : A.Recorded) (q : Terrain C B W g)
    (hi : i ∈ C.labels) (hj : j ∈ C.labels) (ne : i ≠ j)
    (v : m.Valid t.p (W i) (W j)) :
    (A.paired i j m).Valid t.p (W i) (W j) := by
  refine ⟨q.bounds _ hi,q.bounds _ hj,fun _ => q.distinct hi hj ne,?_,?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with p | e
    · rcases mem_union.mp p with a | b
      · exact Or.inl (h.on_start q hi a).1
      · exact Or.inr (h.on_start q hj b).1
    · exact v.issued _ e
  · exact union_subset_union (Subset.refl _) v.inside
  · intro x hx
    rcases mem_union.mp hx with p | e
    · have a := (mem_union.mp p).elim (fun a => h.regular_zone q a) (fun b => h.regular_zone q b)
      exact ⟨a.1,q.no_start hi a,q.no_start hj a⟩
    · exact v.regular x e
  · intro w hw
    rcases mem_union.mp hw with p | e
    · have a := (mem_union.mp p).elim (fun a => (mem_exterior.mp a).2.1)
        (fun b => (mem_exterior.mp b).2.1)
      exact fun f => a (t.verts.le (List.mem_toFinset.mpr f))
    · exact v.external w e

theorem Recorded.used_split (h : A.Recorded) (q : Terrain C B W g)
    (hv : v ∈ (A.paired i j m).used t.p) :
    v ∈ m.used t.p ∨ v ∉ C.stop ∧ (v ∈ P ∨ v ∈ A.owned) := by
  rcases mem_union.mp hv with a | a
  · rcases mem_union.mp a with b | e
    · have own : v ∈ A.owned := (mem_union.mp b).elim
        (fun f => (mem_exterior.mp f).1) (fun f => (mem_exterior.mp f).1)
      exact Or.inr ⟨(h.valid _ own).2.1,Or.inr own⟩
    · exact Or.inl (mem_union_left _ e)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    rcases mem_union.mp hx with st | ord
    · rcases mem_union.mp st with p | e
      · have free := (mem_union.mp p).elim (fun f => (h.issuer f).2) (fun f => (h.issuer f).2)
        exact Or.inr ⟨free,Or.inl (t.mem _)⟩
      · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨_,mem_union_left _ e,rfl⟩))
    · rcases mem_union.mp ord with p | e
      · have a := (mem_union.mp p).elim (fun f => (h.regular_zone q f).2.1)
          (fun f => (h.regular_zone q f).2.1)
        exact Or.inr ⟨a,Or.inl (t.mem _)⟩
      · exact Or.inl (mem_union_right _ (mem_image.mpr ⟨_,mem_union_right _ e,rfl⟩))

theorem Recorded.paired_clear (h : A.Recorded) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) {S : Finset V}
    (dis : Disjoint (m.used t.p) S) (st : ∀ v ∈ S, v ∉ C.D → v ∈ C.stop) :
    Disjoint ((A.paired i j m).used t.p) S := by
  apply Finset.disjoint_left.mpr
  intro v use bad
  rcases h.used_split q use with e | ⟨free,on⟩
  · exact Finset.disjoint_left.mp dis e bad
  · exact free (st _ bad (on.elim (fun p => Finset.disjoint_left.mp old.miss p)
      (fun p => (h.valid _ p).2.2.1.1)))

theorem Recorded.paired_critical (h : A.Recorded) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) :
    (A.paired i j m).critical t.p ∩ R ⊆ m.critical t.p ∩ R := by
  intro v hv
  obtain ⟨hm,r⟩ := mem_inter.mp hv
  refine mem_inter.mpr ⟨?_,r⟩
  rcases mem_union.mp hm with a | a
  · rcases mem_union.mp a with p | e
    · have own := (mem_union.mp p).elim (fun f => (mem_exterior.mp f).1)
        (fun f => (mem_exterior.mp f).1)
      exact False.elim ((h.valid _ own).2.1 (old.old _ r (h.valid _ own).2.2.1.1))
    · exact mem_union_left _ e
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    rcases mem_union.mp hx with p | e
    · have free := (mem_union.mp p).elim (fun f => (h.regular_zone q f).2.1)
        (fun f => (h.regular_zone q f).2.1)
      exact False.elim (free (old.old _ r (Finset.disjoint_left.mp old.miss (t.mem x))))
    · exact mem_union_right _ (mem_image.mpr ⟨x,e,rfl⟩)

theorem Recorded.paired_allowed (h : A.Recorded) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) (ok : Allowed t.p C.D R fixed C.block exc m) :
    Allowed t.p C.D R fixed C.block exc (A.paired i j m) where
  miss := h.paired_clear q old ok.miss (fun _ a b => False.elim (b a))
  old := (card_le_card (h.paired_critical q old)).trans ok.old
  clear := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨h.clear_zone q old i,h.clear_zone q old j⟩,ok.clear⟩
  witness x hx := by
    rcases mem_union.mp hx with p | e
    · exact ⟨x,mem_union_left _ p,rfl⟩
    · obtain ⟨y,hy,eq⟩ := ok.witness x e
      exact ⟨y,mem_union_right _ hy,eq⟩

theorem Recorded.paired_blocks (h : A.Recorded) (q : Terrain C B W g)
    (one : (m.body.image C.block).card ≤ 1) :
    ((A.paired i j m).body.image C.block).card ≤ 2*(C.Z+1)+1 := by
  unfold paired
  simp only [image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    ((Nat.add_le_add (h.zone_blocks q i) (h.zone_blocks q j)).trans
      (two_mul _).symm.le)) one)

theorem Recorded.paired_prefixes (h : A.Recorded) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) (pref : AvoidPrefixes W pool i j m) :
    AvoidPrefixes W pool i j (A.paired i j m) := by
  obtain ⟨e,u,v,a⟩ := pref
  refine ⟨e,u,v,?_⟩
  intro b hb neq x lo hi hx
  rcases mem_union.mp hx with p | f
  · have reg := (mem_union.mp p).elim (fun h' => h.regular_zone q h') (fun h' => h.regular_zone q h')
    exact reg.2.1 (old.prefix_stop b hb x reg.1 lo hi)
  · exact a _ hb neq _ lo hi f

end State

theorem Screen.defeat (S : Screen C B W g pool key R fixed exc)
    (h : A.Recorded) (hi : i ∈ C.labels) (hj : j ∈ C.labels) (ne : i ≠ j)
    (e : Extra C W pool key R fixed exc i j m)
    (test : Conflict t.p (W i) (W j) (A.paired i j m) C.T g) : False := by
  have q := S.terrain
  refine S.exclude _ hi _ hj ne (A.paired i j m)
    ⟨h.paired_valid q hi hj ne e.valid,Or.inl test⟩ (h.paired_allowed q S.old e.allowed)
    (h.paired_clear q S.old e.miss ?_) (h.paired_blocks q e.one)
    (h.paired_prefixes q S.old e.avoid)
  intro v hv
  exact (mem_union.mp hv).elim (S.old.obstacle _ hi v) (S.old.obstacle _ hj v)

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # The two incoming branches of an off-track encounter -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j d x s exc : ℕ} {u v w : V}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V} {m : Mask V}

/-- No extra bracket is used. Both sets may be empty. -/
def pointMask (U : Finset ℕ) (E : Finset V) : Mask V := ⟨U,∅,∅,E⟩

namespace Screen

variable (S : Screen C B W g pool key R fixed exc)
include S

theorem point {U : Finset ℕ} {E : Finset V}
    (hi : i ∈ C.labels) (hj : j ∈ C.labels) (ne : i ≠ j)
    (src : ∀ x ∈ U, (W j).contains x)
    (start : ∀ x ∈ U, t.p.getVert x ∉ key i ∪ key j)
    (dest : ∀ v ∈ E, v ∉ P ∧ v ∉ C.D ∧ v ∉ key i ∪ key j)
    (budget : (E ∩ R).card ≤ exc) : Extra C W pool key R fixed exc i j (pointMask U E) := by
  have q := S.terrain
  refine ⟨⟨q.bounds _ hi,q.bounds _ hj,fun _ => q.distinct hi hj ne,
    fun _ e => Or.inr (src _ e),Subset.refl _,fun _ m => False.elim (notMem_empty _ m),
    fun v hm f => (dest v hm).1 (t.verts.le (List.mem_toFinset.mpr f))⟩,
    ⟨?_,?_,disjoint_empty_left _,fun _ m => False.elim (notMem_empty _ m)⟩,?_,?_,?_⟩
  · simp only [Mask.used,pointMask,union_empty]
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases mem_union.mp hv with a | a
    · exact (dest _ a).2.1
    · obtain ⟨x,_,rfl⟩ := mem_image.mp a
      exact Finset.disjoint_left.mp S.old.miss (t.mem x)
  · simpa only [Mask.critical,pointMask,image_empty,union_empty] using budget
  · simp only [Mask.used,pointMask,union_empty]
    apply Finset.disjoint_left.mpr
    intro v hv
    rcases mem_union.mp hv with a | a
    · exact (dest _ a).2.2
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact start x hx
  · simp [pointMask]
  · exact ⟨i+j+1,by omega,by omega,fun _ _ _ _ _ _ => notMem_empty _⟩

theorem empty (hi : i ∈ C.labels) (hj : j ∈ C.labels) (ne : i ≠ j) :
    Extra C W pool key R fixed exc i j (pointMask ∅ ∅) :=
  S.point hi hj ne (fun _ h => False.elim (notMem_empty _ h))
    (fun _ h => False.elim (notMem_empty _ h)) (fun _ h => False.elim (notMem_empty _ h)) (by simp)

theorem meeting (h : A.Recorded) (a : A.Delivered i v) (b : A.Delivered j v)
    (ne : i ≠ j) (off : v ∉ P) :
    Extra C W pool key R fixed exc i j (pointMask ∅ {v}) := by
  have hi := a.label h
  have hj := b.label h
  have bd : (({v} : Finset V) ∩ R).card ≤ exc := by
    rcases S.original with large | ⟨link,orig⟩
    · have m := card_le_card (show ({v} : Finset V) ∩ R ⊆ {v} from inter_subset_left)
      rw [card_singleton] at m
      omega
    · have out := a.avoid_original h S.terrain S.old orig off
      have dis : Disjoint ({v} : Finset V) R := Finset.disjoint_singleton_left.mpr out
      rw [Finset.disjoint_iff_inter_eq_empty.mp dis,card_empty]
      exact Nat.zero_le _
  apply S.point hi hj ne (fun _ f => False.elim (notMem_empty _ f))
    (fun _ f => False.elim (notMem_empty _ f)) _ bd
  intro w hw
  obtain rfl := mem_singleton.mp hw
  obtain ⟨u,l,_⟩ := a
  obtain ⟨z,r,_⟩ := b
  have free := l.2.2.2.2
  refine ⟨off,free.1,?_⟩
  intro mem
  rcases mem_union.mp mem with m | m
  · exact free.2 (S.old.forbidden _ hi _ m free.1)
  · exact r.2.2.2.2.2 (S.old.forbidden _ hj _ m free.1)

/-- The terminal itself is outside the strictly earlier histories even if
one branch was previously recorded by its owner. -/
theorem agree (h : A.Recorded) (a : A.Offer i (A.send u) u v) (la : A.send u < C.T)
    (b : A.Offer j (A.send w) w v) (lb : A.send w < C.T) (off : v ∉ P)
    (fa : v ∈ A.owned → A.owner v = i → A.send u < A.time v)
    (fb : v ∈ A.owned → A.owner v = j → A.send w < A.time v) : i = j := by
  by_contra ne
  have q := S.terrain
  obtain ⟨L,l⟩ := a.head q.toSetup h la fa
  obtain ⟨U,r⟩ := b.head q.toSetup h lb fb
  let m : Mask V := pointMask ∅ {v}
  exact S.defeat h l.label r.label ne
    (S.meeting h (a.delivered la) (b.delivered lb) ne off)
    (.meet L U (l.bounded_pair h q (Or.inl rfl) m) (r.bounded_pair h q (Or.inr rfl) m)
      (mem_union_right _ (mem_singleton_self _)) l.free r.free (l.apart r h q ne))

theorem meet (h : A.Recorded) (a : A.Delivered i v) (b : A.Delivered j v)
    (off : v ∉ P) (fresh : v ∉ A.owned) : i = j := by
  obtain ⟨u,ho,lu⟩ := a
  obtain ⟨w,fo,lw⟩ := b
  exact S.agree h ho lu fo lw off (fun hv _ => False.elim (fresh hv))
    (fun hv _ => False.elim (fresh hv))

theorem seen (h : A.Recorded) (a : A.Delivered i v)
    (off : v ∉ P) (hv : v ∈ A.owned) : A.owner v = i := by
  by_contra ne
  have ns : v ∉ C.starts := fun f => off (Config.starts_sub S.terrain.toSetup f)
  have tm := (h.pred _ hv ns).2.2.2
  have lim := (h.valid _ hv).2.2.2
  obtain ⟨u,ho,lu⟩ := a
  exact ne (S.agree h (h.toOffer hv ns) (by omega) ho lu off
    (fun _ _ => by omega) (fun _ f => False.elim (ne f)))

end Screen
end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-! # Endpoints available without another incoming cable -/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j d x s l r exc : ℕ}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V}

/-- A bare pivot requires no auxiliary records and no ordinary ranges. -/
def barePivot (t : Track G P σ) (x : ℕ) (bd : x ≤ t.p.length) : Pivot t.p x where
  F := {
    book := {
      tags := fun _ => ∅
      time := fun _ => 0
      send := fun _ => 0
      live := fun _ => true
      apart := by
        rintro _ _ _ _ ⟨y,hy,_⟩
        exact False.elim (notMem_empty _ hy)
    }
    start := {x}
    horizon := 0
    start_le := fun _ h => (mem_singleton.mp h).le.trans bd
    tag_le := fun _ _ h => False.elim (notMem_empty _ h)
    early := fun _ _ h => False.elim (notMem_empty _ h)
    link := fun _ _ h => False.elim (notMem_empty _ h)
    rule := fun _ _ h => False.elim (notMem_empty _ h)
    separate := fun _ _ h => False.elim (notMem_empty _ h)
  }
  bound := bd
  source := Or.inl (mem_singleton_self _)

namespace State

theorem Recorded.pivot_ticket (h : A.Recorded) (q : Terrain C B W g)
    (hl : l ∈ A.tags j s) (hr : r ∈ A.tags j s) (lx : l < x) (xr : x < r) :
    (h.book j g).Ticket s x 1 ((h.book j g).send x + 1) ∧
    (h.book j g).send x ≤ C.T + g + 1 := by
  have range : Clock.InRange (A.tags j s) x := ⟨_,hl,_,hr,lx.le,xr.le⟩
  by_cases used : x ∈ A.coords j ∧ A.send (t.p.getVert x) < C.T
  · have sent := h.sent (g:=g) used.1 used.2
    have tag := mem_tags.mpr ⟨used.1,(q.range h range).2⟩
    refine ⟨⟨by decide,le_rfl,?_,?_⟩,?_⟩
    · intro _
      rw [sent]
      exact A.time_le_send _
    · rw [sent]
      exact tagged_ready tag used.2
    · rw [sent]
      exact used.2.le.trans (by omega)
  · have clock : (h.book j g).send x = C.T+g+1 := by
      simp only [book,ite_eq_right used]
    have block := q.same_block (h.tag_regular hl) (h.tag_regular hr)
      ((mem_tags.mp hl).2.trans (mem_tags.mp hr).2.symm)
    refine ⟨⟨by decide,le_rfl,?_,?_⟩,clock.le⟩
    · intro tag
      rw [clock]
      exact (h.coord_at (mem_tags.mp tag).1).trans (by omega)
    · rw [clock]
      exact Clock.temporary hl hr lx xr (h.coord_at (mem_tags.mp hl).1)
        (h.coord_at (mem_tags.mp hr).1) (q.short l r (lx.trans xr).le (h.tag_regular hr).1 block)

theorem Recorded.available (h : A.Recorded) (q : Terrain C B W g) (hj : j ∈ C.labels)
    (hl : l ∈ A.tags j s) (hr : r ∈ A.tags j s) (lx : l < x) (xr : x < r) :
    ∃ p : Pivot t.p x, p.F = h.file q.toSetup j g ∧
      p.Bounded (A.layer j) (W j) C.T g := by
  obtain ⟨ticket,bd⟩ := h.pivot_ticket q hl hr lx xr
  have px : x ≤ t.p.length := xr.le.trans (h.tag_regular hr).1
  let p : Pivot t.p x := ⟨h.file q.toSetup j g,px,Or.inr ⟨s,ticket⟩⟩
  refine ⟨p,rfl,⟨le_rfl,?_,?_,?_⟩,fun _ => bd⟩
  · intro y hy
    exact ⟨(h.on_start q hj hy).1,hy⟩
  · exact fun _ e => mem_zone.mpr e
  · intro z e
    obtain ⟨off,own,label⟩ := h.interior q.toSetup e
    exact mem_exterior.mpr ⟨own,off,label⟩

theorem AtHead.bare_apart {y : ℕ} {H : Head t.p (t.p.getVert x)}
    (a : A.AtHead i _ d H) (h : A.Recorded) (q : Terrain C B W g)
    (hj : j ∈ C.labels) (ne : i ≠ j) (bd : y ≤ t.p.length) (hit : (W j).contains y) :
    Forbid.Apart H.F (barePivot t y bd).F H.Off (Interior (barePivot t y bd).F) := by
  have b := a.bounded h q
  constructor
  · rintro z ha (st|⟨s,l,hl,_⟩)
    · have eq : z = y := mem_singleton.mp st
      subst z
      rcases ha with hs | ho
      · exact q.distinct a.label hj ne (b.source _ hs).1 hit
      · exact q.no_start hj (h.regular_zone q (b.ordinary _ ho)) hit
    · exact notMem_empty _ hl
  · rintro z _ ⟨_,_,hy,_⟩
    exact notMem_empty _ hy

end State

namespace Screen

variable (S : Screen C B W g pool key R fixed exc)
include S

theorem bare (h : A.Recorded) (ne : i ≠ j) (hj : j ∈ C.labels) (a : A.Hit i x)
    (hm : t.p.getVert x ∈ C.I j) (hn : x ∉ B.walls j) : False := by
  have q := S.terrain
  have hi := a.label h
  have inside := (q.source_iff hj a.bound).mp hm
  have avoid : t.p.getVert x ∉ key i ∪ key j := by
    obtain ⟨_,e,_⟩ := a.delivered h
    intro hx
    rcases mem_union.mp hx with u | v
    · exact e.2.2.2.2.2 (S.old.forbidden i hi _ u e.2.2.2.2.1)
    · exact hn (S.old.wall j hj _ a.bound v)
  have extra : Extra C W pool key R fixed exc i j (pointMask {x} ∅) :=
    S.point hi hj ne (fun _ hy => (mem_singleton.mp hy).symm ▸ inside)
      (fun _ hy => (mem_singleton.mp hy).symm ▸ avoid)
      (fun _ hv => False.elim (notMem_empty _ hv)) (by simp)
  obtain ⟨d,H,head,_⟩ := a.head q.toSetup h
  apply S.defeat h hi hj ne extra
  refine .direct H (barePivot t x a.bound) (head.bounded_pair h q (Or.inl rfl) _)
    ⟨⟨Nat.zero_le _,?_,?_,?_⟩,?_⟩ (head.bare_apart h q hj ne a.bound inside)
  · intro y hy
    have e : y = x := mem_singleton.mp hy
    exact ⟨e.symm ▸ inside,mem_union_right _ hy⟩
  · rintro _ ⟨_,_,hl,_⟩
    exact False.elim (notMem_empty _ hl)
  · rintro _ ⟨_,_,hy,_⟩
    exact False.elim (notMem_empty _ hy)
  · exact fun outside => False.elim (outside (mem_singleton_self _))

theorem inner (h : A.Recorded) (ne : i ≠ j) (a : A.Hit i x)
    (hl : l ∈ A.tags j s) (hr : r ∈ A.tags j s) (lx : l < x) (xr : x < r) : False := by
  have q := S.terrain
  have hi := a.label h
  have hj := h.coords_label (State.mem_tags.mp hl).1
  obtain ⟨d,H,head,_⟩ := a.head q.toSetup h
  obtain ⟨p,_,b⟩ := h.available q hj hl hr lx xr
  have sep := h.layer_disjoint q ne
  have c := head.bounded h q
  apply S.defeat h hi hj ne (S.empty hi hj ne)
  refine .direct H p (head.bounded_pair h q (Or.inl rfl) _)
    ⟨⟨b.early,?_,?_,?_⟩,b.length⟩ ⟨?_,?_⟩
  · intro y hy
    exact ⟨(b.source _ hy).1,mem_union_left _ (mem_union_right _ (b.source _ hy).2)⟩
  · exact fun _ hy => mem_union_left _ (mem_union_right _ (b.ordinary _ hy))
  · exact fun _ hy => mem_union_left _ (mem_union_right _ (b.exterior _ hy))
  · exact fun y l r => sep.1 y (l.imp (fun k => (c.source y k).2) (c.ordinary y))
      (r.imp (fun k => (b.source y k).2) (b.ordinary y))
  · exact fun z l r => Finset.disjoint_left.mp sep.2
      (l.elim (fun k => c.last k) (c.exterior z)) (b.exterior z r)

end Screen
end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-!
# A temporary bracket spanning several slots

Only three positions of the gap are critical for the choice of older
parents. Every point of the gap lies in their common receiver. Its
interior thus intersects at most one reserved prefix, necessarily a
prefix other than the ones at the two labels being tested.
-/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j x y z c w b exc : ℕ}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V}

def bracketMask (V : Type*) (x c z : ℕ) : Mask V := ⟨∅,Icc x z,{x,c,z},∅⟩

/-- No freshness or chronology requirements on the middle arrival are
needed for these geometric estimates. -/
structure Gap (C : Config t) (B : Count.Barriers) (i j x y z : ℕ) : Prop where
  first : i ∈ C.labels
  second : j ∈ C.labels
  ne : i ≠ j
  lt : x < y
  gt : y < z
  bound : z ≤ t.p.length
  block : C.block x = C.block z
  avoid : Disjoint (Icc x z) (B.walls i ∪ B.walls j)
  apart₁ : t.p.getVert y ∉ C.I i
  apart₂ : t.p.getVert y ∉ C.I j
  first_free : t.p.getVert x ∉ C.ban i
  second_free : t.p.getVert y ∉ C.ban j

namespace Gap

theorem block_eq (a : Gap C B i j x y z) (q : Terrain C B W g)
    (hw : w ∈ Icc x z) : C.block x = C.block w :=
  q.convex x w z (mem_Icc.mp hw).1 (mem_Icc.mp hw).2 a.bound a.block

theorem separate (a : Gap C B i j x y z) (q : Terrain C B W g)
    (hw : w ∈ Icc x z) :
    w ≤ t.p.length ∧ ¬ (W i).contains w ∧ ¬ (W j).contains w := by
  have wy := (a.block_eq q hw).symm.trans
    (a.block_eq q (mem_Icc.mpr ⟨a.lt.le,a.gt.le⟩))
  have bound := (mem_Icc.mp hw).2.trans a.bound
  have by' := a.gt.le.trans a.bound
  exact ⟨bound,
    fun e => a.apart₁ ((q.source_iff a.first by').mpr (q.own _ a.first _ _ bound by' wy e)),
    fun e => a.apart₂ ((q.source_iff a.second by').mpr (q.own _ a.second _ _ bound by' wy e))⟩

theorem no_fixed (a : Gap C B i j x y z) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) : Disjoint (Icc x z) fixed := by
  apply Finset.disjoint_left.mpr
  intro w hw hfix
  have u := a.block_eq q hw
  have le := (mem_Icc.mp hw).2.trans a.bound
  have wx := old.single w hfix x le ((mem_Icc.mp hw).1.trans le) u.symm
  have wz := old.single w hfix z le a.bound (u.symm.trans a.block)
  exact (a.lt.trans a.gt).ne (wx.symm.trans wz)

theorem critical (a : Gap C B i j x y z) (xc : x < c) (cz : c < z) :
    ({x,c,z} : Finset ℕ) ⊆ Icc x z := by
  have xz := a.lt.trans a.gt
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rw [mem_Icc]
  omega

theorem old_bound (a : Gap C B i j x y z) (S : Screen C B W g pool key R fixed exc)
    (xc : x < c) (cz : c < z) :
    ((bracketMask V x c z).critical t.p ∩ R).card ≤ exc := by
  simp only [Mask.critical,bracketMask,empty_union]
  rcases S.original with large | ⟨link,orig⟩
  · apply le_trans (card_le_card inter_subset_left)
    apply le_trans card_image_le
    have m := card_insert_le x ({c,z} : Finset ℕ)
    have n := card_insert_le c ({z} : Finset ℕ)
    rw [card_singleton] at n
    omega
  · have dis : Disjoint (({x,c,z} : Finset ℕ).image t.p.getVert) R := by
      apply Finset.disjoint_left.mpr
      intro v hv r
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      have h := a.critical xc cz hw
      exact Finset.disjoint_left.mp (a.no_fixed S.terrain S.old) h
        (orig.rail _ ((mem_Icc.mp h).2.trans a.bound) r)
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,card_empty]
    exact Nat.zero_le _

theorem at_prefix (a : Gap C B i j x y z) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed)
    (hb : b ∈ pool) (hw : w ∈ Icc x z) (low : b ≤ w) (high : w < (W b).lo) :
    b ≤ x ∧ x < (W b).lo :=
  old.prefix_block b hb w x ((mem_Icc.mp hw).2.trans a.bound)
    ((a.lt.trans a.gt).le.trans a.bound) (a.block_eq q hw).symm low high

theorem avoid_prefix (a : Gap C B i j x y z) (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed) (c : ℕ) :
    AvoidPrefixes W pool i j (bracketMask V x c z) := by
  have bx := (a.lt.trans a.gt).le.trans a.bound
  by_cases found : ∃ b ∈ pool, b ≤ x ∧ x < (W b).lo
  · obtain ⟨b,hb,lo,hi⟩ := found
    have bi : b ≠ i := by
      intro e
      subst b
      exact a.first_free (old.prefix_ban i hb a.first x bx lo hi)
    have bj : b ≠ j := by
      intro e
      subst b
      have by' := a.gt.le.trans a.bound
      have eq := a.block_eq q (mem_Icc.mpr ⟨a.lt.le,a.gt.le⟩)
      obtain ⟨low,high⟩ := old.prefix_block _ hb x y bx by' eq lo hi
      exact a.second_free (old.prefix_ban _ hb a.second y by' low high)
    refine ⟨b,bi,bj,?_⟩
    intro u hu ne w wl wh hw
    obtain ⟨low,high⟩ := a.at_prefix q old hu hw wl wh
    exact ne (old.prefix_unique u hu b hb x bx low high lo hi)
  · refine ⟨i+j+1,by omega,by omega,?_⟩
    intro u hu _ w wl wh hw
    exact found ⟨u,hu,a.at_prefix q old hu hw wl wh⟩

theorem extra (a : Gap C B i j x y z) (S : Screen C B W g pool key R fixed exc)
    (xc : x < c) (cz : c < z) :
    Extra C W pool key R fixed exc i j (bracketMask V x c z) := by
  have q := S.terrain
  have old := S.old
  have used : (bracketMask V x c z).used t.p = (Icc x z).image t.p.getVert := by
    simp only [bracketMask,Mask.used,empty_union]
  refine ⟨⟨q.bounds _ a.first,q.bounds _ a.second,fun _ => q.distinct a.first a.second a.ne,
    fun _ e => False.elim (notMem_empty _ e),a.critical xc cz,
    fun _ hw => a.separate q hw,fun _ e => False.elim (notMem_empty _ e)⟩,
    ⟨?_,a.old_bound S xc cz,a.no_fixed q old,?_⟩,?_,?_,a.avoid_prefix q old c⟩
  · rw [used]
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact Finset.disjoint_left.mp old.miss (t.mem _)
  · intro w hw
    exact ⟨x,mem_insert_self _ _,a.block_eq q hw⟩
  · rw [used]
    apply Finset.disjoint_left.mpr
    intro v hv e
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    have le := (mem_Icc.mp hw).2.trans a.bound
    apply Finset.disjoint_left.mp a.avoid hw
    exact mem_union.mpr ((mem_union.mp e).imp (old.wall i a.first w le) (old.wall j a.second w le))
  · have sub : ((bracketMask V x c z).body.image C.block) ⊆ {C.block x} := by
      intro b hb
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      exact mem_singleton.mpr (a.block_eq q hw).symm
    exact (card_le_card sub).trans (card_singleton _).le

end Gap

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-!
# The integer-time forward search

The physical exclusions apply to two disjoint histories of a *partial*
search. For an impending collision we first turn its actual predecessor
branches into those histories. Thus the exclusions imply that the search
can keep expanding up to its time and block limits.
-/

namespace LargeTransversals.Upper.Search.Grow
open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
variable {t : Track G P σ} {C : Config t} {A : State C}
    {B : Count.Barriers} {W : ℕ → Window} {g i j x y z exc : ℕ}
    {pool fixed : Finset ℕ} {key : ℕ → Finset V} {R : Finset V}

namespace Screen

variable (S : Screen C B W g pool key R fixed exc)
include S

/-- The enclosing label can use either of its two histories, even if
they share an initial branch. For the other label we may replace an old
contact by the earliest tag in the open gap. Its earlier history then
misses the entire gap, including both ends. -/
theorem gap (h : A.Recorded) (ne : i ≠ j) (hx : A.Hit i x) (hy : A.Hit j y) (hz : A.Hit i z)
    (xy : x < y) (yz : y < z) (bl : C.block x = C.block y) (br : C.block y = C.block z)
    (dis : Disjoint (Icc x z) (B.walls i ∪ B.walls j))
    (a : t.p.getVert y ∉ C.I i) (b : t.p.getVert y ∉ C.I j)
    (blank : ∀ w, x < w → w < z → ¬ A.Covers i w)
    (ml : ¬ A.Covers j x) (mr : ¬ A.Covers j z) : False := by
  have q := S.terrain
  have hi := hx.label h
  have hj := hy.label h
  have geom : Gap C B i j x y z := by
    obtain ⟨_,u,_⟩ := hx.delivered h
    obtain ⟨_,v,_⟩ := hy.delivered h
    exact ⟨hi,hj,ne,xy,yz,hz.bound,bl.trans br,dis,a,b,u.2.2.2.2.2,v.2.2.2.2.2⟩
  obtain ⟨c,xc,cz,hc,clear⟩ := hy.center xy yz ml mr
  obtain ⟨dl,L,left,le⟩ := hx.head q.toSetup h
  obtain ⟨dr,U,right,re⟩ := hz.head q.toSetup h
  obtain ⟨dm,M,mid,me⟩ := hc.head q.toSetup h
  have west := left.west le blank (by omega)
  have east := right.east re blank (by omega)
  have free := clear dm M mid me
  let m := bracketMask V x c z
  apply S.defeat h hi hj ne (geom.extra S xc cz)
  refine .bracket L M U (left.bounded_pair h q (Or.inl rfl) m)
    (mid.bounded_pair h q (Or.inr rfl) m) (right.bounded_pair h q (Or.inl rfl) m)
    xc cz (q.short _ _ (xy.trans yz).le hz.bound (bl.trans br)) ?_ ?_ ?_ ?_ ?_
    (left.apart mid h q ne) (right.apart mid h q ne)
  · have full : ({x,c,z} : Finset ℕ) ⊆ (A.paired i j m).incident := subset_union_right
    exact ⟨full (by simp),full (by simp),full (by simp)⟩
  · exact fun _ lo hi => mem_union_right _ (mem_Icc.mpr ⟨lo,hi⟩)
  · rintro w lo high (st | reg)
    · have out := geom.separate q (mem_Icc.mpr ⟨lo,high.le⟩)
      exact out.2.1 ((q.source_iff hi out.1).mp (left.start w st).1)
    · exact west _ lo high reg
  · rintro w lo high (st | reg)
    · have out := geom.separate q (mem_Icc.mpr ⟨lo.le,high⟩)
      exact out.2.1 ((q.source_iff hi out.1).mp (right.start w st).1)
    · exact east _ lo high reg
  · rintro w lo high (st | reg)
    · have out := geom.separate q (mem_Icc.mpr ⟨lo,high⟩)
      exact out.2.2 ((q.source_iff hj out.1).mp (mid.start w st).1)
    · exact free _ lo high reg

theorem clean (h : A.Recorded) : A.Clean B where
  meet _ _ _ := S.meet h
  seen _ _ := S.seen h
  bare _ _ _ := S.bare h
  inner _ _ _ _ ne a _ hl _ hr := S.inner h ne a hl hr
  gap _ _ _ _ _ := S.gap h

theorem run [Fintype V] : ∃ A : State C, A.Safe B.walls :=
  run_clean S.terrain (fun _ h => S.clean h)

end Screen

/-- The search theorem, before the two first-arrival counts. No assumptions
on selected rows, boundary sizes, completed runs or conflict-free snapshots
are made. -/
theorem screened [Fintype V] (q : Terrain C B W g)
    (old : Reservations C B W pool key R fixed)
    (orig : 3 ≤ exc ∨ ∃ link, Original C W R fixed link)
    (ex : Forbid.Exclusion t C.labels W pool key C.D R fixed C.block C.T g C.Z exc) :
    ∃ A : State C, A.Safe B.walls :=
  (show Screen C B W g pool key R fixed exc from ⟨q,old,orig,ex⟩).run

end LargeTransversals.Upper.Search.Grow

end

end

section

noncomputable section

/-!
# Turning the search into the surviving row system

An original link is charged by the one-ended physical exclusion. In a
later generation the cost bound includes the whole old reservation.
The same choice is used for the growth tests and the exterior accounting.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid _root_.LargeTransversals.Upper.Search.Count

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
  {σ : ℕ} {t : Track G P σ} {A : Data t} {F : Set (Finset V)}
  {r : Rates} {u h₀ m loss volume exc : ℕ} {fixed : Finset ℕ}

/-- Shared stationary conditions for generation zero and all later steps. -/
def Mode (A : Data t) (r : Rates) (fixed : Finset ℕ) (exc : ℕ) : Prop :=
  (∃ link, Original A.cfg A.W A.R fixed link) ∨
    (3 ≤ exc ∧ (A.R \ P).card + (∑ i ∈ A.labels, (A.key i).card) ≤ r.wall)

theorem Mode.outer (e : A.Mode r fixed exc) (sub : fixed ⊆ A.stations) : A.Outer r :=
  e.elim (fun h => Or.inr ⟨fixed,sub,h⟩) (fun h => Or.inl h.2)

theorem Mode.origin (e : A.Mode r fixed exc) :
    3 ≤ exc ∨ ∃ link, Original A.cfg A.W A.R fixed link :=
  e.elim Or.inr (fun h => Or.inl h.1)

/-- Only the first-arrival bound needs the per-generation comparison
data. The entire time slice, terminal selection and solution are produced
after the deterministic growth procedure. -/
theorem Valid.search [Fintype V] (q : A.Valid) (fit : A.Fits F r u h₀)
    (fam : Intersecting F) (fits : r.Fits m loss volume)
    (sub : fixed ⊆ A.stations) (mode : A.Mode r fixed exc)
    (ex : Exclusion t A.labels A.W A.pool A.key A.D A.R fixed A.block A.T A.g A.Z exc)
    (count : ∀ S : State A.cfg, S.Safe A.barriers.walls → Bound S A.barriers r) :
    ∃ S : State A.cfg, S.Safe A.barriers.walls ∧ Nonempty (Solution S F r m loss volume) := by
  obtain ⟨S,safe⟩ := Grow.screened q.terrain (q.reservationsOf sub) mode.origin ex
  exact ⟨S,safe,q.solve fit (mode.outer sub) fam safe (count S safe) fits⟩

end LargeTransversals.Upper.Search.Grid.Data

end

end

section

noncomputable section

/-!
# One search with its complete first-arrival estimate

The stage and the realization are fixed before the queue is built.
The comparison estimate is applied to the actual resulting histories.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid _root_.LargeTransversals.Upper.Search.Count
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams} {z : Arms G F X σ a}
  {t : Track G z.P σ} {A : Data t} {r : Rates} {u h₀ m loss volume exc : ℕ}
  {fixed : Finset ℕ} {frame : Inherit.Frame z.t} {old : Previous V}
  {ini rev : Bool} {cap k K j : ℕ}

theorem Valid.search_stage (q : A.Valid) (fit : A.Fits F r u h₀)
    (fam : Intersecting F) (fits : r.Fits m loss volume)
    (sub : fixed ⊆ A.stations) (mode : A.Mode r fixed exc)
    (ex : Exclusion t A.labels A.W A.pool A.key A.D A.R fixed A.block A.T A.g A.Z exc)
    (st : Stage A.cfg A.barriers A.W A.g z.t frame old ini rev z.d.length cap k)
    (D_eq : A.D = z.d.support.toFinset) (factor : Form.factor k 1 ≤ r.factor)
    (real : Inherit.Realization z K cap j frame)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length) :
    ∃ S : State A.cfg, S.Safe A.barriers.walls ∧ Nonempty (Solution S F r m loss volume) :=
  q.search fit fam fits sub mode ex (fun _ safe =>
    st.bound safe D_eq fit.labels factor real gain)

end LargeTransversals.Upper.Search.Grid.Data

end

end

section

noncomputable section

/-!
# The search from original links

The ground frame has no ancestors. The comparison can use depth zero,
so no loss is charged for recursive realizations of parent histories.
-/

namespace LargeTransversals.Upper.Search.Initial
open Finset Grow

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {g cap L m loss volume : ℕ} {r : Count.Rates}

theorem Prepared.search (q : Prepared z r.T r.Z g cap L)
    (fam : Intersecting F) (fund : Funds z g r) (fit : r.Fits m loss volume)
    (fac : Form.factor L 1 ≤ r.factor)
    (gain : 4*((z.hi-z.lo)+12*cap) < z.d.length) :
    ∃ S : State (data z r.T r.Z g).cfg, S.Safe (data z r.T r.Z g).barriers.walls ∧
      Nonempty (Count.Solution S F r m loss volume) := by
  have real := (q.ground.stages 0 cap).realization le_rfl
  refine q.valid.search_stage (fits z g r fund) fam fit
    (fixed := (data z r.T r.Z g).fixed) (exc := 0) subset_union_left
    (Or.inl ⟨link z,q.original⟩) q.exclusion q.stage rfl fac real ?_
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using gain

theorem search (z : Arms G F X 0 b) (r : Count.Rates) (g cap L : ℕ)
    (scale : 50 ≤ b.scale) (pos : 0 < g)
    (limit : 100*(r.T+g+1) ≤ z.d.length) (cover : r.T+z.d.length/b.scale+2 ≤ cap)
    (len : z.t.p.length < 2^L) (narrow : 50*cap ≤ z.d.length)
    (fam : Intersecting F) (fund : Funds z g r) (fit : r.Fits m loss volume)
    (fac : Form.factor L 1 ≤ r.factor) :
    ∃ S : State (data z r.T r.Z g).cfg, S.Safe (data z r.T r.Z g).barriers.walls ∧
      Nonempty (Count.Solution S F r m loss volume) := by
  have small := piece z scale
  exact (prepare z r.T r.Z g cap L scale pos limit cover len).search fam fund fit fac (by omega)

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-!
# The search after a common level is selected

The same stationary grid is used in the exclusion, in the actual run
and in the comparison of the first arrivals with the previous supply.
-/

namespace LargeTransversals.Upper.Search.Next.Setup
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X P R D : Finset V} {σ : ℕ} {a : ArmParams}
  {good old : Finset ℕ} {d w g J : ℕ} {s : ℕ → ℕ} {sector : ℕ → ℕ}
  {n radix T B Z factor m loss volume : ℕ}

theorem mode {t : Track G P σ} (q : Setup t F D R good old d w g J s)
    (sel : q.Pick sector n radix T B) (Z factor : ℕ) :
    (q.data sel Z).Mode (q.rates sel Z factor) q.fixed 3 := by
  refine Or.inr ⟨le_rfl,?_⟩
  change (R \ P).card + (∑ i ∈ sel.Y, (sel.S i).card) ≤
    R.card + q.fixed.card + sel.Y.card * (B * logK n)
  exact Nat.add_le_add ((card_le_card sdiff_subset).trans (Nat.le_add_right _ _)) (q.key_cost sel)

variable {z : Arms G F X σ a} {t : Track G z.P σ}
  {frame : Inherit.Frame z.t} {rev : Bool} {cap k K j : ℕ}

/-- The positive-generation interface uses the immediate supply.
The level selector's fixed set already contains every endpoint needed
by the actual local search. -/
theorem search (q : Setup t F z.d.support.toFinset R good old z.d.length w g J s)
    (sel : q.Pick sector n radix T B) (Z factor : ℕ)
    (fam : Intersecting F) (size : Fintype.card V ≤ n)
    (fit : (q.rates sel Z factor).Fits m loss volume)
    (ex : Exclusion t sel.Y (q.win sel.j) sel.pool sel.S z.d.support.toFinset R
      q.fixed q.block T g Z 3)
    {supply : Inherit.Supply z.t frame z.d.support.toFinset cap}
    (sup : Count.Supplied (q.data sel Z).cfg (q.data sel Z).barriers (q.win sel.j) g
      z.d.length cap k supply rev)
    (fac : Form.factor k 1 ≤ factor)
    (real : Inherit.Realization z K cap j frame)
    (gain : 4*((z.hi-z.lo)+12*K*cap+12*cap+σ) < z.d.length) :
    ∃ S : State (q.data sel Z).cfg, S.Safe (q.data sel Z).barriers.walls ∧
      Nonempty (Count.Solution S F (q.rates sel Z factor) m loss volume) := by
  refine (q.valid sel Z).search_stage (q.fits sel Z factor size) fam fit
    (q.stations sel Z).ge (q.mode sel Z factor) ?_ (Count.supply_stage sup) rfl fac real gain
  rw [q.block_eq]
  exact ex

end LargeTransversals.Upper.Search.Next.Setup

end

end

section

noncomputable section

/-! # Immediate parent choices clear of forbidden sites -/

namespace LargeTransversals.Upper.Search.Forbid
open Finset SimpleGraph Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ cap : ℕ} {t : Track G P σ} {A : Frame t}

/-- Different candidate parents have disjoint territories, so the
number spoiled by the forbidden sites cannot exceed the number of sites. -/
theorem one_parent (S : Supply t A D cap) {E : Finset V} {U : Finset ℕ}
    (hU : U ⊆ S.pool) (many : E.card < U.card) :
    ∃ u ∈ U, Disjoint (S.area u) E := by
  classical
  by_contra! bad
  have pick : ∀ u ∈ U, ∃ w ∈ S.area u, w ∈ E :=
    fun u hu => Finset.not_disjoint_iff.mp (bad u hu)
  let f (u : ℕ) := if h : u ∈ U then (pick u h).choose else t.x
  have use : ∀ u ∈ U, f u ∈ S.area u ∧ f u ∈ E := by
    intro u hu
    simp only [f,dite_eq_left hu]
    exact (pick _ hu).choose_spec
  apply many.not_ge
  apply card_le_card_of_injOn f (fun u hu => (use u hu).2)
  intro u hu v hv e
  by_contra ne
  exact Finset.disjoint_left.mp (S.separate _ (hU hu) _ (hU hv) ne)
    (use u hu).1 (e.symm ▸ (use v hv).1)

/-- Extra forbidden parent names need not be charged as sites. -/
theorem parent_avoiding (S : Supply t A D cap) {E : Finset V} {U F : Finset ℕ}
    (hU : U ⊆ S.pool) (many : E.card + F.card < U.card) :
    ∃ u ∈ U, u ∉ F ∧ Disjoint (S.area u) E := by
  have count : E.card < (U \ F).card := by
    have sub : U ⊆ (U \ F) ∪ F := by
      intro u hu
      by_cases e : u ∈ F
      · exact mem_union_right _ e
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,e⟩)
    have lt := many.trans_le ((card_le_card sub).trans (card_union_le _ _))
    exact Nat.lt_of_add_lt_add_right lt
  obtain ⟨u,hu,d⟩ := one_parent S (sdiff_subset.trans hU) count
  exact ⟨u,(mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2,d⟩

/-- Choose the first parent from a prescribed large subfamily. The second
one uses a different name, also when the candidate lists coincide. -/
theorem two_parents (S : Inherit.Supply t A D cap) {y y' : ℕ} {E : Finset V} {U : Finset ℕ}
    (hU : U ⊆ S.parents y) (hu : 20 ≤ U.card)
    (hw : 20 ≤ (S.parents y').card) (he : E.card ≤ 6) :
    ∃ u ∈ U, ∃ v ∈ S.parents y', u ≠ v ∧ Disjoint (S.area u) E ∧ Disjoint (S.area v) E := by
  obtain ⟨u,mu,du⟩ := one_parent S (E:=E) (hU.trans (S.options _)) (by omega)
  obtain ⟨v,mv,ne,dv⟩ := parent_avoiding S (E:=E) (F:={u}) (S.options y')
    (by rw [card_singleton]; omega)
  exact ⟨u,mu,v,mv,fun e => ne (mem_singleton.mpr e.symm),du,dv⟩

end LargeTransversals.Upper.Search.Forbid

end

end
