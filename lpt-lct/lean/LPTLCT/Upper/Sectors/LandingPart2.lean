module

public import LPTLCT.Upper.Sectors.Bisect
public import LPTLCT.Upper.Search.ForbidContact

@[expose] public section

section

noncomputable section

/-!
# Interval assignments for a matching of crossings

Each node gives four contacts, two in each child. The interval from
the first contact to the last is independent of the order requested.
-/

namespace LargeTransversals.Upper.Cube.Land
open Finset Terminal Hull

variable {E : Table} {group target left : ℕ → ℕ} {n g d : ℕ}

structure Bundle (E : Table) (group target : ℕ → ℕ) (d : ℕ) where
  node : Fin 12 → ℕ
  gate : Bool → Fin 12 → ℕ
  unique : Function.Injective node
  injective : ∀ b i c k, gate b i = gate c k → b = c ∧ i = k
  grouped : ∀ b i k, group (gate b i) = group (gate b k)
  distinct : ∀ i k, group (gate false i) ≠ group (gate true k)
  ends : ∀ b i, Bisect.Ends E target d (node i) (gate b i)

namespace Bundle
variable (B : Bundle E group target d)

def gap (i : Fin 12) : Interval :=
  ⟨min (B.ends false i).west (B.ends true i).west,
   max (B.ends false i).east (B.ends true i).east,
   (min_le_left _ _).trans (((B.ends false i).before
     (B.ends false i)).le.trans (le_max_left _ _))⟩

theorem valid (b i) : B.gate b i ∈ labels E := label (B.ends b i).left

theorem starts (i) : (B.gap i).lo ∈ points E := by
  unfold gap
  dsimp
  rcases le_total (B.ends false i).west (B.ends true i).west with h|h
  · rw [min_eq_left h]
    exact point (B.ends _ _).left
  · rw [min_eq_right h]
    exact point (B.ends _ _).left

theorem stops (i) : (B.gap i).hi ∈ points E := by
  unfold gap
  dsimp
  rcases le_total (B.ends false i).east (B.ends true i).east with h|h
  · rw [max_eq_right h]
    exact point (B.ends _ _).right
  · rw [max_eq_left h]
    exact point (B.ends _ _).right

theorem lower (b i) : (B.gap i).lo ≤ (B.ends b i).west := by
  cases b
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem upper (b i) : (B.ends b i).east ≤ (B.gap i).hi := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem gap_apart {i k} (ne : i ≠ k) : (B.gap i).Apart (B.gap k) := by
  rcases lt_or_gt_of_ne (B.unique.ne ne) with lt|lt
  · exact Or.inl ((B.ends false i).apart (B.ends true i) (B.ends false k)
      (B.ends true k) lt)
  · exact Or.inr ((B.ends false k).apart (B.ends true k) (B.ends false i)
      (B.ends true i) lt)

theorem together (ord : Monotone target) (i) :
    target (B.gap i).lo = target (B.gap i).hi := by
  exact ((B.ends false i).target_eq (B.ends true i) ord
    (mem_Icc.mpr ⟨le_rfl,(B.gap i).le⟩)).trans
    ((B.ends false i).target_eq (B.ends true i) ord
      (mem_Icc.mpr ⟨(B.gap i).le,le_rfl⟩)).symm

variable (r : Rows E target left n g)

theorem off (b i) : (r.start _ (B.valid b i)).Apart (B.gap i) := by
  have eq := B.together r.ordered i
  have e := same_between r.ordered eq (B.lower b i)
    (((B.ends b i).before (B.ends b i)).le.trans (B.upper b i))
  exact r.off (B.ends b i).left e (e.trans eq)

/-- An arrow records a receiver meeting another branch's issuing band. -/
def hits (i k : Fin 12) : Prop :=
  ∃ b, ¬(r.start _ (B.valid b k)).Apart (B.gap i)

theorem one (i k m) (hk : B.hits r i k) (hm : B.hits r i m) : k = m := by
  obtain ⟨b,hb⟩ := hk
  obtain ⟨c,hc⟩ := hm
  have eq := r.atMostOne (B.starts i) (B.together r.ordered i)
    (B.valid _ _) (B.valid _ _) hb hc
  exact (B.injective _ _ _ _ eq).2

theorem pick :
    ∃ f : Fin 3 ↪ Fin 12, ∀ b i k, (r.start _ (B.valid b (f i))).Apart (B.gap (f k)) := by
  obtain ⟨f,free⟩ := Bisect.pick_three (B.hits r) (B.one r)
  refine ⟨f,?_⟩
  intro b i k
  by_cases e : k = i
  · subst k
    exact B.off r b _
  by_contra h
  exact free k i e ⟨b,h⟩

include B r in
theorem three : Nonempty (Three E group target left n g) := by
  obtain ⟨f,free⟩ := B.pick r
  let top : Arrange.Top 3 := {
    has := fun _ => true
    gate := fun b i => r.start _ (B.valid b (f i))
    gap := fun i => B.gap (f i)
    gg := by
      intro b i c k ne
      refine r.apart _ _ (fun e => ?_)
      obtain ⟨a,v⟩ := B.injective _ _ _ _ e
      exact ne.elim (fun l => l a) (fun l => l (f.injective v))
    gp := fun b i k _ => free b i k
    pp := fun _ _ _ _ h => B.gap_apart (f.injective.ne h) }
  refine ⟨{ top := top
            gate := fun b i => B.gate b (f i)
            lo := fun i b => (B.ends b (f i)).west
            hi := fun i b => (B.ends (!b) (f i)).east
            all := fun _ => rfl
            valid := fun _ _ => B.valid _ _
            grouped := fun _ _ _ => B.grouped _ _ _
            distinct := fun _ _ => B.distinct _ _
            injective := fun _ _ _ _ h =>
              (B.injective _ _ _ _ h).imp_right (fun e => f.injective e)
            gates := fun _ _ => ⟨rfl,rfl⟩
            bounds := fun b i =>
              ⟨Nat.zero_le _ |>.trans_lt (r.positive _ (B.valid b (f i))),
               r.labels_le _ (B.valid _ _),r.positive _ (B.valid _ _)⟩
            low := fun _ _ => (B.ends _ _).left
            high := fun _ _ => (B.ends _ _).right
            order := fun _ _ => ⟨(B.ends _ _).before (B.ends _ _),
              r.points_le _ (point (B.ends _ _).right)⟩
            within := fun _ _ => ⟨B.lower _ _,B.upper _ _⟩
            ends := fun _ => ⟨B.starts _,B.stops _⟩
            same := fun _ => B.together r.ordered _
            narrow := fun _ => r.short _ (B.starts _) _ (B.stops _)
              (B.together r.ordered _) }⟩

end Bundle

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Excluding a matching of twelve dyadic crossings
-/

namespace LargeTransversals.Upper.Cube.Land
open Finset Terminal

variable {E : Table} {group target left : ℕ → ℕ} {n g : ℕ}

theorem controlled (r : Rows E target left n g) (direct : Direct E group target)
    (no : NoThree E group target left n g) (d : ℕ) :
    Bisect.Controlled (Bisect.Cross E target d) group 12 := by
  refine direct.cross r.ordered ?_
  intro a b ne nodes u v unique hu hv cross
  have apart (i k) : group (u i) ≠ group (v k) := fun e =>
    ne ((cross i).2.2.1.symm.trans (e.trans (cross k).2.2.2))
  let gate := fun c : Bool => if c then v else u
  have supply : ∀ c i, Bisect.Cross E target d (nodes i) (gate c i) := by
    intro c i
    cases c
    · exact (cross i).1
    · exact (cross i).2.1
  let B : Bundle E group target d := {
    node := nodes
    gate := gate
    unique := unique
    injective := by
      intro c i e k h
      cases c <;> cases e
      · exact ⟨rfl,hu h⟩
      · exact False.elim (apart i k (congrArg group h))
      · exact False.elim (apart k i (congrArg group h.symm))
      · exact ⟨rfl,hv h⟩
    grouped := by
      intro c i k
      cases c
      · exact (cross i).2.2.1.trans (cross k).2.2.1.symm
      · exact (cross i).2.2.2.trans (cross k).2.2.2.symm
    distinct := apart
    ends := fun c i => Classical.choice (supply c i).ends }
  exact no (Classical.choice (B.three r))

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Reversing the fresh windows

A member of the contact table is outside its own issuing interval and
outside every pinned station. Both properties survive the coordinate
change, and the reflected target map is nondecreasing.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Terminal

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {q : Joint.Data t} {front : Finset V} {x y u : ℕ}

/-- Left end of the full issuing band in original coordinates. -/
def left (q : Joint.Data t) (y : ℕ) : ℕ := t.p.length - q.last (t.p.length-y)

def band (q : Joint.Data t) (y : ℕ) : Inherit.Band := ⟨y,y-1,left q y⟩

theorem member (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    t.p.length-y ∈ q.labels :=
  Fresh.kept_sub _ ((Fresh.mem_labels h).mp hy).2

theorem lower (h : q.Valid) (hy : y ∈ Fresh.labels q) : left q y < y := by
  have a := (Fresh.mem_labels h).mp hy
  have b := h.window _ (member h hy)
  unfold left
  omega

theorem ordered (h : q.Valid) (hx : x ∈ Fresh.labels q) (hy : y ∈ Fresh.labels q)
    (lt : x < y) : x < left q y := by
  have a := (Fresh.mem_labels h).mp hx
  have b := (Fresh.mem_labels h).mp hy
  have k := h.disjoint _ (member h hy) _ (member h hx) (by omega)
  unfold left
  omega

theorem pins (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    left q y ∈ Fresh.fixed q ∧ y ∈ Fresh.fixed q := by
  obtain ⟨i,_,j⟩ := h.pin (member h hy)
  exact ⟨mem_image_of_mem _ j,mem_image.mpr ⟨_,i,Nat.sub_sub_self
    ((Fresh.mem_labels h).mp hy).1⟩⟩

theorem band_points (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).points = Icc (left q y) y := by
  have lt := lower h hy
  simp only [band,Inherit.Band.points,Inherit.Band.lo,Inherit.Band.hi,
    min_eq_right lt.le,max_eq_left lt.le]

variable [Fintype V] (r : Fresh.Run q front)

theorem no_fixed (hx : x ∈ points r.E) (hy : y ∈ Fresh.fixed q) :
    Fresh.target q x ≠ Fresh.target q y := by
  obtain ⟨⟨i,x⟩,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨_,h,ex,_⟩ := r.mem_E.mp hi
  intro eq
  have e := (Fresh.target_eq h (Nat.sub_le _ _)).mp eq
  rw [Nat.sub_sub_self (r.valid.fixed_le _ hj)] at e
  exact ex ((Grid.refined_single hj e.symm) ▸ hj)

theorem contact_side (hit : (y,x) ∈ r.E) : x < left q y ∨ y < x := by
  obtain ⟨hy,hx,nf,miss,_⟩ := r.mem_E.mp hit
  have h := member r.valid hy
  have a := ((Fresh.mem_labels r.valid).mp hy).1
  have e : t.p.length-x ≠ t.p.length-y := fun e =>
    nf (e.symm ▸ (r.valid.pin h).1)
  have no := mt (r.valid.at_issuer h (Nat.sub_le _ _)).mpr miss
  change ¬(t.p.length-y+1 ≤ t.p.length-x ∧ t.p.length-x ≤ q.last (t.p.length-y)) at no
  unfold left
  omega

theorem rows : Rows r.E (Fresh.target q) (left q) t.p.length q.g where
  ordered := Fresh.target_mono _
  labels_le _ hi := ((Fresh.mem_labels r.valid).mp (r.E_labels hi)).1
  points_le := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact r.bound e he
  positive _ hi := lower r.valid (r.E_labels hi)
  separate _ hi _ hj := ordered r.valid (r.E_labels hi) (r.E_labels hj)
  own _ _ := contact_side r
  avoids _ hx _ hi :=
    ⟨no_fixed r hx (pins r.valid (r.E_labels hi)).1,
     no_fixed r hx (pins r.valid (r.E_labels hi)).2⟩
  short := by
    intro x hx y hy eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    have h := r.bound e he
    have k := r.bound f hf
    have a := Grid.refined_width r.valid.pos ((Fresh.target_eq h k).mp eq).symm
    omega

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Positions and supports for all surviving physical labels

The estimates here also apply to unused labels and to contacts at
pinned stations. Those contacts do not enter the terminal table but
can be selected for a later generation.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

structure Input (z : Arms G F X 0 a) (fr : Frame z.t)
    (q : Joint.Data z.t.reverse) (cap : ℕ) : Prop where
  cycle : q.D = z.d.support.toFinset
  roots : ∀ i ∈ q.labels, z.t.p.length-i ∈ fr.roots
  reserved : fr.reserve ⊆ q.wall
  free : ∀ i ∈ q.labels, Disjoint (q.I i) fr.reserve
  narrow : ∀ i ∈ q.labels, 50*(q.last i-i) ≤ z.d.length
  time : ∀ i ∈ q.labels, q.g+(q.last i-(i+1))+2 ≤ cap

variable {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {q : Joint.Data z.t.reverse} {front : Finset V} {group : ℕ → ℕ} {y x : ℕ}

theorem reverse_length (z : Arms G F X 0 a) :
    z.t.reverse.p.length = z.t.p.length := Walk.length_reverse _

theorem band_eq (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    band q y = Count.band z.t true q.W (z.t.reverse.p.length-y) := by
  have a := ((Fresh.mem_labels h).mp hy).1
  unfold band left Count.band
  simp only [Pattern.flip,ite_true,Joint.Data.W]
  rw [reverse_length] at a ⊢
  congr 1 <;> omega

theorem band_span (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).span z.t =
      z.t.reverse.span (z.t.reverse.p.length-y) (q.last (z.t.reverse.p.length-y)) := by
  obtain ⟨a,b⟩ := h.window _ (member h hy)
  rw [band_eq h hy]
  exact Count.band_span (base := z.t) (rev := true) (W := q.W) rfl a.le b

theorem point_rev (hx : x ≤ z.t.reverse.p.length) :
    z.t.p.getVert x = z.t.reverse.p.getVert (z.t.reverse.p.length-x) := by
  change z.t.p.getVert x = z.t.p.reverse.getVert _
  rw [Walk.getVert_reverse,reverse_length, Nat.sub_sub_self (hx.trans_eq (reverse_length _))]

theorem band_held (r : Fresh.Run q front) (hy : y ∈ Fresh.labels q) :
    (band q y).span z.t ⊆ r.area y := by
  rw [band_span r.valid hy]
  exact fun _ h => Count.area_of_start h

theorem width (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).hi - (band q y).lo =
      q.last (z.t.reverse.p.length-y) - (z.t.reverse.p.length-y) := by
  obtain ⟨lb,ub⟩ := h.window _ (member h hy)
  have hy' := ((Fresh.mem_labels h).mp hy).1
  simp only [band, Band.lo,Band.hi,left]
  omega

theorem band_length (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).hi ≤ z.t.p.length := by
  have hy' := ((Fresh.mem_labels h).mp hy).1
  change max y (left q y) ≤ _
  rw [max_eq_left (lower h hy).le]
  exact hy'.trans_eq (reverse_length _)

theorem band_direction (h : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).Directed false := by
  have a := lower h hy
  change left q y ≤ y - 1 ∧ y - 1 < y
  omega

namespace Input

variable (h : Input z fr q cap)

include h in
theorem root (valid : q.Valid) (hy : y ∈ Fresh.labels q) :
    y ∈ fr.roots := by
  have a := h.roots _ (member valid hy)
  rw [← reverse_length z,Nat.sub_sub_self ((Fresh.mem_labels valid).mp hy).1] at a
  exact a

include h

theorem span_free {i : ℕ} (hi : i ∈ q.labels) :
    Disjoint (z.t.reverse.span i (q.last i)) fr.reserve := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨x,l,u,rfl⟩ := z.t.reverse.mem_span.mp hv
  rcases l.eq_or_lt with rfl|lt
  · have a := fr.free _ (h.roots _ hi)
    rw [show z.t.reverse.p.getVert i = z.t.p.getVert (z.t.p.length - i)
      from Walk.getVert_reverse _ _] at hv'
    exact a hv'
  · exact Finset.disjoint_left.mp (h.free _ hi)
      (z.t.reverse.mem_span.mpr ⟨x,lt,u,rfl⟩) hv'

theorem safe (r : Fresh.Run q front) (hy : y ∈ Fresh.labels q) :
    Disjoint (r.area y) (fr.reserve ∪ z.d.support.toFinset) := by
  rw [← h.cycle,union_comm]
  exact r.core.safe_area r.done.toRecorded r.valid.miss
    (fun _ hv _ => mem_union_left _ (mem_union_left _ (mem_union_left _ (h.reserved hv))))
    (h.span_free (member r.valid hy))

theorem width_le (valid : q.Valid) (hy : y ∈ Fresh.labels q) :
    50 * ((band q y).hi - (band q y).lo) ≤ z.d.length := by
  rw [width valid hy]
  exact h.narrow _ (member valid hy)

theorem short (valid : q.Valid) (hy : y ∈ Fresh.labels q) :
    (band q y).hi - (band q y).lo ≤ cap := by
  rw [width valid hy]
  have a := h.time _ (member valid hy)
  omega

omit h in
theorem anchors (r : Fresh.Run q front) (ha : Reserve.Anchored fr)
    (fixed : Reserve.fixed fr true ⊆ q.fixed) :
    ∀ b ∈ fr.anchors, ∀ v ∈ b.cuts, ∀ x ∈ points r.E,
      Fresh.target q x ≠ Fresh.target q v := by
  intro b hb v hv x hx
  apply no_fixed r hx
  have e : z.t.p.length-v ∈ q.fixed :=
    fixed (mem_image.mpr ⟨v,mem_biUnion.mpr ⟨b,hb,hv⟩,rfl⟩)
  exact mem_image.mpr ⟨_,e,(congrArg (· - (z.t.p.length-v))
    (reverse_length z)).trans (Nat.sub_sub_self (ha b hb v hv).1)⟩

end Input

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Registering the actual histories

An ordinary range cannot contain a stopping contact, even if the range
and the contact have different owners. Each issuing support contains its
entire starting band, so the only possible overlap with a stop is in that
band. Use this for arbitrary choices made after the search.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {q : Joint.Data z.t.reverse} {front : Finset V} {group : ℕ → ℕ} {y x : ℕ}

theorem stopped (r : Fresh.Run q front) (hx : x ∈ points r.E)
    (hy : y ∈ Fresh.labels q) (mem : z.t.p.getVert x ∈ r.area y) :
    x ∈ (band q y).points := by
  obtain ⟨⟨i,w⟩,e,eq⟩ := mem_image.mp hx
  change w = x at eq
  subst w
  obtain ⟨_,hx,_,_,hit⟩ := r.mem_E.mp e
  have reg := Fresh.stop_contact r.sep r.done.toRecorded hit
  have len := (r.valid.window _ (member r.valid hy)).2
  have yn := ((Fresh.mem_labels r.valid).mp hy).1
  rw [point_rev hx] at mem
  have loc := (Count.point_area (A := r.A) (W := q.W) (i := z.t.reverse.p.length-y)
    len (Nat.sub_le _ x)).mp mem
  rw [band_points r.valid hy,mem_Icc]
  rcases loc with ⟨a,b⟩ | ⟨k,h⟩
  · change z.t.reverse.p.length-x ≤ q.last (z.t.reverse.p.length-y) at b
    unfold left
    omega
  · exact False.elim ((r.core.toTerrain.range r.done.toRecorded h).1.2.1 reg)

namespace Input

variable (h : Input z fr q cap)
include h

theorem verified (r : Fresh.Run q front) (hy : y ∈ Fresh.labels q)
    (hx : x ≤ z.t.reverse.p.length)
    (hit : r.A.Contact (z.t.reverse.p.length-y) r.d (z.t.reverse.p.length-x))
    (ne : z.t.reverse.p.length-x ≠ z.t.reverse.p.length-y+1) :
    ∃ job, Count.Verified z.t (band q y) (r.area y)
      (Count.outside r.A (z.t.reverse.p.length-y)) x cap job := by
  have del := Count.contact_delivery r.terrain r.done.toRecorded hit r.dd
  obtain ⟨job,hj⟩ := del.verified r.core r.done.toRecorded
    (base := z.t) (rev := true) rfl ne (h.time _ (member r.valid hy))
  have eq : Pattern.flip true z.t.p.length (z.t.reverse.p.length-x) = x := by
    change z.t.p.length - (z.t.reverse.p.length-x) = x
    rw [← reverse_length z,Nat.sub_sub_self hx]
  rw [eq,← band_eq r.valid hy] at hj
  exact ⟨job,hj⟩

theorem entry (r : Fresh.Run q front) (hit : (y,x) ∈ r.E) :
    ∃ job, Registered z.t (band q y) (r.area y) x cap job ∧
      ∀ b p, Clock.InRange (job.file.book.tags b) p → p ≠ job.stop := by
  obtain ⟨hy,hx,hf,_,contact⟩ := r.mem_E.mp hit
  have ne : z.t.reverse.p.length-x ≠ z.t.reverse.p.length-y+1 := by
    intro eq
    exact hf (eq.symm ▸ (r.valid.pin (member r.valid hy)).2.1)
  obtain ⟨job,hj⟩ := h.verified r hy hx contact ne
  exact ⟨job,hj.toRegistered,hj.clear⟩

/-- The history also exists for a fixed station, as long as the actual
exit used in the next generation lies outside the sender's region. -/
theorem actual (r : Fresh.Run q front) (L : Ladder z M cap j fr group) (hj : 0 < j)
    (hy : y ∈ Fresh.labels q) (hx : x ≤ z.t.p.length)
    (hit : r.A.Contact (z.t.reverse.p.length-y) r.d (z.t.reverse.p.length-x))
    (miss : z.t.p.getVert x ∉ r.area y) :
    ∃ job, Registered z.t (band q y) (r.area y \ fr.tail y) x cap job := by
  have xle := hx.trans_eq (reverse_length z).symm
  have ne : z.t.reverse.p.length-x ≠ z.t.reverse.p.length-y+1 := by
    intro e
    apply miss
    rw [point_rev xle,e]
    exact Count.area_of_start (z.t.reverse.mem_span.mpr
      ⟨_,Nat.le_succ _,(r.valid.window _ (member r.valid hy)).1,rfl⟩)
  obtain ⟨job,hjob⟩ := h.verified r hy xle hit ne
  rw [L.empty_tail hj (h.root r.valid hy),sdiff_empty]
  exact ⟨job,hjob.toRegistered⟩

theorem actual_at (r : Fresh.Run q front) (L : Ladder z M cap j fr group) (hj : 0 < j)
    (hy : y ∈ Fresh.labels q) (hx : x ≤ z.t.p.length)
    (hit : ∃ i, r.A.Contact (z.t.reverse.p.length-y) r.d i ∧
      z.t.reverse.p.getVert i = z.t.p.getVert x)
    (miss : z.t.p.getVert x ∉ r.area y) :
    ∃ job, Registered z.t (band q y) (r.area y \ fr.tail y) x cap job := by
  obtain ⟨i,hi,e⟩ := hit
  rw [point_rev (hx.trans_eq (reverse_length z).symm)] at e
  exact h.actual r L hj hy hx ((z.t.reverse.hp.getVert_injOn hi.1 (Nat.sub_le _ _) e) ▸ hi) miss

end Input

def resources (r : Fresh.Run q front) (h : Input z fr q cap)
    (L : Ladder z M cap j fr group) (hj : 0 < j) : Resources z j cap fr r.E where
  band := band q
  area := r.area
  roots := fun _ hy => h.root r.valid (r.E_labels hy)
  root := fun _ _ => rfl
  port := fun _ _ => (ite_eq_right hj.ne').symm
  aligned := by
    intro y hy
    rw [decide_eq_false hj.ne']
    exact band_direction r.valid (r.E_labels hy)
  length := fun _ hy => band_length r.valid (r.E_labels hy)
  narrow := fun _ hy => h.width_le r.valid (r.E_labels hy)
  held := fun _ hy => band_held r (r.E_labels hy)
  away := fun _ hy => h.safe r (r.E_labels hy)
  tails := by
    intro y _ i hi v _ _
    rw [L.empty_tail hj (h.root r.valid (r.E_labels hi))]
    exact notMem_empty _
  separate := fun _ hy _ hu => r.apart (r.E_labels hy) (r.E_labels hu)
  bounded := fun _ hx => ((rows r).points_le _ hx).trans_eq (reverse_length z)
  stopped := fun _ hx _ hy => stopped r hx (r.E_labels hy)
  own := by
    intro y x hit
    rw [band_points r.valid (r.mem_E.mp hit).1]
    exact (rows r).not_inside hit rfl
  history := fun _ _ => h.entry r

theorem Resources.tail_link {E : Table} (r : Resources z j cap fr E)
    (L : Ladder z M cap j fr group) (hj : 0 < j) (hit : (y,x) ∈ E) :
    ∃ job, Registered z.t (r.band y) (r.area y \ fr.tail y) x cap job := by
  rw [L.empty_tail hj (r.roots (label hit)),sdiff_empty]
  exact r.link hit

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-! # The registered histories at a screened positive generation -/

namespace LargeTransversals.Upper.Cube.Screen
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}
    {v : Slot.Ready u} (a : Screen v)

theorem input (c : First.Context z ξ k M) : Land.Input z v.fr a.q (allowance M z.d.length) where
  cycle := rfl
  roots := a.roots
  reserved := Subset.rfl
  free := by
    intro i hi
    apply (v.windows.free i (a.sub hi)).mono_left
    intro w hw
    obtain ⟨x,l,h,rfl⟩ := z.t.reverse.mem_span.mp hw
    exact z.t.reverse.mem_span.mpr ⟨x,(Nat.le_succ _).trans l,h,rfl⟩
  narrow _ hi := (v.windows.window c.standard (a.sub hi)).2.2.1
  time _ hi := (v.windows.window c.standard (a.sub hi)).2.2.2

def resources (c : First.Context z ξ k M) :
    Land.Resources z (j+1) (allowance M z.d.length) v.fr a.r.E :=
  Land.resources a.r (a.input c) v.ladder (Nat.succ_pos j)

theorem land_group_of {y : ℕ} (hy : y ∈ Fresh.labels a.q) :
    Fresh.group a.q y = v.group y := by
  have h := ((Fresh.mem_labels a.r.valid).mp hy).1
  change v.group (z.t.p.length - (z.t.reverse.p.length-y)) = _
  rw [← Land.reverse_length z,Nat.sub_sub_self h]

theorem land_group (y : ℕ) (hy : y ∈ Terminal.labels a.r.E) :
    Fresh.group a.q y = v.group y := a.land_group_of (a.r.E_labels hy)

theorem land_rows :
    Land.Rows a.r.E (Fresh.target a.q) (Land.left a.q) z.t.p.length a.q.g := by
  rw [← Land.reverse_length z]
  exact Land.rows a.r

theorem land_anchors :
    ∀ B ∈ v.fr.anchors, ∀ y ∈ B.cuts, ∀ x ∈ Terminal.points a.r.E,
      Fresh.target a.q x ≠ Fresh.target a.q y :=
  Land.Input.anchors a.r v.pinned subset_union_right

theorem land_points (c : First.Context z ξ k M) (y : ℕ) (hy : y ∈ Terminal.labels a.r.E) :
    ((a.resources c).band y).points = Icc (Land.left a.q y) y :=
  Land.band_points a.r.valid (a.r.E_labels hy)

end LargeTransversals.Upper.Cube.Screen

end

end

section

noncomputable section

/-! # Realizing the selected orientation of each gap -/

namespace LargeTransversals.Upper.Cube.Land.Three
open Finset Terminal Hull Search Search.Wiring

variable {E : Table} {group target left : ℕ → ℕ} {n g t j : ℕ}
    (C : Three E group target left n g)

theorem gate_has (b i x) :
    (C.top.gate b i).Has x ↔ x ∈ Icc (left (C.gate b i)) (C.gate b i) := by
  rw [Interval.Has,(C.gates _ _).1,(C.gates _ _).2,mem_Icc]

theorem miss (b i k f) :
    C.lo k f ∉ Icc (left (C.gate b i)) (C.gate b i) ∧
    C.hi k f ∉ Icc (left (C.gate b i)) (C.gate b i) := by
  have a := C.top.gp b i k (C.all k)
  obtain ⟨lo,hi⟩ := C.within k f
  have lt := (C.order k f).1
  exact ⟨fun h => a.disjoint ((C.gate_has _ _ _).mpr h) ⟨lo,lt.le.trans hi⟩,
    fun h => a.disjoint ((C.gate_has _ _ _).mpr h) ⟨lo.trans lt.le,hi⟩⟩

theorem width (i f) : C.hi i f - C.lo i f ≤ g := by
  obtain ⟨lo,hi⟩ := C.within i f
  have w := C.narrow i
  omega

theorem hit (b i f) :
    (C.gate b i,if b = f then C.lo i f else C.hi i f) ∈ E := by
  split
  · subst b
    exact C.low _ _
  · rename_i h
    have eq : b = !f := by cases b <;> cases f <;> simp_all
    rw [eq]
    exact C.high _ _

theorem incident (s : Fin t ↪ Fin 3) (f : Flips t) {O : Order j t}
    {low high : Index j t → ℕ} (full : ∀ i, O.has i = true)
    (gaps : ∀ i, low (.gap i) = C.lo (s i) (f i))
    (tops : ∀ i, high (.gap i) = C.hi (s i) (f i)) (b i) :
    (C.gate b (s i),freeMate O low high f b i) ∈ E := by
  rw [freeMate,full,ite_eq_left rfl,gaps,tops]
  exact C.hit _ _ _

/-- No ancestor endpoint can fall inside a receiving gap merely
because the two actual endpoints might be changed after the test. -/
theorem avoids {x : ℕ} (ord : Monotone target)
    (fixed : ∀ u ∈ points E, target u ≠ target x)
    (absent : ∀ y ∈ labels E, x < left y ∨ y < x) :
    ∀ o ∈ C.top.obstacles, ¬o.Has x := by
  intro o ho h
  rcases mem_union.mp ho with a|a
  · obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp a
    have k := mem_Icc.mp ((C.gate_has b i x).mp h)
    have v := absent _ (C.valid b i)
    omega
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact fixed _ (C.ends i).1 (same_between ord (C.same i) h.1 h.2).symm

theorem thin {R : ℕ} {A : Family j R} (ord : Monotone target)
    (fixed : ∀ l b i, ∀ u ∈ points E,
      target u ≠ target (A.slots l b i).lo ∧ target u ≠ target (A.slots l b i).hi)
    (absent : ∀ l b i, ∀ y ∈ labels E,
      ((A.slots l b i).lo < left y ∨ y < (A.slots l b i).lo) ∧
      ((A.slots l b i).hi < left y ∨ y < (A.slots l b i).hi)) :
    Thin A C.top.obstacles := by
  apply thin_of_endpoints
  intro o ho l b i
  exact ⟨C.avoids ord (fun u hu => (fixed l b i u hu).1)
      (fun y hy => (absent l b i y hy).1) o ho,
    C.avoids ord (fun u hu => (fixed l b i u hu).2)
      (fun y hy => (absent l b i y hy).2) o ho⟩

end LargeTransversals.Upper.Cube.Land.Three

end

end

section

noncomputable section

/-!
# Clearance of all six issuing bands and the three receiving intervals

The extreme positions of a local slot are fixed positions of actual
ancestors. No restriction on the other interior positions of the slot
is needed.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Terminal Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {E : Table} {group role target left : ℕ → ℕ} {g y x : ℕ}

theorem Resources.outside (r : Resources z j cap fr E) (hy : y ∈ labels E)
    (hx : x ∈ (r.band y).points) : z.t.p.getVert x ∉ fr.reserve := by
  have p := mem_Icc.mp hx
  exact fun h => Finset.disjoint_left.mp (r.away _ hy)
    (r.held _ hy (z.t.mem_span.mpr ⟨x,p.1,p.2,rfl⟩)) (mem_union_left _ h)

theorem Resources.old_outside (r : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (r.band y).points = Icc (left y) y)
    (hy : y ∈ labels E) (hx : z.t.p.getVert x ∈ fr.reserve) :
    x < left y ∨ y < x := by
  by_contra! h
  exact r.outside hy ((eq y hy).symm ▸ mem_Icc.mpr h) hx

theorem Resources.uncut (r : Resources z j cap fr E) (hj : 0 < j)
    (hy : y ∈ labels E) (U : Finset V) :
    z.t.p.getVert (y-1) ∉ region fr U ∧ z.t.p.getVert y ∉ region fr U := by
  have safe (x : ℕ) (h : x ∈ (r.band y).cuts) :
      z.t.p.getVert x ∉ region fr U :=
    fun m => r.outside hy ((r.aligned _ hy).cuts h) (mem_sdiff.mp m).1
  apply And.intro <;> apply safe <;>
    simp [Band.cuts,r.root _ hy,r.port _ hy,hj.ne']

theorem local_anchor (L : Ladder z M cap j fr role) {l : Fin j} {b : ℕ} {Y : Finset ℕ}
    {i : Fin (slotCount M)} {p : ℕ} (sub : Y ⊆ L.fiber 0 b)
    (hp : p ∈ L.localOptions l Y i) : (L.layer l).band p ∈ fr.anchors := by
  have incl := L.fixed_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at incl
  exact incl ((L.layer l).fixed _ (L.eligible (L.local_sub l sub i hp)))

namespace Three

variable (C : Three E group target left z.t.p.length g)

def people (b) := univ.image (C.gate b)

def familyName (role : ℕ → ℕ) (b : Bool) := role (C.gate b 0)

theorem people_mem (b i) : C.gate b i ∈ C.people b := mem_image_of_mem _ (mem_univ i)

theorem people_ne (b : Bool) : (C.people b).Nonempty := ⟨_,C.people_mem b 0⟩

theorem group_sub (L : Ladder z M cap j fr role) (roots : labels E ⊆ fr.roots)
    (agree : ∀ y ∈ labels E, group y = role y) (b) :
    C.people b ⊆ L.fiber 0 (C.familyName role b) := by
  rw [L.fiber_top]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨roots (C.valid b i),
    ((agree _ (C.valid b i)).symm.trans (C.grouped _ _ 0)).trans (agree _ (C.valid b 0))⟩

theorem pick (L : Ladder z M cap j fr role) (hj : 0 < j) (depth : j ≤ M)
    (r : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (r.band y).points = Icc (left y) y)
    (ord : Monotone target) (pinned : Reserve.Anchored fr)
    (anchors : ∀ B ∈ fr.anchors, ∀ v ∈ B.cuts, ∀ x ∈ points E, target x ≠ target v)
    {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
    (sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)) (ne : ∀ b, (Y b).Nonempty) :
    Nonempty (Pick (Family.ofLocal L hj grp Y sub ne) C.top.obstacles) := by
  apply Hull.pick_endpoints depth _ _ C.top.small
  intro o ho l b i
  obtain ⟨p,hp,lp⟩ := Family.lo_local L hj grp Y sub ne l b i
  obtain ⟨q,hq,hq'⟩ := Family.hi_local L hj grp Y sub ne l b i
  rw [lp,hq']
  have free (B) (hB : B ∈ fr.anchors) (x : ℕ) (hx : x ∈ B.cuts) : ¬ o.Has x :=
    C.avoids ord (anchors B hB x hx)
      (fun _ hy => r.old_outside eq hy (pinned B hB x hx).2) o ho
  exact ⟨free _ (local_anchor L (sub b) hp) _ (Forbid.Arena.endpoints _).1,
    free _ (local_anchor L (sub b) hq) _ (Forbid.Arena.endpoints _).2⟩

end Three

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-!
# Excluding three disjoint, independently reversible landings

Choose the slot intervals before asking the parity test to choose its
indices and order. Only then mark the actual selected landing points
as exceptions for the ancestor chains.
-/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Search Search.Inherit Search.Wiring Terminal Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap t : ℕ} {fr : Frame z.t}
    {E : Table} {group role target left : ℕ → ℕ} {g : ℕ}

namespace Three

variable (C : Three E group target left z.t.p.length g)
    (s : Fin t ↪ Fin 3) (f : Flips t)

def stops (z : Arms G F X 0 a) (C : Three E group target left z.t.p.length g)
    (s : Fin t ↪ Fin 3) (f : Flips t) : Finset V :=
  (univ.image fun i => z.t.p.getVert (C.lo (s i) (f i))) ∪
    (univ.image fun i => z.t.p.getVert (C.hi (s i) (f i)))

theorem few (le : t ≤ 3) : (C.stops z s f).card ≤ 100 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_univ,Fintype.card_fin]
  omega

theorem clear (fr : Frame z.t) (i : Fin t) :
    z.t.p.getVert (C.lo (s i) (f i)) ∉ region fr (C.stops z s f) ∧
    z.t.p.getVert (C.hi (s i) (f i)) ∉ region fr (C.stops z s f) :=
  ⟨fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
    fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩

theorem landings (R : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (le : t ≤ 3) {O : Order j t} (full : ∀ i, O.has i = true)
    (u v : Fin j → Bool → Fin t → ℕ) :
    Opening.Landings R O
      (Arrange.low (fun b i => C.gate b (s i)) (fun i => C.lo (s i) (f i)) u)
      (Arrange.high (fun b i => C.gate b (s i)) (fun i => C.hi (s i) (f i)) v)
      (fun b i => C.gate b (s i)) (C.stops z s f) := by
  refine ⟨le,full,fun _ _ => rfl,fun _ _ => rfl,?_,C.clear s f fr⟩
  intro b i k
  rw [eq _ (C.valid b (s i))]
  exact C.miss b (s i) (s k) (f k)

theorem exclude (L : Ladder z M cap j fr role) (hj : 0 < j)
    {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
    {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
    (P : Arrange.PairPlan (Family.ofLocal L hj grp Y sub ne) (C.top.restrict s))
    (R : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : g ≤ cap) (live : ∀ b i, C.gate b (s i) ∈ Y b) : False := by
  have ft := C.fits s P.f
  have full (i) : P.O.has i = true := by rw [P.has]; exact C.all (s i)
  have le : t ≤ 3 := by have := P.size; omega
  apply P.exclude depth charge pos ft live (C.few s P.f le)
    (fun i _ => (C.width (s i) (P.f i)).trans short)
    (fun b i => R.uncut hj (C.valid b (s i)) _)
    (fun i _ => C.clear s P.f fr i)
  intro u v
  dsimp only
  intro h ports w p c
  apply Opening.gaps c (C.landings s P.f R eq le full u v) hj ports
  exact C.incident s P.f full (fun _ => rfl) (fun _ => rfl)

end Three

theorem noThree (R : Resources z j cap fr E)
    (L : Ladder z M cap j fr role) (hj : 0 < j)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : g ≤ cap)
    (agree : ∀ y ∈ labels E, group y = role y)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (ord : Monotone target) (pinned : Reserve.Anchored fr)
    (anchors : ∀ B ∈ fr.anchors, ∀ v ∈ B.cuts, ∀ x ∈ points E, target x ≠ target v) :
    NoThree E group target left z.t.p.length g := by
  intro C
  obtain ⟨p⟩ := C.pick L hj depth R eq ord pinned anchors
    (C.group_sub L R.roots agree) C.people_ne
  obtain ⟨t,s,⟨P⟩⟩ := Arrange.parity C.top hj p
  exact C.exclude s L hj P R eq depth charge pos short
    (fun b i => C.people_mem b (s i))

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-! # Three-pair exclusion at the screened generation -/

namespace LargeTransversals.Upper.Cube.Screen
open Finset SimpleGraph Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}
    {v : Slot.Ready u} (a : Screen v)

theorem land_noThree (c : First.Context z ξ k M) (depth : j+1 ≤ M) :
    Land.NoThree a.r.E (Fresh.group a.q) (Fresh.target a.q)
      (Land.left a.q) z.t.p.length a.q.g := by
  have bound : mesh M z.d.length ≤ allowance M z.d.length :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans c.cover)
  exact Land.noThree (a.resources c) v.ladder (Nat.succ_pos j) depth
    (c.thresholds.ret.charge_cap z c.standard) (c.positive.trans_le bound) bound
    a.land_group (a.land_points c) (Fresh.target_mono _) v.pinned a.land_anchors

end LargeTransversals.Upper.Cube.Screen

end

end

section

noncomputable section

/-!
# The three orders in the one-receiver test

When the receiving interval is between the two issuing bands, use
the opposite order of the contacts. In both exterior cases the contacts
are taken in the same order as the issuing bands.
-/

namespace LargeTransversals.Upper.Cube.Land
open Finset Search Search.Splice Search.Pattern

inductive Place
  | west
  | middle
  | east
  deriving DecidableEq

namespace Place

def cuts (s : Place) (i j x y : ℕ) : List Splice.Cut :=
  match s with
  | .west => [⟨x,y,0,1⟩,⟨i-1,i,0,12⟩,⟨j-1,j,1,12⟩]
  | .middle => [⟨i-1,i,0,12⟩,⟨x,y,1,0⟩,⟨j-1,j,1,12⟩]
  | .east => [⟨i-1,i,0,12⟩,⟨j-1,j,1,12⟩,⟨x,y,0,1⟩]

def ordered (s : Place) (i j x y : ℕ) : Prop :=
  match s with
  | .west => y < i-1
  | .middle => i < x ∧ y < j-1
  | .east => j < x

def first (s : Place) (x y : ℕ) : ℕ := if s = middle then y else x

def second (s : Place) (x y : ℕ) : ℕ := if s = middle then x else y

variable (s : Place) {i j x y n d k a : ℕ}

theorem layout (pos : 0 < i) (apart : i < j-1) (bound : j ≤ n)
    (xy : x < y) (up : y ≤ n) (whereAt : s.ordered i j x y) :
    Splice.Layout n (s.cuts i j x y) := by
  refine ⟨?_,?_,?_,?_⟩
  · cases s <;> simp [cuts]
  · intro c hc
    cases s <;> simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc <;>
      rcases hc with rfl | rfl | rfl <;> dsimp only <;> omega
  · cases s <;> simp [ordered,cuts] at whereAt ⊢ <;> omega
  · cases s <;> simp only [cuts,cutWord,List.map_cons,List.map_nil,Splice.Cut.word] <;>
      apply check_sound (passes := 3) <;> decide

theorem length (i j x y : ℕ) : (s.cuts i j x y).length = 3 := by
  cases s <;> rfl

theorem narrow (unit : 50 ≤ d) (width : 50*(y-x) ≤ d) :
    ∀ c ∈ s.cuts i j x y, 50*(c.hi - c.lo) ≤ d := by
  intro c hc
  cases s <;> simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc <;>
    rcases hc with rfl | rfl | rfl <;> dsimp only <;> omega

theorem gates (i j x y : ℕ) :
    (⟨i-1,i,0,12⟩ : Splice.Cut) ∈ s.cuts i j x y ∧
    (⟨j-1,j,1,12⟩ : Splice.Cut) ∈ s.cuts i j x y := by
  cases s <;> simp [cuts]

theorem ports :
    port (s.cuts i j x y) k a ↔
      (k = 0 ∧ (a = i-1 ∨ a = s.first x y)) ∨
      (k = 1 ∧ (a = j-1 ∨ a = s.second x y)) ∨
      (k = 12 ∧ (a = i ∨ a = j)) := by
  cases s <;> simp [port,cuts,first,second] <;> grind

theorem exposed {pos : Fin 2 → ℕ} (lt : i < j) (h : Direct.Pos pos i j) :
    Exposed (s.cuts i j x y) pos 12 := by
  have diff : pos 0 ≠ pos 1 := by unfold Direct.Pos at h; omega
  have two (p : Fin 2) : p = 0 ∨ p = 1 := by omega
  refine ⟨?_,?_⟩
  · intro p q e
    rcases two p with rfl|rfl <;> rcases two q with rfl|rfl
    · rfl
    · exact (diff e).elim
    · exact (diff e.symm).elim
    · rfl
  · intro b z hb
    have iff : (∃ p, b = dLetter 12 p ∧ z = pos p) ↔
        b = 12 ∧ (z = pos 0 ∨ z = pos 1) := by
      constructor
      · rintro ⟨p,e,rfl⟩
        rcases two p with rfl|rfl
        · exact ⟨e,Or.inl rfl⟩
        · exact ⟨e,Or.inr rfl⟩
      · rintro ⟨e,k|k⟩
        · exact ⟨0,e,k⟩
        · exact ⟨1,e,k⟩
    rw [s.ports,iff]
    rcases h with ⟨a,e⟩|⟨a,e⟩ <;> rw [a,e] <;> grind

end Place

end LargeTransversals.Upper.Cube.Land

end

end

section

noncomputable section

/-! # Choosing the pair of histories that closes a single circuit -/

namespace LargeTransversals.Upper.Cube.Land
open SimpleGraph Finset Terminal Search Search.Splice Search.Pattern

variable {E : Terminal.Table} {target left : ℕ → ℕ} {i j n g d x y u v : ℕ}

structure Choice (E : Terminal.Table) (target : ℕ → ℕ) (i j : ℕ) where
  s : Place
  x : ℕ
  y : ℕ
  ij : i < j
  xy : x < y
  same : target x = target y
  order : s.ordered i j x y
  first : (i,s.first x y) ∈ E
  second : (j,s.second x y) ∈ E

theorem choose (r : Rows E target left n g) (ij : i < j)
    (xy : x < y) (uv : u < v)
    (sy : target x = target y) (su : target x = target u) (sv : target x = target v)
    (ix : (i,x) ∈ E) (jy : (j,y) ∈ E) (ju : (j,u) ∈ E) (iv : (i,v) ∈ E) :
    Nonempty (Choice E target i j) := by
  have li := r.positive i (label ix)
  have lj := r.positive j (label jy)
  rcases r.side ix sy with west | after
  · exact ⟨⟨.west,x,y,ij,xy,sy,show y < i-1 by omega,ix,jy⟩⟩
  rcases r.side jy sy.symm with before | east
  · have ai : i < u := by
      by_contra! le
      exact (r.avoids _ (point ju) _ (label ix)).2
        (same_between r.ordered (su.symm.trans sy) le after.le).symm
    have bj : v < left j := by
      by_contra! le
      exact (r.avoids _ (point ix) _ (label jy)).1
        (same_between r.ordered sv before.le le).symm
    exact ⟨⟨.middle,u,v,ij,uv,su.symm.trans sv,
      show i < u ∧ v < j-1 by omega,iv,ju⟩⟩
  · exact ⟨⟨.east,x,y,ij,xy,sy,east,ix,jy⟩⟩

namespace Choice

variable (c : Choice E target i j)

def cuts := c.s.cuts i j c.x c.y

def gate (b : Bool) := if b then j else i

def stop (b : Bool) := if b then c.s.second c.x c.y else c.s.first c.x c.y

theorem incident (b : Bool) : (gate (i := i) (j := j) b,c.stop b) ∈ E := by
  cases b
  · exact c.first
  · exact c.second

include c in
theorem valid (b : Bool) : gate (i := i) (j := j) b ∈ labels E :=
  label (c.incident b)

theorem receiver (b : Bool) : target (c.stop b) = target c.x := by
  unfold stop Place.first Place.second
  split_ifs <;> first | exact c.same.symm | rfl

theorem ends : c.x ∈ points E ∧ c.y ∈ points E := by
  have a := point c.first
  have b := point c.second
  by_cases e : c.s = .middle
  · simp only [Place.first,Place.second,ite_eq_left e] at a b
    exact ⟨b,a⟩
  · simp only [Place.first,Place.second,ite_eq_right e] at a b
    exact ⟨a,b⟩

include c in
theorem distinct : Function.Injective (gate (i := i) (j := j)) := by
  intro b a h
  have lt := c.ij
  cases b <;> cases a <;> simp [gate] at h ⊢ <;> omega

theorem apart (r : Rows E target left n g) (a b) :
    c.stop a ∉ Icc (left (gate (i := i) (j := j) b)) (gate (i := i) (j := j) b) :=
  r.not_inside (c.incident b) ((c.receiver b).trans (c.receiver a).symm)

theorem layout (r : Rows E target left n g) : Splice.Layout n c.cuts := by
  have h := r.positive _ (label c.first)
  have k := r.positive _ (label c.second)
  have p := r.separate _ (label c.first) _ (label c.second) c.ij
  exact c.s.layout (by omega) (by omega) (r.labels_le _ (label c.second)) c.xy
    (r.points_le _ c.ends.2) c.order

theorem test {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {t : Track G P 0} {A : Inherit.Frame t}
    (r : Rows E target left t.p.length g)
    (hi : i ∈ A.roots) (hj : j ∈ A.roots) (hg : 0 < g) (small : 50*g ≤ d) :
    ∃ pos : Fin 2 → ℕ, Direct.Pos pos i j ∧
      Inherit.Test t d A pos c.cuts (edgeSet t c.cuts) := by
  have width := Nat.mul_le_mul_left 50 (r.short _ c.ends.1 _ c.ends.2 c.same)
  have count : c.cuts.length = 3 := c.s.length _ _ _ _
  have few : (edgeSet t c.cuts).card ≤ 100 := (edgeSet_card_le _ _).trans (by omega)
  exact Direct.constructWith false (c.layout r) (fun _ h => c.s.exposed c.ij h)
    (count.trans_le (by decide)) (c.s.narrow (by omega) (width.trans small)) hi hj few (Subset.refl _)

end Choice

end LargeTransversals.Upper.Cube.Land

end

end
