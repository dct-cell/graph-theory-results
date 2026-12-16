module

public import LPTLCT.Upper.Physical.DonorDefs
public import LPTLCT.Upper.Rail.Detours
public import LPTLCT.Upper.Physical.Greedy
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-- The receiving rows after removing the two forming the ear and the
columns that interfere with its chosen return paths. The entry set E
still contains the full rows, before restricting them to the donor list. -/
structure Receivers (C : Class A) (H : Finset V) (r0 Δ : ℕ) where
  E : Table V m
  sub : E ⊆ C.entries
  clear : C.ClearStarts
  rows : ∀ i ∈ Table.rows E, Disjoint ((R.row i).C ∪ (R.row i).J) H
  gates : Disjoint (Table.gates E) H
  dense : ∀ i ∈ Table.rows E, r0 ≤ (Table.terms E i).card
  max_degree : ∀ y ∈ Table.gates E, (Table.parents E y).card ≤ 32*Δ

namespace Receivers

variable (X : Receivers C H r0 Δ)

/-- All the donor labels survive in many receiving rows. -/
def Many (W : Finset V) : Prop :=
  ∀ y ∈ W, Δ ≤ (Table.parents X.E y).card

/-- The positions to be used in row i when the donor list is W. -/
def marks (W : Finset V) (i : Fin m) : Finset V := W ∩ Table.terms X.E i

/-- The physical path of a retained incidence. -/
abbrev spoke {i : Fin m} {y : V} (e : (i,y) ∈ X.E) := C.path i y (X.sub e)

/-- Data after sampling the set U from W and taking P to avoid the
resulting protected graph Z. The larger block J is chosen only now.
The paths to J may have length zero. -/
structure Cover (W U Z P J : Finset V) (σ : ℕ) where
  member : Deficit G P σ
  block : BlockOff G J P
  long : 100*(σ+1) ≤ circumference G J
  sample : U ⊆ W
  inside_sample : U ⊆ Z
  safe : Disjoint P W
  away : Disjoint P Z
  connected : ConnectedOn G Z
  rows : ∀ i ∈ Table.rows X.E, Disjoint ((R.row i).C ∪ (R.row i).J) Z
  gates : Disjoint (Table.gates X.E \ U) Z
  tail : ∀ y : ↥U, Link G {y.val} J
  inside : ∀ y, (tail y).verts ⊆ Z
  separate : Pairwise fun i j => Disjoint (tail i).verts (tail j).verts

end Receivers

/-- Common allowance for a set of disjoint visits to P, or for a
family of paths requiring the clipping argument. -/
def dirt (n c : ℕ) := 10000 * (n+c) * (Nat.log 2 c + 1) / c

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Positions on the receiving rows

An incidence gets the index of its departure point on the extended
starting path. The order is local to the row. -/

private lemma ordered_exists {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (inj : Set.InjOn f s) :
    ∃ l : List α, l.toFinset = s ∧ l.Pairwise (fun x y => f x < f y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,amin⟩ := exists_min_image s f hs
      obtain ⟨l,el,lp⟩ := ih (s.erase a) (erase_ssubset ha)
        (inj.mono (by exact_mod_cast erase_subset a s))
      refine ⟨a :: l, by rw [List.toFinset_cons,el,insert_erase ha],
        List.pairwise_cons.mpr ⟨?_,lp⟩⟩
      intro y hy
      have hye : y ∈ s.erase a := el ▸ (List.mem_toFinset.mpr hy)
      obtain ⟨ne,hys⟩ := mem_erase.mp hye
      exact lt_of_le_of_ne (amin y hys) (fun h => ne (inj hys ha h.symm))
    · exact ⟨[],by simp [not_nonempty_iff_eq_empty.mp hs]⟩

namespace Receivers
variable (X : Receivers C H r0 Δ) {i : Fin m} {y z : V}

def pos (i : Fin m) (y : V) : ℕ :=
  if e : (i,y) ∈ X.E then (R.row i).path.support.idxOf (X.spoke e).x else 0

theorem pos_eq (e : (i,y) ∈ X.E) :
    X.pos i y = (R.row i).path.support.idxOf (X.spoke e).x := by simp [pos,e]

theorem start_mem (e : (i,y) ∈ X.E) : (X.spoke e).x ∈ (R.row i).J :=
  (R.row i).inside (mem_inter.mp (X.spoke e).hx).1

theorem pos_le (e : (i,y) ∈ X.E) : X.pos i y ≤ (R.row i).path.length := by
  rw [X.pos_eq e]
  have h := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (X.start_mem e))
  rw [Walk.length_support] at h
  exact Nat.le_of_lt_succ h

theorem get_pos (e : (i,y) ∈ X.E) :
    (R.row i).path.getVert (X.pos i y) = (X.spoke e).x := by
  rw [X.pos_eq e]
  exact (R.row i).path.getVert_support_idxOf (List.mem_toFinset.mp (X.start_mem e))

theorem pos_inj (e : (i,y) ∈ X.E) (f : (i,z) ∈ X.E)
    (same : X.pos i y = X.pos i z) : y = z := by
  by_contra ne
  have eq := (X.get_pos e).symm.trans
    ((congrArg (R.row i).path.getVert same).trans (X.get_pos f))
  apply disjoint_left.mp (C.line_disjoint (X.sub e) (X.sub f) ne) (X.spoke e).x_mem
  rw [eq]
  exact (X.spoke f).x_mem

theorem mem_marks : y ∈ X.marks W i ↔ y ∈ W ∧ (i,y) ∈ X.E := by
  simp only [marks,mem_inter,Table.mem_terms]

theorem ordered_ex (W : Finset V) (i : Fin m) :
    ∃ l : List V, l.toFinset = X.marks W i ∧
      l.Pairwise (fun y z => X.pos i y < X.pos i z) :=
  ordered_exists _ _ (fun _ hy _ hz =>
    X.pos_inj (X.mem_marks.mp hy).2 (X.mem_marks.mp hz).2)

def ordered (W : Finset V) (i : Fin m) : List V := Classical.choose (X.ordered_ex W i)

@[simp] theorem ordered_set (W : Finset V) (i : Fin m) :
    (X.ordered W i).toFinset = X.marks W i := (Classical.choose_spec (X.ordered_ex W i)).1

theorem ordered_lt (W : Finset V) (i : Fin m) :
    (X.ordered W i).Pairwise (fun y z => X.pos i y < X.pos i z) :=
  (Classical.choose_spec (X.ordered_ex W i)).2

theorem ordered_nodup (W : Finset V) (i : Fin m) : (X.ordered W i).Nodup :=
  (X.ordered_lt W i).imp (fun h e => (ne_of_lt h) (congrArg (X.pos i) e))

theorem ordered_len (W : Finset V) (i : Fin m) :
    (X.ordered W i).length = (X.marks W i).card := by
  rw [← X.ordered_set W i,List.toFinset_card_of_nodup (X.ordered_nodup W i)]

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-!
# Realizing an alternating chain as a path

Successive steps share a single labelled point. Their private sets are
disjoint and avoid every label. The conclusion accounts for every edge of
each selected step, and also covers a chain of length zero.
-/

theorem assemble {n : ℕ} (label : Fin (n+1) → V) (inj : Function.Injective label)
    (body : Fin n → Finset V) (apart : Pairwise (fun i j => Disjoint (body i) (body j)))
    (off : ∀ i j, label j ∉ body i) (len : Fin n → ℕ)
    (step : ∀ i : Fin n, ∃ p : G.Walk (label i.castSucc) (label i.succ),
      p.IsPath ∧ len i ≤ p.length ∧
      p.support.toFinset ⊆ insert (label i.castSucc) (insert (label i.succ) (body i))) :
    ∃ p : G.Walk (label 0) (label (Fin.last n)),
      p.IsPath ∧ (∑ i, len i) ≤ p.length ∧
      p.support.toFinset ⊆ univ.image label ∪ univ.biUnion body := by
  induction n with
  | zero =>
    refine ⟨.nil,.nil,by simp,?_⟩
    simp only [Walk.support_nil,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
    exact singleton_subset_iff.mpr (mem_union_left _ (mem_image_of_mem label (mem_univ 0)))
  | succ n ih =>
    let rest (i : Fin (n+1)) := label i.succ
    let cell (i : Fin n) := body i.succ
    obtain ⟨q,hq,lq,sq⟩ :=
      ih rest (inj.comp (Fin.succ_injective _)) cell (fun i j ne =>
        apart ((Fin.succ_injective _).ne ne)) (fun i j => off _ _) (fun i => len i.succ)
        (fun i => step i.succ)
    have firstStep := step 0
    simp only [Fin.castSucc_zero] at firstStep
    obtain ⟨p,hp,lp,sp⟩ := firstStep
    have clean : ∀ v ∈ p.support, v ∈ q.support → v = label (Fin.succ (0 : Fin (n+1))) := by
      intro v hv hw
      have a := mem_insert.mp (sp (List.mem_toFinset.mpr hv))
      have b := mem_union.mp (sq (List.mem_toFinset.mpr hw))
      rcases a with first | a
      · rcases b with hit | hit
        · obtain ⟨i,_,eq⟩ := mem_image.mp hit
          have ee : i.succ = 0 := inj (eq.trans first)
          exact (Fin.succ_ne_zero _ ee).elim
        · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hit
          exact (off i.succ _ (first ▸ hi)).elim
      rcases mem_insert.mp a with e | bx
      · exact e
      rcases b with hit | hit
      · obtain ⟨i,_,eq⟩ := mem_image.mp hit
        change label i.succ = v at eq
        exact (off 0 i.succ (eq.symm ▸ bx)).elim
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hit
        exact (Finset.disjoint_left.mp (apart (Fin.succ_ne_zero i)) hi bx).elim
    refine ⟨p.append q,join_path hp hq clean,?_,?_⟩
    · rw [Fin.sum_univ_succ,Walk.length_append]
      exact Nat.add_le_add lp lq
    rw [vertices_append]
    apply union_subset
    · refine sp.trans (insert_subset (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
        (insert_subset (mem_union_left _ (mem_image_of_mem _ (mem_univ _))) ?_))
      exact fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨0,mem_univ _,h⟩)
    · refine sq.trans (union_subset_union ?_ ?_)
      · intro v hv
        obtain ⟨i,_,eq⟩ := mem_image.mp hv
        exact mem_image.mpr ⟨i.succ,mem_univ _,eq⟩
      · intro v hv
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨i.succ,mem_univ _,hi⟩

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-!
# Linkage to the donor interval and replacing it in an ear

The replacement may keep arbitrary old vertices of the interval. No vertex
of the two remaining portions of the ear is used except at the two joints.
-/

variable {D Z U J P : Finset V} {e : Ear G D} {h : ℕ}
  {gate : Fin h → Fin 3 → V}

/-- Simultaneous attachments of the designated gates to the donor interval. -/
structure Anchors (e : Ear G D) (Z : Finset V) (gate : Fin h → Fin 3 → V) where
  back : ∀ i a, Link G {gate i a} e.I
  apart : Pairwise (fun i j : Fin h × Fin 3 =>
    Disjoint (back i.1 i.2).verts (back j.1 j.2).verts)
  inside : ∀ i a, (back i a).verts ⊆ Z
  off : ∀ i a, Disjoint (back i a).verts D
  touch : ∀ i a, (back i a).verts ∩ e.verts ⊆ e.I

/-- At most three designations per group must be accommodated simultaneously.
Singleton groups cover the case of a fully disjoint linkage. -/
def Attached (e : Ear G D) (Z U : Finset V) (grp : V → Finset V) (h : ℕ) : Prop :=
  ∀ gate : Fin h → Fin 3 → V,
    Function.Injective (fun z : Fin h × Fin 3 => gate z.1 z.2) →
    (∀ i a, gate i a ∈ U) →
    (∀ y ∈ U, #{z : Fin h × Fin 3 | gate z.1 z.2 ∈ grp y} ≤ 3) →
    Nonempty (Anchors e Z gate)

namespace Ear

variable (e : Ear G D)

/-- Replacing the middle of an ear by a path supported outside its two
flanks. Keeping old contacts with the interval is allowed. -/
theorem replace_middle {q : G.Walk e.x e.y} (simple : q.IsPath)
    (meet : q.support.toFinset ∩ e.verts ⊆ e.I) (off : Disjoint q.support.toFinset D) :
    Exterior D (e.before.append (q.append e.after)) := by
  have front : e.before.support.toFinset ⊆ e.verts := by
    rw [verts,p,vertices_append]
    exact subset_union_left
  have back : e.after.support.toFinset ⊆ e.verts := by
    rw [verts,p,vertices_append,vertices_append]
    exact subset_union_right.trans subset_union_right
  have tail : (q.append e.after).IsPath := by
    apply join_path simple e.simple.of_append_right.of_append_right
    intro v hv hw
    have mid := meet (mem_inter.mpr ⟨List.mem_toFinset.mpr hv,
      back (List.mem_toFinset.mpr hw)⟩)
    exact join_unique e.simple.of_append_right (List.mem_toFinset.mp mid) hw
  constructor
  · refine join_path e.simple.of_append_left tail ?_
    intro v hv hw
    apply join_unique e.simple hv
    rw [Walk.mem_support_append_iff] at hw ⊢
    exact hw.imp_left fun h => List.mem_toFinset.mp (meet
      (mem_inter.mpr ⟨List.mem_toFinset.mpr h,front (List.mem_toFinset.mpr hv)⟩))
  · intro v hv hd
    apply e.outside.2 _ _ hd
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff] at hv ⊢
    exact hv.imp_right fun h => Or.inr (h.resolve_left fun m =>
      Finset.disjoint_left.mp off (List.mem_toFinset.mpr m) hd)

/-- A legal replacement for the donor interval cannot be longer than the
circumference of the maximal missed block. -/
theorem middle_bound {x : V} (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (dj : D ⊆ J) (block : BlockOff G J P)
    (safe : Disjoint P e.verts) {q : G.Walk e.x e.y} (simple : q.IsPath)
    (meet : q.support.toFinset ∩ e.verts ⊆ e.I) (off : Disjoint q.support.toFinset D)
    (away : Disjoint q.support.toFinset P) :
    q.length ≤ circumference G J := by
  have ext := e.replace_middle simple meet off
  have clean : Disjoint (e.before.append (q.append e.after)).support.toFinset P := by
    rw [vertices_append,vertices_append]
    rw [verts,p,vertices_append,vertices_append] at safe
    obtain ⟨h,h'⟩ := disjoint_union_right.mp safe
    exact disjoint_union_left.mpr ⟨h.symm,
      disjoint_union_left.mpr ⟨away,(disjoint_union_right.mp h').2.symm⟩⟩
  have cap := block.ear_bound cycle (base.symm ▸ dj)
    (show e.u ∈ d.support.toFinset from base.symm ▸ e.hu)
    (show e.v ∈ d.support.toFinset from base.symm ▸ e.hv)
    e.ne (show Exterior d.support.toFinset _ from by rw [base]; exact ext) clean
  rw [Walk.length_append,Walk.length_append] at cap
  omega

end Ear

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-!
# Three-terminal subgraphs and attachments to the ear

One connector will eventually be chosen per subgraph. We may therefore use
different routes between its different pairs of terminals. All their internal
vertices remain within that subgraph's private region.
-/

variable {D Z U J P : Finset V} {e : Ear G D} {h w : ℕ}
  {gate : Fin h → Fin 3 → V}

/-- The usable private vertices and guaranteed passages for each triple. -/
structure Cables (G : SimpleGraph V) (Z P : Finset V) (gate : Fin h → Fin 3 → V)
    (w : ℕ) where
  body : Fin h → Finset V
  apart : Pairwise (fun i j => Disjoint (body i) (body j))
  off : ∀ i, Disjoint (body i) Z
  clean : ∀ i, Disjoint (body i) P
  route : ∀ i a b, a ≠ b →
    ∃ q : G.Walk (gate i a) (gate i b), q.IsPath ∧ w ≤ q.length ∧
      q.support.toFinset ⊆ insert (gate i a) (insert (gate i b) (body i))

namespace Anchors

variable (B : Anchors e Z gate)

abbrev contact (i a) := (B.back i a).y

def arm (i : Fin h) (a : Fin 3) : G.Walk (gate i a) (B.contact i a) :=
  (B.back i a).p.copy (mem_singleton.mp (B.back i a).hx) rfl

theorem arm_simple (i a) : (B.arm i a).IsPath :=
  (Walk.isPath_copy _ _ _).mpr (B.back i a).isPath

theorem arm_verts (i a) : (B.arm i a).support.toFinset = (B.back i a).verts := by
  rw [arm,Walk.support_copy,Link.verts]

theorem gate_mem (i a) : gate i a ∈ (B.back i a).verts :=
  B.arm_verts i a ▸ List.mem_toFinset.mpr (B.arm i a).start_mem_support

theorem contacts_inj : Function.Injective (fun z : Fin h × Fin 3 => B.contact z.1 z.2) := by
  intro z r eq
  by_contra ne
  change B.contact z.1 z.2 = B.contact r.1 r.2 at eq
  apply Finset.disjoint_left.mp (B.apart ne) (B.back z.1 z.2).y_mem
  change B.contact z.1 z.2 ∈ (B.back r.1 r.2).verts
  rw [eq]
  exact (B.back r.1 r.2).y_mem

/-- A vertex in the stored arm other than its I-contact is not on the
original ear. -/
theorem outside {i a v} (mem : v ∈ (B.back i a).verts) (ne : v ≠ B.contact i a) :
    v ∉ e.verts :=
  fun hv => ne ((B.back i a).right _ (B.touch i a (mem_inter.mpr ⟨mem,hv⟩))
    (Link.mem_verts.mp mem))

end Anchors

namespace Cables

variable (C : Cables G Z P gate w) (B : Anchors e Z gate)

def outer (i : Fin h) := C.body i ∪
  univ.biUnion (fun a => (B.back i a).verts.erase (B.contact i a))

theorem outer_mem {i v} : v ∈ C.outer B i ↔
    v ∈ C.body i ∨ ∃ a, v ≠ B.contact i a ∧ v ∈ (B.back i a).verts := by
  simp [outer]

theorem outer_apart {i j} (ne : i ≠ j) :
    Disjoint (C.outer B i) (C.outer B j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases (C.outer_mem B).mp hv with hv | ⟨a,_,hv⟩ <;>
    rcases (C.outer_mem B).mp hw with hw | ⟨b,_,hw⟩
  · exact Finset.disjoint_left.mp (C.apart ne) hv hw
  · exact Finset.disjoint_left.mp (C.off i) hv (B.inside j b hw)
  · exact Finset.disjoint_left.mp (C.off j) hw (B.inside i a hv)
  · have diff : (i,a) ≠ (j,b) := fun eq => ne (congrArg Prod.fst eq)
    exact Finset.disjoint_left.mp (B.apart diff) hv hw

theorem outer_free (inside : D ∪ e.verts ⊆ Z) (i) :
    Disjoint (C.outer B i) (D ∪ e.verts) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases (C.outer_mem B).mp hv with hv | ⟨a,ne,hv⟩
  · exact Finset.disjoint_left.mp (C.off i) hv (inside hw)
  · exact (mem_union.mp hw).elim (Finset.disjoint_left.mp (B.off i a) hv)
      (B.outside hv ne)

theorem outer_clean (away : Disjoint P Z) (i) : Disjoint (C.outer B i) P := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases (C.outer_mem B).mp hv with hv | ⟨a,_,hv⟩
  · exact Finset.disjoint_left.mp (C.clean i) hv hw
  · exact Finset.disjoint_left.mp away hw (B.inside i a hv)

theorem arm_sub (i a) : (B.back i a).verts ⊆ insert (B.contact i a) (C.outer B i) := by
  intro v hv
  by_cases e : v = B.contact i a
  · exact mem_insert.mpr (.inl e)
  exact mem_insert_of_mem ((C.outer_mem B).mpr (.inr ⟨a,e,hv⟩))

theorem join (i a b) (ne : a ≠ b) :
    ∃ r : G.Walk (B.contact i a) (B.contact i b), r.IsPath ∧ w ≤ r.length ∧
      r.support.toFinset ⊆ insert (B.contact i a) (insert (B.contact i b) (C.outer B i)) := by
  obtain ⟨q,hq,long,sub⟩ := C.route i a b ne
  have diff : (i,a) ≠ (i,b) := fun eq => ne (congrArg Prod.snd eq)
  have dis : Disjoint (B.back i a).verts (B.back i b).verts := B.apart diff
  have front : ((B.arm i a).reverse.append q).IsPath := by
    apply join_path (B.arm_simple i a).reverse hq
    intro v hv hw
    have h : v ∈ (B.back i a).verts := by
      rw [← B.arm_verts,← vertices_reverse]
      exact List.mem_toFinset.mpr hv
    rcases mem_insert.mp (sub (List.mem_toFinset.mpr hw)) with e | hs
    · exact e
    rcases mem_insert.mp hs with e | hbody
    · exact (Finset.disjoint_left.mp dis h (e.symm ▸ B.gate_mem i b)).elim
    · exact (Finset.disjoint_left.mp (C.off i) hbody (B.inside i a h)).elim
  refine ⟨((B.arm i a).reverse.append q).append (B.arm i b),join_path front
    (B.arm_simple i b) ?_,?_,?_⟩
  · intro v hv hw
    have h : v ∈ (B.back i b).verts :=
      (B.arm_verts i b) ▸ List.mem_toFinset.mpr hw
    have m := List.mem_toFinset.mpr hv
    rw [vertices_append,vertices_reverse,B.arm_verts] at m
    obtain hm | hm := mem_union.mp m
    · exact (Finset.disjoint_left.mp dis hm h).elim
    rcases mem_insert.mp (sub hm) with e | hs
    · exact (Finset.disjoint_left.mp dis (e.symm ▸ B.gate_mem i a) h).elim
    rcases mem_insert.mp hs with e | hbody
    · exact e
    · exact (Finset.disjoint_left.mp (C.off i) hbody (B.inside i b h)).elim
  · rw [Walk.length_append,Walk.length_append]
    omega
  · rw [vertices_append,vertices_append,vertices_reverse,B.arm_verts,B.arm_verts]
    have sa := (C.arm_sub B i a).trans (insert_subset_insert _ (subset_insert (B.contact i b) _))
    have sb := (C.arm_sub B i b).trans (subset_insert (B.contact i a) _)
    refine union_subset (union_subset sa (sub.trans ?_)) sb
    exact insert_subset (sa (B.gate_mem i a)) (insert_subset (sb (B.gate_mem i b))
      (subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))))

end Cables

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical

open Finset
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

variable {I : Type*} [DecidableEq I] {W U Z P : Finset V}
  {R Δ B h n gap sep w : ℕ} {grp : V → Finset V} {Q : Greedy.Grid I V W U R Δ B}

/-!
# The geometry required for the alternating chains

A tile stores a protected private set outside all labels. Every pair of
marks of that tile can be joined inside that set, with length certified both
by its spacing in the tile and by the minimum length of the spokes.
-/

structure Geometry (G : SimpleGraph V) (Q : Greedy.Grid I V W U R Δ B)
    (Z P : Finset V) (w : ℕ) where
  body : I → Finset V
  apart : ∀ i ∈ Q.tiles, ∀ j ∈ Q.tiles, i ≠ j → Disjoint (body i) (body j)
  no_mark : ∀ i ∈ Q.tiles, ∀ j ∈ Q.tiles, ∀ y ∈ Q.marks j, y ∉ body i
  free : ∀ i ∈ Q.tiles, Disjoint (body i) Z
  safe : ∀ i ∈ Q.tiles, Disjoint (body i) P
  outside : ∀ i ∈ Q.tiles, ∀ y ∈ Q.marks i, y ∉ U → y ∉ Z
  clean : Disjoint W P
  inside : U ⊆ Z
  walk : ∀ i ∈ Q.tiles, ∀ x ∈ Q.marks i, ∀ y ∈ Q.marks i, x ≠ y →
    ∃ p : G.Walk x y, p.IsPath ∧ max (Nat.dist (Q.pos i x) (Q.pos i y)) w ≤ p.length ∧
      p.support.toFinset ⊆ insert x (insert y (body i))

namespace Geometry

variable (Y : Geometry G Q Z P w) (A : Greedy.Packing Q grp h n gap sep)

def inner (i : Fin h) : Finset V :=
  univ.image (A.label i) ∪ univ.biUnion (fun j => Y.body (A.tile i j))

theorem label_present (i j) : ∃ r, A.label i j ∈ Q.marks (A.tile i r) := by
  cases j using Fin.cases with
  | zero =>
    let r : Fin n := ⟨0,Nat.zero_lt_of_lt (A.pick i 0).isLt⟩
    have eq : (0 : Fin (n+1)) = r.castSucc := Fin.ext rfl
    exact ⟨r,eq.symm ▸ A.enter i r⟩
  | succ j => exact ⟨j,A.exit i j⟩

theorem label_free (i j r) : A.label i j ∉ Y.body (A.tile i r) := by
  obtain ⟨a,ha⟩ := label_present A i j
  exact Y.no_mark _ (A.tile_mem i r) _ (A.tile_mem i a) _ ha

theorem disjoint_bodies {i j : Fin h} {a b : Fin n} (ne : (i,a) ≠ (j,b)) :
    Disjoint (Y.body (A.tile i a)) (Y.body (A.tile j b)) :=
  Y.apart _ (A.tile_mem i a) _ (A.tile_mem j b) (A.tile_inj.ne ne)

theorem apart_inner {i j} (ne : i ≠ j) : Disjoint (Y.inner A i) (Y.inner A j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
  · obtain ⟨a,_,h₁⟩ := mem_image.mp hv
    obtain ⟨b,_,h₂⟩ := mem_image.mp hw
    have eq : (i,a) = (j,b) := A.label_inj (h₁.trans h₂.symm)
    exact ne (congrArg Prod.fst eq)
  · obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hw
    obtain ⟨r,hr⟩ := label_present A i a
    exact Y.no_mark _ (A.tile_mem j b) _ (A.tile_mem i r) _ hr hb
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    obtain ⟨r,hr⟩ := label_present A j b
    exact Y.no_mark _ (A.tile_mem i a) _ (A.tile_mem j r) _ hr ha
  · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hv
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hw
    have diff : (i,a) ≠ (j,b) := fun eq => ne (congrArg Prod.fst eq)
    exact Finset.disjoint_left.mp (Y.disjoint_bodies A diff) ha hb

theorem inner_free (i) : Disjoint (Y.inner A i) Z := by
  apply Finset.disjoint_left.mpr
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨r,hr⟩ := label_present A i j
    exact Y.outside _ (A.tile_mem i r) _ hr (mem_sdiff.mp (A.label_mem i j)).2
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (Y.free _ (A.tile_mem i j)) hj

theorem inner_clean (i) : Disjoint (Y.inner A i) P := by
  apply Finset.disjoint_left.mpr
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact Finset.disjoint_left.mp Y.clean (mem_sdiff.mp (A.label_mem i j)).1
  · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (Y.safe _ (A.tile_mem i j)) hj

theorem label_sub (i j) : A.label i j ∈ Y.inner A i :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ _))

theorem body_sub (i j) : Y.body (A.tile i j) ⊆ Y.inner A i :=
  fun _ hv => mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hv⟩)

/-- The basic long step between consecutive ordinary labels. -/
theorem step (i j) :
    ∃ q : G.Walk (A.label i j.castSucc) (A.label i j.succ), q.IsPath ∧
      max sep w ≤ q.length ∧ q.support.toFinset ⊆
        insert (A.label i j.castSucc) (insert (A.label i j.succ) (Y.body (A.tile i j))) := by
  have ne : A.label i j.castSucc ≠ A.label i j.succ := by
    intro eq
    have h : (i,j.castSucc) = (i,j.succ) := A.label_inj eq
    have := congrArg (fun z : Fin _ × Fin (n+1) => z.2.val) h
    simp at this
  obtain ⟨q,simple,long,sub⟩ := Y.walk _ (A.tile_mem i j)
    _ (A.enter i j) _ (A.exit i j) ne
  exact ⟨q,simple,(max_le_max (A.far i j) le_rfl).trans long,sub⟩

end Geometry
end LargeTransversals.Upper.Physical

end

end
