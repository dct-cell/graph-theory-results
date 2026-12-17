module

public import LPTLCT.Upper.Sectors.ReplayPart1
public import LPTLCT.Upper.Sectors.ConflictPart1
public import LPTLCT.Upper.Sectors.LandingPart1

@[expose] public section

section

noncomputable section

/-!
# Input and output of replay at the current gates

The physical rail has the original orientation. Direct histories are read
from its other end. In either case the only markers consumed here have
numbers one through six. Every other positive marker is an older job.
-/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ}

/-- A uniform allowance, independent of which two or three pairs were used. -/
def Replayed (h : Replay.Data z lo hi π rank fr E cap) (p : (Over G).Walk u u) : Prop :=
  ∃ (v : V ⊕ ℕ) (q : (Over G).Walk v v),
    AfterAt 6 z.t fr E h.selected p q (18*cap)

/-- Search coordinate for one of the two roles. -/
def label {q : Joint.Data z.t.reverse} (C : Conflict.Three q)
    (s : Fin n ↪ Fin 3) (b : Bool) (i : Fin n) : ℕ :=
  if b then C.right (s i) else C.left (s i)

/-- Numerical and positional data for direct connections. The only
exceptional contacts are actual points in the old wall. -/
structure Direct {q : Joint.Data z.t.reverse} (C : Conflict.Three q)
    (s : Fin n ↪ Fin 3) (O : Order j n) (lo hi : Index j n → ℕ)
    (fr : Frame z.t) (E : Finset V) (cap : ℕ) : Prop where
  valid : q.Valid
  cycle : q.D = z.d.support.toFinset
  free : ∀ i ∈ q.labels, Disjoint (q.I i) fr.reserve
  width : ∀ i ∈ q.labels, (q.W i).width ≤ cap
  time : 2*q.g + 10 ≤ cap
  reserved : fr.reserve ⊆ q.wall
  exceptions : ∀ i, (C.mask i).used z.t.reverse.p ∩ q.wall ⊆ E
  depth : 0 < j
  plain : ∀ i, O.has i = false
  low : ∀ b i, lo (.gate b i) = z.t.p.length - (label C s b i + 1)
  high : ∀ b i, hi (.gate b i) = z.t.p.length - label C s b i

/-- One top-level test, after the framework has chosen all its
predecessors and realized the initial marked circuit. -/
structure Circuit (h : Replay.Data z lo hi π rank fr E cap) (O : Order j n)
    (w : Index j n → ℕ × ℕ) (p : (Over G).Walk u u) : Prop where
  wired : WiredSites O lo hi z.t.p.length w rank
  types : MarkerTypes (cuts O lo hi w) j O.has
  provision : Provisional z h.arm (cuts O lo hi w) (Wiring.base j) p
  long : 18*cap + 6 ≤ p.length

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-!
# Resolving a list of direct conflicts

Each conflict may be replayed in the presence of the other markers. Only
the charged contacts and the two issuing windows can be touched. Comparing
with the full support of every later test makes their order immaterial.
-/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {P H : Finset V} {σ n g cap : ℕ} {t : Track G P σ}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}

/-- Everything an action can touch, enlarged to both full issuing windows. -/
def support (t : Track G P σ) (A B : Window) (M : Mask V) :=
  M.used t.p ∪ (t.span A.lo A.hi ∪ t.span B.lo B.hi)

theorem in_support {A B : Window} {M : Mask V} {i : ℕ}
    (hi : i ∈ M.track A B) : t.p.getVert i ∈ support t A B M := by
  rcases Mask.mem_track.mp hi with h|h|h
  · exact mem_union_right _ (mem_union_left _ (t.mem_span.mpr ⟨_,h.1,h.2,rfl⟩))
  · exact mem_union_right _ (mem_union_right _ (t.mem_span.mpr ⟨_,h.1,h.2,rfl⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ h)))

theorem guard {A B : Window} {M : Mask V}
    (valid : M.Valid t.p A B) (clear : Disjoint (support t A B M) H) :
    Guard t H (fun i => t.p.getVert i ∈ H) A B M := by
  have off : ∀ i ∈ M.track A B, t.p.getVert i ∉ H :=
    fun _ h => Finset.disjoint_left.mp clear (in_support h)
  refine ⟨fun i hi => off i (Mask.mem_track.mpr (Or.inl hi)),
    fun i hi => off i (Mask.mem_track.mpr (Or.inr (Or.inl hi))),?_,off⟩
  apply clear.mono_left
  exact (union_subset_union (Subset.refl _) (image_mono _
    (valid.inside.trans subset_union_right))).trans subset_union_left

/-- All hypotheses that are independent of the current circuit. -/
structure Series (t : Track G P σ) (H : Finset V) (n g cap : ℕ) where
  west : Fin n → Window
  east : Fin n → Window
  mask : Fin n → Mask V
  mark : Fin n → ℕ
  small : ∀ i, 0 < mark i ∧ mark i ≤ 6
  distinct : Function.Injective mark
  test : ∀ i, Test t.p (west i) (east i) (mask i) g g
  left : ∀ i, (west i).width ≤ cap
  right : ∀ i, (east i).width ≤ cap
  time : 2*g + 10 ≤ cap
  clean : ∀ i, Disjoint (support t (west i) (east i) (mask i)) H
  apart : ∀ i j, i ≠ j → Disjoint (support t (west i) (east i) (mask i))
    (support t (west j) (east j) (mask j))

namespace Series

variable (s : Series t H n g cap)

abbrev Ready (i : Fin n) (p : (Over G).Walk u u) :=
  Loaded t (s.west i) (s.east i) (s.mask i) g g (s.west i).lo (s.east i).lo (s.mark i) p

abbrev Step (i : Fin n) (p : (Over G).Walk u u) (q : (Over G).Walk v v)
    (sites : Finset V) :=
  Action t (s.west i) (s.east i) (s.mask i) g g (s.mark i) p q sites

theorem enough (i : Fin n) (long : 6*cap+6 ≤ p.length) :
    (s.west i).width + (s.east i).width + 2*g + g + 12 ≤ p.length := by
  have a := s.left i
  have b := s.right i
  have d := s.time
  omega

theorem saved {i : Fin n} {sites : Finset V} (act : s.Step i p q sites) :
    Saved t H (fun x => t.p.getVert x ∈ H) p q (6*cap) := by
  have bound := s.time
  exact act.saved (guard (s.test i).valid (s.clean i)) (s.small i).1 (s.small i).2
    (s.left i) (s.right i) (by omega)

theorem preserve {i j : Fin n} {sites : Finset V} (act : s.Step i p q sites)
    (ready : s.Ready j p) (ne : i ≠ j) (long : 6*cap+6 ≤ q.length) : s.Ready j q := by
  have away := guard (s.test i).valid (s.apart i j ne)
  have free {x : ℕ} (hx : x ∈ (s.mask j).track (s.west j) (s.east j)) :
      x ∉ (s.mask i).track (s.west i) (s.east i) :=
    fun h => away.free x h (in_support hx)
  apply ready.after act (s.distinct.ne ne.symm) (s.test j).valid _
    (fun x h => free (Mask.mem_track.mpr (Or.inl h)))
    (fun x h => free (Mask.mem_track.mpr (Or.inr (Or.inl h)))) (s.enough j long)
  exact Finset.disjoint_left.mpr fun _ hx => away.not_touched act (mem_union_left _ hx)

/-- In addition to all older jobs, only marks from the list may occur. -/
def Pending (L : List (Fin n)) (p : (Over G).Walk u u) : Prop :=
  ∀ m, .inr m ∈ p.support → m = 0 ∨ 6 < m ∨ ∃ i ∈ L, m = s.mark i

theorem replay (L : List (Fin n)) (nd : L.Nodup)
    (ready : ∀ i ∈ L, s.Ready i p) (pending : s.Pending L p)
    (hp : p.IsCycle) (long : L.length * (6*cap) + 6 ≤ p.length) :
    ∃ (v : V ⊕ ℕ) (q : (Over G).Walk v v),
      Saved t H (fun x => t.p.getVert x ∈ H) p q (L.length*(6*cap)) ∧
      ∀ m, .inr m ∈ q.support → m = 0 ∨ 6 < m := by
  induction L generalizing u with
  | nil =>
    refine ⟨_,p,⟨hp,fun _ h => h,fun _ _ _ h _ => h,fun _ _ _ h => h,
      fun _ _ _ h => h,fun _ _ _ h => h,Nat.le_add_right _ _⟩,?_⟩
    intro m hm
    rcases pending _ hm with h | h | ⟨_,h,_⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (List.not_mem_nil h).elim
  | cons i L ih =>
    have n := List.nodup_cons.mp nd
    obtain ⟨sites,v,q,act⟩ := (s.test i).apply_direct (ready i List.mem_cons_self)
    have save := s.saved act
    have cost := save.cost
    rw [List.length_cons,Nat.succ_mul] at long ⊢
    have long' : L.length * (6*cap) + 6 ≤ q.length := by omega
    have next : ∀ j ∈ L, s.Ready j q := by
      intro j hj
      have ne : i ≠ j := fun e => n.1 (e.symm ▸ hj)
      have le : 6*cap ≤ L.length * (6*cap) := by
        simpa using Nat.mul_le_mul_right (6*cap)
          (show 1 ≤ L.length from List.length_pos_iff.mpr (List.ne_nil_of_mem hj))
      exact s.preserve act (ready _ (List.mem_cons_of_mem _ hj)) ne (by omega)
    have pend : s.Pending L q := by
      intro m hm
      obtain ⟨ne,old⟩ := act.markers m hm
      rcases pending _ old with h | h | ⟨j,hj,eq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp hj with rfl | h
        · exact (ne eq).elim
        · exact Or.inr (Or.inr ⟨j,h,eq⟩)
    obtain ⟨b,r,rest,closed⟩ := ih n.2 next pend act.cycle long'
    rw [Nat.add_comm (L.length * (6*cap)) (6*cap)]
    exact ⟨b,r,save.trans rest,closed⟩

end Series
end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # The disjoint histories of direct pairs -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

namespace Direct

open Forbid

variable {Q : Joint.Data z.t.reverse} {C : Conflict.Three Q} {s : Fin n ↪ Fin 3}
    (d : Direct C s O lo hi fr E cap)

theorem number (s : Fin n ↪ Fin 3) : n ≤ 3 := by
  simpa using Fintype.card_le_of_embedding s

theorem mem (C : Conflict.Three Q) (s : Fin n ↪ Fin 3) (b : Bool) (i : Fin n) :
    label C s b i ∈ Q.labels := by
  cases b
  · exact (C.valid _).1
  · exact (C.valid _).2

theorem diff {b c : Bool} {i k : Fin n}
    (ne : b ≠ c ∨ i ≠ k) : label C s b i ≠ label C s c k := by
  cases b <;> cases c
  · exact C.injL.ne (s.injective.ne (ne.resolve_left (by simp)))
  · exact fun e => C.distinct _ _ (congrArg Q.group e)
  · exact fun e => C.distinct _ _ (congrArg Q.group e.symm)
  · exact C.injR.ne (s.injective.ne (ne.resolve_left (by simp)))

include d

theorem old {i : Fin 3} {v : V} (mem : v ∈ (C.mask i).used z.t.reverse.p) :
    v ∉ region fr E := by
  intro hv
  have e := mem_sdiff.mp hv
  exact e.2 (d.exceptions i (mem_inter.mpr ⟨mem,d.reserved e.1⟩))

theorem free_region {i : ℕ} (hi : i ∈ Q.labels) : Disjoint (Q.I i) (region fr E) :=
  (d.free i hi).mono_right sdiff_subset

theorem intervals {x y : ℕ} (hx : x ∈ Q.labels) (hy : y ∈ Q.labels) (ne : x ≠ y) :
    Disjoint (Q.I x) (Q.I y) := by
  apply Finset.disjoint_left.mpr
  intro v vx vy
  obtain ⟨_,xi,ix⟩ := (z.t.reverse.mem_span_iff (d.valid.window x hx).2).mp vx
  obtain ⟨_,yi,iy⟩ := (z.t.reverse.mem_span_iff (d.valid.window y hy).2).mp vy
  rcases lt_or_gt_of_ne ne with lt | gt
  · have cut := d.valid.disjoint x hx y hy lt
    omega
  · have cut := d.valid.disjoint y hy x hx gt
    omega

theorem distinct_windows {i k : Fin n} (ne : i ≠ k) :
    Disjoint (Q.I (C.left (s i)) ∪ Q.I (C.right (s i)))
      (Q.I (C.left (s k)) ∪ Q.I (C.right (s k))) := by
  have f (b c : Bool) := d.intervals (mem C s b i) (mem C s c k)
    (diff (C := C) (s := s) (b := b) (c := c) (Or.inr ne))
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨f false false,f false true⟩,
    disjoint_union_right.mpr ⟨f true false,f true true⟩⟩

omit d in
theorem mark_bound (s : Fin n ↪ Fin 3) (i : Fin n) : 0 < 2*i.val+1 ∧ 2*i.val+1 ≤ 6 := by
  have le := number s
  omega

/-- A restriction of the three proposed pairs, without reordering
the two roles. The full issuing windows are charged as occupied. -/
def series : Series z.t.reverse (region fr E) n Q.g cap where
  west i := Q.W (C.left (s i))
  east i := Q.W (C.right (s i))
  mask i := C.mask (s i)
  mark i := 2*i.val+1
  small := mark_bound s
  distinct := by intro x y e; dsimp only at e; apply Fin.ext; omega
  test _ := C.test _
  left _ := d.width _ (C.valid _).1
  right _ := d.width _ (C.valid _).2
  time := d.time
  clean i := by
    exact disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ hu => d.old hu,
      disjoint_union_left.mpr ⟨d.free_region (C.valid _).1,d.free_region (C.valid _).2⟩⟩
  apart i k ne := by
    have bad := s.injective.ne ne
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨C.separate _ _ bad,C.avoid _ _ bad⟩,
        disjoint_union_right.mpr ⟨(C.avoid _ _ bad.symm).symm, d.distinct_windows ne⟩⟩

theorem old_at {b : Bool} {i : Fin n} {x : ℕ}
    (hx : (Q.W (label C s b i)).contains x) :
    z.t.reverse.p.getVert x ∉ region fr E :=
  Finset.disjoint_left.mp (d.free_region (mem C s b i))
    (z.t.reverse.mem_span.mpr ⟨_,hx.1,hx.2,rfl⟩)

theorem on_left (b : Bool) (i : Fin n) :
    z.t.p.getVert (lo (.gate b i)) = z.t.reverse.p.getVert (label C s b i+1) := by
  rw [d.low]
  exact (Walk.getVert_reverse _ _).symm

theorem fit (root : ∀ b i, hi (.gate b i) ∈ fr.roots) : Replay.Fit z.t fr E O lo hi where
  gates b i := by
    refine ⟨?_,fun mem => fr.free _ (root b i) (mem_sdiff.mp mem).1⟩
    rw [d.on_left]
    exact d.old_at (b := b) (i := i) ⟨le_rfl,(d.valid.window _ (mem C s b i)).1⟩
  gaps i h := by rw [d.plain] at h; contradiction

end Direct

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # Locating direct histories in the provisional circuit -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

namespace Direct

open Forbid

variable {Q : Joint.Data z.t.reverse} {C : Conflict.Three Q} {s : Fin n ↪ Fin 3}
    (d : Direct C s O lo hi fr E cap)

variable {f : Flips n} (c : Opening.Circuit h O w p)

include d

theorem window_le (b : Bool) (i : Fin n) :
    label C s b i < Q.last (label C s b i) ∧ Q.last (label C s b i) ≤ z.t.p.length := by
  have bnd := d.valid.window _ (mem C s b i)
  rwa [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at bnd

theorem fixed (b : Bool) (i : Fin n) :
    label C s b i ∈ Q.fixed ∧ label C s b i + 1 ∈ Q.fixed := by
  have h := d.valid.pins _ (mem C s b i)
  exact ⟨h (by simp),h (by simp)⟩

theorem no_root (b : Bool) (i : Fin n) {x : ℕ}
    (inside : (Q.W (label C s b i)).contains x) (y : ℕ) (hy : y ∈ Q.labels) : x ≠ y := by
  obtain ⟨lower,upper⟩ := inside
  change label C s b i + 1 ≤ x at lower
  change x ≤ Q.last (label C s b i) at upper
  intro e
  subst y
  exact (d.valid.disjoint _ (mem C s b i) x hy lower).not_ge upper

include c

/-- The actual gate cuts have unit length. A slot cut lies entirely in
the reserved region, which is disjoint from the issuing windows. -/
theorem open_window (b : Bool) (i : Fin n) :
    Restore.Intact (rail z.t.reverse) p (Q.W (label C s b i)).lo (Q.W (label C s b i)).hi := by
  intro x lower upper
  have win : (Q.W (label C s b i)).contains x := ⟨lower,upper.le⟩
  have xn : x < z.t.p.length := upper.trans_le (d.window_le b i).2
  change Restore.edge ((Pattern.oriented z.t true).p.map (embed G)) x ∈ p.edges
  rw [Pattern.flip_edge z.t true xn]
  apply c.provision.rails _ (Pattern.flipEdge_lt true xn)
  rw [c.wired.keep]
  intro y hy
  change z.t.p.length - (x+1) < lo y ∨ hi y ≤ z.t.p.length - (x+1)
  cases y with
  | gap k =>
    have yes : O.has k = true := (O.mem _).mp hy
    rw [d.plain] at yes
    contradiction
  | gate a k =>
    rw [d.low,d.high]
    have ne := d.no_root b i win _ (mem C s a k)
    omega
  | slot l a k =>
    by_contra! cut
    have ends := h.ends l a k
    have old := h.sites.covers (h.mem_selected l a k)
      (i := z.t.p.length - x) (by unfold Restore.Between; omega)
    exact d.old_at win (by change z.t.p.reverse.getVert x ∈ _; rw [Walk.getVert_reverse]; exact old)

/-- An ordinary recorded position cannot be an endpoint of any gate or
slot cut, whether its recorded range survives or disappears. -/
theorem sound (i : Fin n) (x : ℕ) (hx : x ∈ (C.mask (s i)).body) :
    Restore.Sound (rail z.t.reverse) p x := by
  have upper := ((C.test (s i)).valid.regular x hx).1
  rw [show z.t.reverse.p.length = z.t.p.length from Walk.length_reverse _] at upper
  apply (Pattern.flip_sound z.t true upper).mpr
  apply c.provision.sound _ (Nat.sub_le _ _)
  intro letter atx
  obtain ⟨y,hy,hx'⟩ := (c.wired.ports letter _).mp atx
  change (_ ∧ z.t.p.length - x = lo y) ∨ (_ ∧ z.t.p.length - x = hi y) at hx'
  cases y with
  | gap k =>
    have yes : O.has k = true := (O.mem _).mp hy
    rw [d.plain] at yes
    contradiction
  | gate b k =>
    have win := d.window_le b k
    have fixed := d.fixed b k
    have blocked := Finset.disjoint_left.mp (C.clear _).2 hx
    apply blocked
    rw [d.low,d.high] at hx'
    rcases hx' with ⟨_,e⟩ | ⟨_,e⟩
    · exact (show x = label C s b k + 1 by omega) ▸ fixed.2
    · exact (show x = label C s b k by omega) ▸ fixed.1
  | slot l b k =>
    have held := h.slot_mem l b k
    have off := d.old (i := s i) (v := z.t.reverse.p.getVert x)
      (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hx)))
    apply off
    change z.t.p.reverse.getVert x ∈ _; rw [Walk.getVert_reverse]
    exact hx'.elim (fun e => e.2.symm ▸ held.1) (fun e => e.2.symm ▸ held.2)

theorem exterior (i : Fin n) (x : V) (hx : x ∈ (C.mask (s i)).outside) :
    .inl x ∉ p.support := by
  intro mem
  have away : x ∉ z.P := fun hP => (C.test (s i)).valid.external _ hx
    (List.mem_toFinset.mp (z.t.reverse.verts.ge hP))
  rcases h.outside c.provision x away mem with xD | xR | ⟨e,_⟩
  · exact Finset.disjoint_left.mp (C.clear _).1 (mem_union_left _ hx)
      (by rw [d.cycle]; exact List.mem_toFinset.mpr xD)
  · exact d.old (i := s i) (mem_union_left _ hx) xR
  · exact d.depth.ne' e

theorem anchor (ports : FreePorts (cuts O lo hi w) O lo hi f)
    (b : Bool) (i : Fin n) :
    s(.inl (z.t.reverse.p.getVert (label C s b i+1)),.inr (2*i.val+1)) ∈ p.edges := by
  rw [← d.on_left b i]
  have used := (ports b i _).mpr (Or.inl rfl)
  have small := (free_lt (number s) O.has b i).trans_le (base_ge j)
  have live := c.provision.ordinary _ small _ used
  simpa only [Wiring.free,d.plain,Bool.false_eq_true,ite_false,Nat.add_zero] using live

theorem loaded (ports : FreePorts (cuts O lo hi w) O lo hi f) (i : Fin n) :
    d.series.Ready i p := by
  have long := c.long
  exact ⟨c.provision.cycle,d.series.enough i (by omega),Or.inl rfl,Or.inl rfl,
    d.anchor c ports false i,d.anchor c ports true i,
    d.open_window c false i,d.open_window c true i,d.sound c i,d.exterior c i⟩

end Direct

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # From all direct openings to the older protected circuit -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

open Forbid

variable {Q : Joint.Data z.t.reverse} {C : Conflict.Three Q} {s : Fin n ↪ Fin 3}
    {f : Flips n}

namespace Circuit

/-- Every remaining marker among the first six is one of the free letters. -/
theorem classify (c : Opening.Circuit h O w p) {m : ℕ} (old : .inr m ∈ p.support)
    (pos : 0 < m) (small : m ≤ 6) :
    ∃ b i, m = free O.has b i + 1 := by
  rcases c.provision.markers m old with zero | ⟨a,ha,rfl,x,hx⟩
  · omega
  rcases c.types a (port_mem hx) ha with ⟨b,i,e⟩ | ⟨l,b,i,e⟩
  · exact ⟨b,i,congrArg (· + 1) e⟩
  · have bound := parent_ge l.val b i
    omega

/-- Re-express the invariants from the reversed track in the coordinates
of all older gates. An old edge is protected at its opposite endpoint
in reverse coordinates. -/
theorem discharge (c : Opening.Circuit h O w p)
    {v : V ⊕ ℕ} {q : (Over G).Walk v v} {spent : ℕ}
    (saved : Saved z.t.reverse (region fr E)
      (fun x => z.t.reverse.p.getVert x ∈ region fr E) p q spent)
    (removed : ∀ m, .inr m ∈ q.support → m = 0 ∨ 6 < m)
    (bound : spent ≤ 18*cap) :
    Replayed h p := by
  have len : z.t.reverse.p.length = z.t.p.length := Walk.length_reverse _
  refine ⟨v,q,saved.cycle,?_,?_,?_,?_,?_,?_,saved.clear,?_⟩
  · exact saved.fixed 0 (Or.inl rfl) _ c.provision.left (Sym2.mem_iff.mpr (Or.inr rfl))
  · exact saved.fixed 0 (Or.inl rfl) _ c.provision.right (Sym2.mem_iff.mpr (Or.inr rfl))
  · exact fun m hm => (removed m hm).imp_right fun large => ⟨large,saved.markers _ hm⟩
  · exact fun m hm => saved.fixed m (Or.inr hm)
  · intro i hi mem ok
    have hx := Pattern.flip_le true hi
    have inv := saved.sound _ (hx.trans_eq len.symm)
    change (Pattern.oriented z.t true).p.getVert _ ∈ _ →
      Restore.Sound (rail (Pattern.oriented z.t true)) _ _ →
      Restore.Sound (rail (Pattern.oriented z.t true)) _ _ at inv
    rw [Pattern.flip_get z.t true hi] at inv
    have old := (Pattern.flip_sound z.t true hx (p := p))
    have new := (Pattern.flip_sound z.t true hx (p := q))
    rw [Pattern.flip_flip true hi] at old new
    exact new.mp (inv mem (old.mpr ok))
  · intro b hb i il ih old
    have hi := ih.trans_le (h.sites.bound b hb)
    have hx := Pattern.flipEdge_lt true hi
    have held : z.t.p.getVert (i+1) ∈ region fr E :=
      h.sites.clean b hb (z.t.mem_span.mpr ⟨i+1,by omega,ih,rfl⟩)
    have e : z.t.reverse.p.getVert (Pattern.flipEdge true z.t.p.length i) ∈ region fr E :=
      (Pattern.flip_get z.t true (show i+1 ≤ z.t.p.length from hi)).symm ▸ held
    have inv := saved.intact _ (hx.trans_eq len.symm) e
    have railEq : Splice.railEdge z.t.reverse (Pattern.flipEdge true z.t.p.length i) =
        Splice.railEdge z.t i := (Pattern.flip_rail z.t true hx).trans
          (congrArg (Splice.railEdge z.t) (Pattern.flipEdge_flipEdge true hi))
    rw [railEq] at inv
    exact inv old
  · exact saved.cost.trans (Nat.add_le_add_left bound _)

end Circuit

theorem direct (c : Opening.Circuit h O w p) (d : Direct C s O lo hi fr E cap)
    (ports : FreePorts (cuts O lo hi w) O lo hi f) : Replayed h p := by
  let L := (univ : Finset (Fin n)).toList
  have every : ∀ i : Fin n, i ∈ L := fun i => mem_toList.mpr (mem_univ i)
  have pend : d.series.Pending L p := by
    intro m hm
    by_cases zero : m = 0
    · exact Or.inl zero
    by_cases big : 6 < m
    · exact Or.inr (Or.inl big)
    obtain ⟨b,i,e⟩ := c.classify hm (Nat.pos_of_ne_zero zero) (Nat.le_of_not_gt big)
    rw [free,d.plain] at e
    exact Or.inr (Or.inr ⟨i,every i,by change m = 2*i.val + 1; simpa using e⟩)
  have limit : L.length * (6*cap) ≤ 18*cap := by
    have size : L.length ≤ 3 := by
      simpa only [L,length_toList,card_univ,Fintype.card_fin] using Direct.number s
    exact (Nat.mul_le_mul_right _ size).trans_eq (by ring)
  obtain ⟨_,_,saved,removed⟩ := d.series.replay L (nodup_toList _)
    (fun i _ => d.loaded c ports i) pend c.provision.cycle
    ((Nat.add_le_add_right limit _).trans c.long)
  exact c.discharge saved removed limit

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-!
# Chosen landings for optional gaps and terminal tests

Positions are physical. For a terminal table of the initial generation
the free end is on the right of a root. At every positive generation
it is on the left. No generic history interaction between two distinct
gap orientations is assumed.
-/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {fr : Frame z.t} {E : Finset V} {table : Terminal.Table}

/-- The common requirements for all active gaps. Only the two selected
points of each gap need to be avoided. A gap can cover whole old slots. -/
structure Landings (R : Land.Resources z j cap fr table) (O : Order j n)
    (lo hi : Index j n → ℕ) (top : Bool → Fin n → ℕ) (E : Finset V) : Prop where
  count : n ≤ 3
  full : ∀ i, O.has i = true
  low : ∀ b i, lo (.gate b i) = if j = 0 then top b i else top b i - 1
  high : ∀ b i, hi (.gate b i) = if j = 0 then top b i + 1 else top b i
  miss : ∀ b i k, lo (.gap k) ∉ (R.band (top b i)).points ∧
    hi (.gap k) ∉ (R.band (top b i)).points
  old : ∀ k, z.t.p.getVert (lo (.gap k)) ∉ region fr E ∧
    z.t.p.getVert (hi (.gap k)) ∉ region fr E

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # Geometry of the active landing bands -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

variable {table : Terminal.Table} {R : Land.Resources z j cap fr table}
    {top mate : Bool → Fin n → ℕ}

/-- In either landing test the marked edge pairs a given free gate port
with one of the two points of some active gap. -/
structure Offers (R : Land.Resources z j cap fr table) (O : Order j n)
    (lo hi : Index j n → ℕ) (w : Index j n → ℕ × ℕ) (top mate : Bool → Fin n → ℕ) : Prop where
  incidence : ∀ b i, (top b i, mate b i) ∈ table
  points : ∀ k, lo (.gap k) ∈ Terminal.points table ∧ hi (.gap k) ∈ Terminal.points table
  endpoints : ∀ b i, ∃ k, mate b i = lo (.gap k) ∨ mate b i = hi (.gap k)
  first : ∀ b i, port (cuts O lo hi w) (free O.has b i) (R.band (top b i)).port
  last : ∀ b i, port (cuts O lo hi w) (free O.has b i) (mate b i)

theorem Offers.label (o : Offers R O lo hi w top mate) (b : Bool) (i : Fin n) :
    top b i ∈ Terminal.labels table :=
  Land.label (o.incidence b i)

/-- The separation facts in a wired layout also hold on the original
index type. In particular two different gates cannot share one root. -/
theorem Circuit.sites (c : Opening.Circuit h O w p) : Sites O lo hi z.t.p.length := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact c.wired.layout.valid _ (cuts_mem.mpr ⟨x,hx,rfl⟩)
  · have pair := c.wired.layout.ordered
    rw [cuts,List.pairwise_map] at pair
    exact pair

namespace Landings

variable (d : Landings R O lo hi top E)

include d

theorem ends (b : Bool) (i : Fin n) (lab : top b i ∈ Terminal.labels table) :
    (lo (.gate b i) = (R.band (top b i)).root ∧ hi (.gate b i) = (R.band (top b i)).port) ∨
    (lo (.gate b i) = (R.band (top b i)).port ∧ hi (.gate b i) = (R.band (top b i)).root) := by
  rw [d.low,d.high,R.root _ lab,R.port _ lab]
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem held (b : Bool) (i : Fin n) (lab : top b i ∈ Terminal.labels table) :
    z.t.p.getVert (lo (.gate b i)) ∈ R.area (top b i) ∧
      z.t.p.getVert (hi (.gate b i)) ∈ R.area (top b i) := by
  have mem (x : ℕ) (hx : x ∈ (R.band (top b i)).cuts) :
      z.t.p.getVert x ∈ R.area (top b i) := by
    have m := mem_Icc.mp ((R.aligned _ lab).cuts hx)
    exact R.held _ lab (z.t.mem_span.mpr ⟨_,m.1,m.2,rfl⟩)
  rcases d.ends b i lab with ⟨e,f⟩ | ⟨e,f⟩ <;> rw [e,f] <;>
    exact ⟨mem _ (by simp [Band.cuts]),mem _ (by simp [Band.cuts])⟩

theorem fit (lab : ∀ b i, top b i ∈ Terminal.labels table) : Replay.Fit z.t fr E O lo hi where
  gates b i := by
    have held := d.held b i (lab b i)
    have away := Finset.disjoint_left.mp (R.away _ (lab b i))
    exact ⟨fun mem => away held.1 (mem_union_left _ (mem_sdiff.mp mem).1),
      fun mem => away held.2 (mem_union_left _ (mem_sdiff.mp mem).1)⟩
  gaps i _ := d.old i

variable (c : Opening.Circuit h O w p)
include c

theorem distinct {b b' : Bool} {i i' : Fin n} (ne : Index.gate (j := j) b i ≠ .gate b' i') :
    top b i ≠ top b' i' := by
  intro eq
  have diff : lo (.gate b i) ≠ lo (.gate b' i') :=
    c.sites.disjoint ((O.mem (.gate b i)).mpr trivial) ((O.mem (.gate b' i')).mpr trivial) ne
      (Or.inl rfl) (Or.inl rfl)
  exact diff (by rw [d.low,d.low,eq])

variable (o : Offers R O lo hi w top mate)
include o

/-- A gate cannot be charged for an end of another current gap or
another gate. Ancestor cuts are disjoint by the reservation. -/
theorem foreign (b : Bool) (i : Fin n) {x : Index j n} (ne : x ≠ .gate b i) :
    z.t.p.getVert (lo x) ∉ R.area (top b i) ∧
      z.t.p.getVert (hi x) ∉ R.area (top b i) := by
  cases x with
  | gate b' i' =>
    have diff := d.distinct c ne
    have dis := Finset.disjoint_left.mp (R.separate _ (o.label b' i') _ (o.label b i) diff)
    have held := d.held b' i' (o.label b' i')
    exact ⟨dis held.1,dis held.2⟩
  | gap k =>
    have avoid := d.miss b i k
    exact ⟨R.free (o.points k).1 (o.label b i) avoid.1,
      R.free (o.points k).2 (o.label b i) avoid.2⟩
  | slot l b' i' =>
    have inOld := h.slot_mem l b' i'
    have miss := Finset.disjoint_right.mp (R.away _ (o.label b i))
    exact ⟨miss (mem_union_left _ (mem_sdiff.mp inOld.1).1),
      miss (mem_union_left _ (mem_sdiff.mp inOld.2).1)⟩

/-- The potentially long initial trim is protected by the survival
of the actual port. Neither endpoint of a foreign cut enters the band. -/
theorem trim {b : Bool} {i : Fin n} {x k : ℕ}
    (hx : Restore.Between (R.band (top b i)).port (R.band (top b i)).last x)
    (hk : Restore.Cross (R.band (top b i)).port x k) : keep (cuts O lo hi w) k := by
  have lab := o.label b i
  have dir := R.aligned _ lab
  have bounds := dir.trim_range hx hk
  rw [c.wired.keep]
  intro y hy
  by_cases eq : y = .gate b i
  · subst y
    have apart := dir.no_trim hx hk
    have orders := d.ends b i lab
    unfold Restore.Cross at apart
    omega
  have survives := (c.wired.alive _).mp (c.wired.layout.alive_port (o.first b i)) y hy
  have pin := mem_Icc.mp (dir.cuts (show (R.band (top b i)).port ∈ (R.band (top b i)).cuts
    from by simp [Band.cuts]))
  have pos (u : ℕ) (hu : z.t.p.getVert u ∉ R.area (top b i)) :
      u < (R.band (top b i)).lo ∨ (R.band (top b i)).hi < u := by
    by_contra! yes
    exact hu (R.held _ lab (z.t.mem_span.mpr ⟨_,yes.1,yes.2,rfl⟩))
  have endpts := d.foreign c o b i eq
  have left := pos _ endpts.1
  have right := pos _ endpts.2
  omega

theorem slot_clear {b : Bool} {i : Fin n} {x : ℕ}
    (inArea : z.t.p.getVert x ∈ R.area (top b i))
    (outside : x ∉ (R.band (top b i)).points) :
    ∀ e, ¬ port (cuts O lo hi w) e x := by
  intro e he
  obtain ⟨y,_,inc⟩ := (c.wired.ports e x).mp he
  by_cases eq : y = .gate b i
  · subst y
    have ends := d.ends b i (o.label b i)
    apply outside
    exact (R.aligned _ (o.label b i)).inside (by unfold Restore.Between; omega)
  obtain ⟨west,east⟩ := d.foreign c o b i eq
  rcases inc with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact west inArea
  · exact east inArea

end Landings

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # All chosen current landing jobs and their private supports -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

variable {table : Terminal.Table} {R : Land.Resources z j cap fr table}
    {top mate : Bool → Fin n → ℕ}

open Restore

namespace Offers

variable (o : Offers R O lo hi w top mate)

def work (b : Bool) (i : Fin n) : Work (z.t.p.map (embed G)) :=
  (R.link (o.incidence b i)).choose

theorem registered (b : Bool) (i : Fin n) :
    Registered z.t (R.band (top b i)) (R.area (top b i)) (mate b i) cap (o.work b i) :=
  (R.link (o.incidence b i)).choose_spec

def job (x : Bool × Fin n) : Batch.Job z.t :=
  (free O.has x.1 x.2 + 1, o.work x.1 x.2)

def jobs : Batch z.t := (univ : Finset (Bool × Fin n)).toList.map o.job

theorem job_mem (b : Bool) (i : Fin n) : o.job (b,i) ∈ o.jobs :=
  List.mem_map_of_mem (mem_toList.mpr (mem_univ _))

theorem mem_job {x : Batch.Job z.t} (hx : x ∈ o.jobs) :
    ∃ b i, x = o.job (b,i) := by
  obtain ⟨⟨b,i⟩,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨b,i,rfl⟩

theorem bill (small : n ≤ 3) : (o.jobs.map (Batch.cost z.t)).sum ≤ 6*cap := by
  have len : o.jobs.length ≤ 6 := by
    rw [jobs,List.length_map,length_toList,card_univ,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    omega
  refine (GateUse.loss_le z.t o.jobs ?_).trans (Nat.mul_le_mul_right _ len)
  intro x hx
  obtain ⟨b,i,rfl⟩ := o.mem_job hx
  exact (o.registered b i).short

include o

/-- If the original contacts are the top gates, the off-track part
of the corresponding root link must not be reused. -/
theorem outside_root (d : Landings R O lo hi top E) (depth : j = 0)
    (rank : Rank n) (k : Fin (2*n)) : Wiring.pos lo rank k ∈ Terminal.labels table := by
  have e : originalIndex (t := n) j (rank.symm k).1 (rank.symm k).2 =
      .gate (rank.symm k).1 (rank.symm k).2 := by
    rw [originalIndex,dite_eq_right (by omega : ¬0 < j)]
  rw [Wiring.pos,e,d.low,ite_eq_left depth]
  exact o.label _ _

variable (d : Landings R O lo hi top E)
include d

theorem outside_old (b : Bool) (i : Fin n) : z.t.p.getVert (mate b i) ∉ region fr E := by
  obtain ⟨k,e|e⟩ := o.endpoints b i
  · rw [e]; exact (d.old k).1
  · rw [e]; exact (d.old k).2

theorem avoid (b : Bool) (i : Fin n) (b' : Bool) (i' : Fin n) :
    z.t.p.getVert (mate b i) ∉ R.area (top b' i') := by
  obtain ⟨k,e|e⟩ := o.endpoints b i
  · rw [e]; exact R.free (o.points k).1 (o.label b' i') (d.miss b' i' k).1
  · rw [e]; exact R.free (o.points k).2 (o.label b' i') (d.miss b' i' k).2

variable (c : Opening.Circuit h O w p)
include c

theorem apart : o.jobs.Pairwise (Batch.Apart z.t) := by
  rw [jobs,List.pairwise_map]
  have uniq : (univ : Finset (Bool × Fin n)).toList.Pairwise (· ≠ ·) := nodup_toList _
  refine uniq.imp ?_
  rintro ⟨b,i⟩ ⟨b',i'⟩ ne
  have diff : Index.gate (j := j) b i ≠ .gate b' i' := by
    intro eq
    obtain ⟨rfl,rfl⟩ := Index.gate.inj eq
    exact ne rfl
  have dis := Finset.disjoint_left.mp
    (R.separate _ (o.label b i) _ (o.label b' i') (d.distinct c diff))
  have first := o.registered b i
  have second := o.registered b' i'
  constructor
  · intro eq
    have same : free O.has b i = free O.has b' i' := Nat.succ.inj eq
    obtain ⟨rfl,or⟩ := (free_eq_iff O.has).mp same
    exact ne (Prod.ext (or.resolve_left (by rw [d.full]; decide)) rfl)
  · apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨x,hx,_,rfl⟩ := first.exterior _ hv
    obtain ⟨y,hy,_,e⟩ := second.exterior _ hv'
    exact dis hx ((Sum.inl.inj e).symm ▸ hy)
  · intro x active old
    have mem := (second.rail x old).2
    rcases active with now | last
    · exact dis (first.rail x now).2 mem
    · exact o.avoid d b i b' i' (last.trans first.stop ▸ mem)

end Offers

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # Executing every registered landing and preserving the older histories -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

variable {table : Terminal.Table} {R : Land.Resources z j cap fr table}
    {top mate : Bool → Fin n → ℕ}

open Restore

namespace Offers

variable (o : Offers R O lo hi w top mate) (d : Landings R O lo hi top E)
    (c : Opening.Circuit h O w p)
include d c

theorem ready (b : Bool) (i : Fin n) : Batch.Ready z.t p (o.job (b,i)) := by
  have reg := o.registered b i
  have lab := o.label b i
  have pin (x : ℕ) (occ : port (cuts O lo hi w) (free O.has b i) x) :
      s((z.t.p.map (embed G)).getVert x,.inr (free O.has b i + 1)) ∈ p.edges := by
    rw [Walk.getVert_map,embed_apply]
    exact c.provision.ordinary _ ((free_lt d.count _ _ _).trans_le (base_ge j)) x occ
  refine ⟨Nat.succ_pos _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,_,e⟩ := reg.exterior y hy
    exact ⟨x,e⟩
  · intro y hy
    obtain ⟨x,_,off,e⟩ := reg.exterior y hy
    exact outside_of_real ⟨x,off,e⟩
  · apply pin
    exact reg.port.symm ▸ o.first b i
  · apply pin
    exact reg.stop.symm ▸ o.last b i
  · intro x hx k lower upper
    have cross : Cross (R.band (top b i)).port x k := by
      rw [← reg.port]
      exact ⟨lower,upper⟩
    have atStart := reg.start x hx
    have trim := (R.aligned _ lab).trim_range atStart cross
    rw [rail_edge_eq]
    exact c.provision.rails k (trim.2.trans_le (R.length _ lab)) (d.trim c o atStart cross)
  · intro m x rng
    have within := in_range_le rng
    have used := (reg.rail x (Or.inr ⟨m,rng⟩)).2
    exact c.provision.sound x within (d.slot_clear c o used (reg.slots m x rng))
  · apply Finset.disjoint_left.mpr
    intro y hy mem
    obtain ⟨x,hx,off,rfl⟩ := reg.exterior y hy
    have clear := Finset.disjoint_left.mp (R.away _ lab) hx
    rcases h.outside c.provision x off (List.mem_toFinset.mp mem) with hd|old|⟨eq,k,ht⟩
    · exact clear (mem_union_right _ (List.mem_toFinset.mpr hd))
    · exact clear (mem_union_left _ (mem_sdiff.mp old).1)
    · exact R.tails _ lab _ (o.outside_root d eq rank k) x hx off ht

theorem current : Batch.CurrentAt 6 z.t fr E o.jobs p := by
  refine ⟨o.apart d c,?_,?_,?_,?_,?_⟩
  · intro job mem
    obtain ⟨b,i,rfl⟩ := o.mem_job mem
    exact o.ready d c b i
  · intro job mem
    obtain ⟨b,i,rfl⟩ := o.mem_job mem
    exact Nat.succ_le_of_lt (free_lt d.count O.has b i)
  · intro m pos small mem
    obtain ⟨b,i,e⟩ := c.classify mem pos small
    exact ⟨_,o.job_mem b i,e⟩
  · intro job mem x _ old
    obtain ⟨b,i,rfl⟩ := o.mem_job mem
    have reg := o.registered b i
    constructor
    · intro hit
      exact Finset.disjoint_left.mp (R.away _ (o.label b i)) (reg.rail x hit).2
        (mem_union_left _ (mem_sdiff.mp old).1)
    · intro e
      exact o.outside_old d b i (e.trans reg.stop ▸ old)
  · intro job mem x old _ hx
    obtain ⟨b,i,rfl⟩ := o.mem_job mem
    obtain ⟨y,hy,_,e⟩ := (o.registered b i).exterior _ hx
    obtain rfl := Sum.inl.inj e
    exact Finset.disjoint_left.mp (R.away _ (o.label b i)) hy
      (mem_union_left _ (mem_sdiff.mp old).1)

include o in
theorem replay : Replayed h p := by
  have len := c.long
  have budget := o.bill d.count
  obtain ⟨v,q,after⟩ := (o.current d c).replay h.sites c.provision.cycle
    c.provision.left c.provision.right (by omega)
  have bill := after.cost
  exact ⟨v,q,after.cycle,after.left,after.right,after.markers,after.retained,
    after.sound,after.keep,after.clear,by omega⟩

end Offers

end LargeTransversals.Upper.Cube.Opening

end

end

section

noncomputable section

/-! # Resolving the ordinary markers of all three wiring tests -/

namespace LargeTransversals.Upper.Cube.Opening

open SimpleGraph Finset Search Search.Splice Search.Wiring Search.Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j n cap : ℕ}
    {O : Order j n} {lo hi : Index j n → ℕ} {π : Wiring.Step j n} {rank : Rank n}
    {fr : Frame z.t} {E : Finset V} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {w : Index j n → ℕ × ℕ} {h : Replay.Data z lo hi π rank fr E cap}

variable {table : Terminal.Table} {R : Land.Resources z j cap fr table}
    {top mate : Bool → Fin n → ℕ}

/-- A gap can take its two suppliers in either order. After that choice
the two incoming histories are entirely ordinary one-sided jobs. -/
theorem gaps {f : Flips n}
    (c : Opening.Circuit h O w p) (d : Landings R O lo hi top E) (hj : 0 < j)
    (ports : FreePorts (cuts O lo hi w) O lo hi f)
    (incident : ∀ b i, (top b i, freeMate O lo hi f b i) ∈ table) :
    Replayed h p := by
  have west (i : Fin n) : freeMate O lo hi f (f i) i = lo (.gap i) := by
    simp [freeMate,d.full]
  have east (i : Fin n) : freeMate O lo hi f (!(f i)) i = hi (.gap i) := by
    cases hf : f i <;> simp [freeMate,d.full,hf]
  have offers : Offers R O lo hi w top (freeMate O lo hi f) := by
    refine ⟨incident,?_,?_,?_,fun b i => (ports b i _).mpr (Or.inr rfl)⟩
    · intro i
      exact ⟨west i ▸ Land.point (incident (f i) i),
        east i ▸ Land.point (incident (!(f i)) i)⟩
    · intro b i
      refine ⟨i,?_⟩
      rw [freeMate,ite_eq_left (d.full i)]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro b i
      apply (ports b i _).mpr
      rw [R.port _ (Land.label (incident b i)),d.low,ite_eq_right hj.ne',ite_eq_right hj.ne']
      exact Or.inl rfl
  exact offers.replay d c

section Terminal

variable {lo hi : Index j 2 → ℕ} {O : Order j 2} {w : Index j 2 → ℕ × ℕ}
    {π : Wiring.Step j 2} {rank : Rank 2} {top : Bool → Fin 2 → ℕ}
    {h : Replay.Data z lo hi π rank fr E cap}

/-- The two targets can take independently prescribed permutations of
their two suppliers. The depth-zero case uses right-going root bands. -/
theorem terminal {a : Assign}
    (c : Opening.Circuit h O w p) (d : Landings R O lo hi top E)
    (ports : TerminalPorts (cuts O lo hi w) lo hi a)
    (incident : ∀ b i, (top b i, terminalMate lo hi a b i) ∈ table) :
    Replayed h p := by
  have offers : Offers R O lo hi w top (terminalMate lo hi a) := by
    refine ⟨incident,?_,?_,?_,?_⟩
    · intro i
      have lw := Land.point (incident false (a false i))
      have rw' := Land.point (incident true (a true i))
      simpa only [terminalMate,Bool.false_eq_true,ite_false,ite_true,
        Equiv.symm_apply_apply] using And.intro lw rw'
    · intro b i
      exact ⟨(a b).symm i,by cases b <;> simp [terminalMate]⟩
    · intro b i
      rw [free,ite_eq_left (d.full i)]
      apply (ports b i _).mpr
      rw [R.port _ (Land.label (incident b i)),terminalGate,d.low,d.high]
      split <;> exact Or.inl rfl
    · intro b i
      rw [free,ite_eq_left (d.full i)]
      exact (ports b i _).mpr (Or.inr rfl)
  exact offers.replay d c

end Terminal

end LargeTransversals.Upper.Cube.Opening

end

end
