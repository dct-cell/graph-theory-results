module

public import LPTLCT.Upper.Parallel.Arrange
public import LPTLCT.Upper.Parallel.ContactsPart1
public import LPTLCT.Upper.Parallel.ReturnPart1

@[expose] public section

section

noncomputable section

/-!
# Direct tests in a single panel

The simultaneous phase only rules out tests for a compatible pair of
groups within this one panel. No common choice of panel for all possible
tests is required.
-/

namespace LargeTransversals.Upper.Poly.Conflict

open SimpleGraph Finset Search Cube.Joint

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ j : ℕ} {t : Track G P σ}

def CompatibleOnly (A : Panel j) (q : Data t) : Prop :=
  ∀ C : Cube.Conflict.Three q,
    A.Compatible (q.group (C.left 0)) (q.group (C.right 0)) → False

def Separated (A : Panel j) (q : Data t) (K : Finset ℕ) : Prop :=
  ∀ i ∈ K, ∀ l ∈ K, A.Compatible (q.group i) (q.group l) →
    ∀ m : Forbid.Mask V, Forbid.Test t.p (q.W i) (q.W l) m q.g q.g →
      Disjoint (m.used t.p) (q.before i l) → i = l

theorem CompatibleOnly.restrict {A : Panel j} {q : Data t} (h : CompatibleOnly A q)
    {K : Finset ℕ} (sub : K ⊆ q.labels) : CompatibleOnly A (q.restrict K) :=
  fun C ok => h ⟨C.left,C.right,C.mask,fun i => ⟨sub (C.valid i).1,sub (C.valid i).2⟩,
    C.groupL,C.groupR,C.distinct,C.injL,C.injR,C.test,C.clear,C.old,C.separate,C.avoid⟩ ok

end LargeTransversals.Upper.Poly.Conflict

end

end

section

noncomputable section

/-!
# Pruning the compatible pairs of a panel

For a fixed pair use only the labels in its two groups. The earlier
two-group matching argument then applies unchanged. Taking the union of
the resulting covers does not require that any third group be compatible.
-/

namespace LargeTransversals.Upper.Poly.Conflict

open SimpleGraph Finset Search Cube.Joint

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ j : ℕ} {t : Track G P σ} {q : Data t} {A : Panel j}

def pair (q : Data t) (a b : ℕ) :=
  q.labels.filter fun i => q.group i = a ∨ q.group i = b

theorem pair_sub (q : Data t) (a b : ℕ) : pair q a b ⊆ q.labels := filter_subset _ _

theorem CompatibleOnly.pair_no (h : CompatibleOnly A q)
    {a b : ℕ} (ok : A.Compatible a b) :
    Cube.Conflict.NoThree (q.restrict (pair q a b)) := by
  intro C
  have diff : q.group (C.left 0) ≠ q.group (C.right 0) := C.distinct _ _
  apply h.restrict (pair_sub q a b) C
  change A.Compatible (q.group (C.left 0)) (q.group (C.right 0))
  have L : C.left 0 ∈ pair q a b := (C.valid 0).1
  have R : C.right 0 ∈ pair q a b := (C.valid 0).2
  rcases (mem_filter.mp L).2 with l | l <;> rcases (mem_filter.mp R).2 with r | r
  · exact (diff (l.trans r.symm)).elim
  · rwa [l,r]
  · rw [l,r]
    exact ok.symm
  exact (diff (l.trans r.symm)).elim

theorem cover (valid : q.Valid) (no : CompatibleOnly A q) (a b : ℕ) :
    ∃ cut : Finset ℕ, cut.card ≤ 4 ∧
      ∀ i k, q.group i = a → q.group k = b → a ≠ b → A.Compatible a b →
        Cube.Conflict.Domain q i k → i ∈ cut ∨ k ∈ cut := by
  by_cases ok : A.Compatible a b
  · obtain ⟨cut,bound,block⟩ := Cube.Conflict.cover_pair
      (valid.restrict (pair_sub _ a b)) (no.pair_no ok) a b
    refine ⟨cut,bound,?_⟩
    intro i k gi gk ne _ w
    have hi : i ∈ pair q a b := mem_filter.mpr ⟨w.left,Or.inl gi⟩
    have hk : k ∈ pair q a b := mem_filter.mpr ⟨w.right,Or.inr gk⟩
    exact block i k gi gk ne
      ⟨hi,hk,w.L,w.connected,w.free,w.hitsL,w.hitsR,w.mask,w.test,w.sub⟩
  exact ⟨∅,by simp,fun _ _ _ _ _ bad => (ok bad).elim⟩

theorem prune [Fintype V] (A : Panel j) (q : Data t) (valid : q.Valid)
    (no : CompatibleOnly A q) (hj : 0 < j) :
    ∃ K ⊆ q.labels, (q.labels \ K).card ≤ 4*q.groups.card^2 ∧ Separated A q K := by
  choose block small covers using cover valid no
  let cut := (q.groups ×ˢ q.groups).biUnion fun p => block p.1 p.2
  have count : cut.card ≤ 4*q.groups.card^2 := by
    refine (card_biUnion_le_card_mul (q.groups ×ˢ q.groups)
      (fun p => block p.1 p.2) 4 (fun _ _ => small _ _)).trans ?_
    rw [card_product,pow_two,Nat.mul_comm]
  refine ⟨q.labels \ cut,sdiff_subset,?_,?_⟩
  · refine le_trans (card_le_card ?_) count
    intro i hi
    obtain ⟨h,ne⟩ := mem_sdiff.mp hi
    exact by_contra fun out => ne (mem_sdiff.mpr ⟨h,out⟩)
  intro i hi k hk ok m test clear
  obtain ⟨L,comp,left,right,trial⟩ := local_test test clear
  obtain ⟨li,ci⟩ := mem_sdiff.mp hi
  obtain ⟨lk,ck⟩ := mem_sdiff.mp hk
  have w : Cube.Conflict.Domain q i k :=
    ⟨li,lk,L,comp.connected,comp.free,Data.starts_touch (q:=q) (i:=i) left,
      Data.starts_touch (q:=q) (i:=k) right,_,trial,Focus.mask_used⟩
  have both : (q.group i,q.group k) ∈ q.groups ×ˢ q.groups :=
    mem_product.mpr ⟨mem_image_of_mem _ li,mem_image_of_mem _ lk⟩
  rcases covers _ _ i k rfl rfl (ok.ne hj) ok w with h | h
  · exact (ci (mem_biUnion.mpr ⟨_,both,h⟩)).elim
  exact (ck (mem_biUnion.mpr ⟨_,both,h⟩)).elim

section Stage

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap : ℕ} {fr : Inherit.Frame z.t}
    {q : Data z.t.reverse}

theorem compatible (stage : Cube.Conflict.Stage z fr A.group q cap)
    (L : Ladder z M cap j fr A.group) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (zn : Zoned A L) : CompatibleOnly A q :=
  stage.polyProhibit L hj depth charge zn

end Stage
end LargeTransversals.Upper.Poly.Conflict

end

end

section

noncomputable section

/-! # The two readings of the panel memberships -/

namespace LargeTransversals.Upper.Poly.Conflict

open Finset SimpleGraph Search
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ k j : ℕ}
   {t : Track G P σ} {q : Sim.Data t k} {A : Atlas k j}

/-- A label that is active in the atlas participates in this panel's
individual separator. Group names use the original orientation. -/
def Aligned (A : Atlas k j) (q : Sim.Data t k) : Prop :=
  (∀ w i, i ∈ q.labels → q.group w i = (A w).group (t.p.length-i)) ∧
    ∀ w i, i ∈ q.labels → (A w).Active (q.group w i) → q.group w i ∈ q.active w

def Access (A : Atlas k j) (q : Sim.Data t k) : Prop :=
  ∀ i ∈ q.labels, ∀ x ∈ q.labels, i ≠ x →
    ∃ w, i ∈ q.members w ∧ x ∈ q.members w ∧
      (A w).Compatible (q.group w i) (q.group w x)

theorem members_sub {K : Finset ℕ} (sub : K ⊆ q.labels) (w : Index k) :
    (q.restrict K).members w ⊆ q.members w := by
  intro x hx
  obtain ⟨m,ok⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sub m,ok⟩

theorem Aligned.restrict (al : Aligned A q) {K : Finset ℕ} (sub : K ⊆ q.labels) :
    Aligned A (q.restrict K) :=
  ⟨fun w i hi => al.1 w i (sub hi),fun w i hi => al.2 w i (sub hi)⟩

theorem Aligned.member (al : Aligned A q)
    {w : Index k} {i : ℕ} (hi : i ∈ q.labels)
    (ok : (A w).Active ((A w).group (t.p.length-i))) :
    i ∈ q.members w :=
  mem_filter.mpr ⟨hi,al.2 w i hi (by rwa [al.1 w i hi])⟩

theorem compatible_restrict (no : ∀ w, CompatibleOnly (A w) (q.atPanel w))
    {K : Finset ℕ} (sub : K ⊆ q.labels) (w : Index k) :
    CompatibleOnly (A w) ((q.restrict K).atPanel w) :=
  (no w).restrict (members_sub sub w)

theorem good {X : Finset ℕ} (pl : A.Plenty X)
    {i y : ℕ} (hi : i ∈ X) (hy : y ∈ X) (ne : i ≠ y) :
    ∃ w, (A w).Good i y := by
  classical
  by_contra! none
  have size := pl.pairs i hi y hy ne
  have eq : Atlas.errors k (fun w => ¬ (A w).Good i y) = panels k := by
    simp [Atlas.errors,none]
  have pos := panels_pos k
  omega

theorem Aligned.access (al : Aligned A q) (ok : q.Valid)
    {X : Finset ℕ} (pl : A.Plenty X) (sub : ∀ i ∈ q.labels, t.p.length-i ∈ X) :
    Access A q := by
  have bound (i : ℕ) (hi : i ∈ q.labels) : i ≤ t.p.length := by
    have m : i ∈ (q.atPanel (q.primary i)).labels := mem_filter.mpr ⟨hi,ok.cover i hi⟩
    have lim := (ok.panels (q.primary i)).window i m
    exact lim.1.le.trans lim.2
  intro i hi y hy diff
  have ne : t.p.length-i ≠ t.p.length-y := by
    have := bound i hi
    have := bound y hy
    omega
  obtain ⟨w,yes⟩ := good pl (sub i hi) (sub y hy) ne
  refine ⟨w,al.member hi yes.1,al.member hy yes.2.1,?_⟩
  rw [al.1 w i hi,al.1 w y hy]
  exact yes

section
variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap : ℕ} {r : Sim.Data z.t.reverse k}

theorem same_restrict (same : ∀ w, Cube.Conflict.Same z M cap j (r.atPanel w))
    {K : Finset ℕ} (sub : K ⊆ r.labels) (w : Index k) :
    Cube.Conflict.Same z M cap j ((r.restrict K).atPanel w) :=
  (same w).restrict (members_sub sub w)

end
end LargeTransversals.Upper.Poly.Conflict

end

end

section

noncomputable section

/-!
# A single deletion for all panels

At every panel take the cover of its compatible pairs. The sum of the
squared group counts is bounded by the square of their total. The panel
used for any two surviving labels is chosen only for those two labels.
-/

namespace LargeTransversals.Upper.Poly.Conflict

open Finset SimpleGraph Search
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ k j : ℕ} {t : Track G P σ}

omit [Fintype V] in
theorem group_bound (q : Sim.Data t k) (w : Index k) :
    (q.atPanel w).groups.card ≤ (q.active w).card := by
  apply card_le_card
  intro g hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  exact (mem_filter.mp (show i ∈ q.members w from hi)).2

omit [Fintype V] in
theorem union_size (q : Sim.Data t k) (cut : Index k → Finset ℕ)
    (small : ∀ w, (cut w).card ≤ 4*(q.atPanel w).groups.card^2) :
    (univ.biUnion cut).card ≤ 4*q.S^2 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ w, 4*q.S*(q.active w).card := by
      refine sum_le_sum fun w _ => (small w).trans ?_
      have bound : (q.active w).card ≤ q.S :=
        single_le_sum (f := fun x => (q.active x).card)
          (fun _ _ => Nat.zero_le _) (mem_univ w)
      rw [pow_two,← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((group_bound q w).trans bound))
        (group_bound q w)
    _ = _ := by rw [← mul_sum,pow_two,← Nat.mul_assoc];rfl

theorem aggregate (A : Atlas k j) (q : Sim.Data t k) (valid : q.Valid) (hj : 0 < j)
    (no : ∀ w, CompatibleOnly (A w) (q.atPanel w)) (good : Access A q) :
    ∃ Y ⊆ q.labels, (q.labels \ Y).card ≤ 4*q.S^2 ∧ (q.restrict Y).NoDirect := by
  choose K _ small separated using fun w =>
    prune (A w) (q.atPanel w) (valid.panels w) (no w) hj
  let cut := fun w => (q.atPanel w).labels \ K w
  let Y := q.labels \ univ.biUnion cut
  have stays (i : ℕ) (hi : i ∈ Y) (w : Index k) (m : i ∈ q.members w) :
      i ∈ K w := by
    by_contra outside
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨w,mem_univ w,mem_sdiff.mpr ⟨m,outside⟩⟩)
  refine ⟨Y,sdiff_subset,?_,?_⟩
  · apply le_trans _ (union_size q cut small)
    apply card_le_card
    intro i hi
    obtain ⟨h,ne⟩ := mem_sdiff.mp hi
    exact by_contra fun f => ne (mem_sdiff.mpr ⟨h,f⟩)
  · intro i hi x hx diff
    have vi : i ∈ Y := hi
    have vx : x ∈ Y := hx
    obtain ⟨w,wi,wx,ok⟩ := good i (mem_sdiff.mp vi).1 x (mem_sdiff.mp vx).1 diff
    refine ⟨w,mem_filter.mpr ⟨hi,(mem_filter.mp wi).2⟩,
      mem_filter.mpr ⟨hx,(mem_filter.mp wx).2⟩,?_⟩
    intro m test free
    exact diff (separated w i (stays i vi w wi) x (stays x vx w wx) ok m test free)

end LargeTransversals.Upper.Poly.Conflict

end

end

section

noncomputable section

/-!
# Exterior contacts in compatible groups

The fresh search uses one common collection of histories. For each test
we read the same six histories in one panel, changing only group names.
The primary membership used for the fresh queue does not constrain this
choice of panel.
-/

namespace LargeTransversals.Upper.Poly.Conflict

open SimpleGraph Finset Search Cube.Fresh

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ k j : ℕ} {t : Track G P σ} {q : Sim.Data t k} {A : Atlas k j}
    {front : Finset V} {w : Index k}

theorem recorded (r : Run q.main front) :
    Cube.Conflict.Snapshot q.main front r.A r.d :=
  ⟨r.valid,r.terrain,r.done.toRecorded,r.dd⟩

/-- An encounter of two real fresh labels can be tested in whichever
panel is selected. The two labels themselves must be active in it. -/
theorem encounter (r : Run q.main front) (w : Index k)
    {i l : ℕ} {v : V} (hi : v ∈ Count.off r.A i r.d) (hl : v ∈ Count.off r.A l r.d)
    (ne : i ≠ l) :
    Cube.Conflict.StopTest (q.atPanel w) i l v (Cube.Conflict.witness r.A i l v) := by
  have s := (recorded r).stop_test hi hl ne
  exact ⟨s.off,s.miss,s.test,s.away⟩

theorem outer_match (r : Run q.main front)
    (no : CompatibleOnly (A w) (q.atPanel w))
    {a b : ℕ} (ab : a ≠ b) (ok : (A w).Compatible a b)
    (x : Fin 3 → V) (i l : Fin 3 → ℕ) (hx : Function.Injective x)
    (hi : Function.Injective i) (hl : Function.Injective l)
    (left : ∀ h, x h ∈ Count.off r.A (i h) r.d)
    (right : ∀ h, x h ∈ Count.off r.A (l h) r.d)
    (mi : ∀ h, i h ∈ q.members w) (ml : ∀ h, l h ∈ q.members w)
    (ga : ∀ h, q.group w (i h) = a) (gb : ∀ h, q.group w (l h) = b) : False := by
  have s := recorded r
  have li (h) := s.owner (left h)
  have rl (h) := s.owner (right h)
  have gi (h m) := (ga h).trans (ga m).symm
  have gl (h m) := (gb h).trans (gb m).symm
  have sep (h m) : q.group w (i h) ≠ q.group w (l m) :=
    fun e => ab ((ga h).symm.trans (e.trans (gb m)))
  have diff (h m) : i h ≠ l m := fun e => sep h m (congrArg _ e)
  have event (h) := encounter r w (left h) (right h) (diff h h)
  let C : Cube.Conflict.Three (q.atPanel w) := {
    left := i
    right := l
    mask := fun h => Cube.Conflict.witness r.A (i h) (l h) (x h)
    valid := fun h => ⟨mi h,ml h⟩
    groupL := gi
    groupR := gl
    distinct := sep
    injL := hi
    injR := hl
    test := fun h => (event h).test
    clear := fun h => (event h).clear
    old := fun h => (event h).old
    separate := fun h m ne =>
      s.independent (left h) (right h) (left m) (right m) (hx.ne ne)
        (hi.ne ne) (diff h m) (diff m h).symm (hl.ne ne)
    avoid := fun h m ne => Finset.disjoint_union_right.mpr
      ⟨s.avoid_test (left h) (right h) (li m) (hi.ne ne) (diff m h).symm,
       s.avoid_test (left h) (right h) (rl m) (diff h m) (hl.ne ne)⟩ }
  apply no C
  change (A w).Compatible (q.group w (i 0)) (q.group w (l 0))
  rwa [ga 0,gb 0]

theorem Aligned.off_name (al : Aligned A q) (r : Run q.main front)
    {x : V} {i : ℕ} (hit : (i,x) ∈ r.O) :
    i ≤ t.p.length ∧ t.p.length-i ∈ q.labels ∧
    ∀ w, q.group w (t.p.length-i) = (A w).group i := by
  obtain ⟨le,mem⟩ := (mem_labels r.valid).mp (r.mem_O.mp hit).1
  have li := kept_sub q.main mem
  refine ⟨le,li,fun w => ?_⟩
  rw [al.1 _ _ li,Nat.sub_sub_self le]

theorem Aligned.off_panel (al : Aligned A q) (r : Run q.main front)
    {x : V} {i : ℕ} (hit : (i,x) ∈ r.O)
    (ok : (A w).Active ((A w).group i)) :
    t.p.length-i ∈ q.members w := by
  have hx := al.off_name r hit
  exact mem_filter.mpr ⟨hx.2.1,al.2 w _ hx.2.1 (by rwa [hx.2.2 w])⟩

theorem Aligned.off_small (al : Aligned A q) (r : Run q.main front)
    (no : CompatibleOnly (A w) (q.atPanel w)) :
    Contacts.NoMatch (A w) (fun v i => (i,v) ∈ r.O) 3 := by
  intro a b ab ok x i l hx hi hl hit
  have si (h) := al.off_name r (hit h).1
  have sl (h) := al.off_name r (hit h).2.1
  refine outer_match r no ab ok x (fun h => t.p.length-i h) (fun h => t.p.length-l h)
    hx ?_ ?_ (fun h => (r.mem_O.mp (hit h).1).2) (fun h => (r.mem_O.mp (hit h).2.1).2)
      ?_ ?_ ?_ ?_
  · intro h m eq
    dsimp only at eq
    exact hi (by have := (si h).1; have := (si m).1; omega)
  · intro h m eq
    dsimp only at eq
    exact hl (by have := (sl h).1; have := (sl m).1; omega)
  · exact fun h => al.off_panel r (hit h).1 (by rw [(hit h).2.2.1]; exact ok.1)
  · exact fun h => al.off_panel r (hit h).2.1 (by rw [(hit h).2.2.2]; exact ok.2.1)
  · exact fun h => ((si h).2.2 w).trans (hit h).2.2.1
  · exact fun h => ((sl h).2.2 w).trans (hit h).2.2.2

section
variable {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap : ℕ} {q : Sim.Data z.t.reverse k}

theorem controlled (al : Aligned A q) (r : Run q.main front)
    (cyc : q.D = z.d.support.toFinset)
    (same : ∀ w, Cube.Conflict.Same z M cap j (q.atPanel w))
    (no : ∀ w, CompatibleOnly (A w) (q.atPanel w)) (w : Index k) :
    Contacts.Controlled (A w) (fun v i => (i,v) ∈ r.O) 3 := by
  refine ⟨?_,al.off_small r (no w)⟩
  intro x i l ii il eq active
  have hi := al.off_name r ii
  have hl := al.off_name r il
  have si := al.off_panel r ii active
  have sl := al.off_panel r (w := w) il (by rwa [← eq])
  have grp := (hi.2.2 w).trans (eq.trans (hl.2.2 w).symm)
  suffices z.t.reverse.p.length - i = z.t.reverse.p.length - l by
    have := hi.1
    have := hl.1
    omega
  by_contra different
  have test := encounter r w (r.mem_O.mp ii).2 (r.mem_O.mp il).2 different
  exact different ((same w).equal cyc si sl grp test)

end
end LargeTransversals.Upper.Poly.Conflict

end

end

section

noncomputable section

/-!
# The two conflict estimates for a given collection of private cuts

Use the full collection of gates for the compatible-pair deletions.
Both the individual tests and the two-role tests persist on every
subset chosen before the common search.
-/

namespace LargeTransversals.Upper.Poly
open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j}

namespace Ready

variable (v : Ready u)

theorem compatibleOf (c : Cube.First.Context z ξ k M) (depth : j+1 ≤ M)
    (cut : Index k → ℕ → Finset V)
    (stage : ∀ w, Cube.Conflict.Stage z v.fr (v.atlas w).group
      ((v.sim cut).atPanel w) (allowance M z.d.length)) (w : Index k) :
    Conflict.CompatibleOnly (v.atlas w) ((v.sim cut).atPanel w) :=
  Conflict.compatible (stage w) (v.ladder w) (Nat.succ_pos j) depth
    (c.thresholds.ret.charge_cap z c.standard) (v.zoned w)

theorem pruneOf (cut : Index k → ℕ → Finset V) (cuts : v.Cuts cut)
    (aligned : Conflict.Aligned v.atlas (v.sim cut))
    (no : ∀ w, Conflict.CompatibleOnly (v.atlas w) ((v.sim cut).atPanel w)) :
    ∃ Y ⊆ v.labels, v.m ≤ Y.card + 4*v.S^2 ∧ (v.data cut Y).NoDirect := by
  have sub (i : ℕ) (hi : i ∈ (v.sim cut).labels) : z.t.reverse.p.length-i ∈ v.fr.roots := by
    rw [Reserve.reverse_length]
    exact v.label_root hi
  obtain ⟨Y,inside,loss,avoid⟩ := Conflict.aggregate v.atlas (v.sim cut) cuts.valid
    (Nat.succ_pos _) no (aligned.access cuts.valid v.plenty sub)
  have cost : ((v.sim cut).labels \ Y).card ≤ 4*v.S^2 :=
    loss.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (v.sim_count cut) 2))
  have size := card_sdiff_add_card_eq_card inside
  have eq : (v.sim cut).labels.card = v.m := v.label_count
  exact ⟨Y,inside,by omega,avoid⟩

end Ready

namespace Screen

variable {v : Ready u} (a : Screen v)

theorem controlledOf (al : Conflict.Aligned v.atlas a.sim)
    (same : ∀ w, Cube.Conflict.Same z M (allowance M z.d.length) (j+1)
      ((v.sim a.cut).atPanel w))
    (no : ∀ w, Conflict.CompatibleOnly (v.atlas w) ((v.sim a.cut).atPanel w))
    (w : Index k) : Contacts.Controlled (v.atlas w) (fun x i => (i,x) ∈ a.r.O) 3 :=
  Conflict.controlled al a.r rfl (Conflict.same_restrict same a.sub)
    (Conflict.compatible_restrict no a.sub) w

end Screen
end LargeTransversals.Upper.Poly

end

end
