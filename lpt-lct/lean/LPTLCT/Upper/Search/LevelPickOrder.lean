module

public import LPTLCT.Upper.Search.RestoreGap
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

section

/-!
# The residue and its partner pool

A gate of rank y has cell ⌊4y/w⌋. Equal residues either mean equal
cells, or a difference of at least 32R cells. A partner strictly
fewer than 2w ranks earlier can only be zero to eight cells back.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset

theorem residueGap {w R a y : ℕ} (pos : 0 < w) (r : 2 ≤ R) (ay : a ≤ y)
    (same : (4*a/w) % (32*R) = (4*y/w) % (32*R)) :
    2*(y-a) < w ∨ 4*R*w < y-a := by
  have ha := Nat.div_add_mod' (4*a) w
  have hy := Nat.div_add_mod' (4*y) w
  have ma := Nat.mod_lt (4*a) pos
  have my := Nat.mod_lt (4*y) pos
  have cc : 4*a/w ≤ 4*y/w := Nat.div_le_div_right (by omega)
  rcases cc.eq_or_lt with h | h
  · left
    rw [h] at ha
    omega
  · right
    have ra := Nat.div_add_mod (4*a/w) (32*R)
    have ry := Nat.div_add_mod (4*y/w) (32*R)
    have q : 4*a/w/(32*R) < 4*y/w/(32*R) := by
      by_contra bad
      have le := Nat.mul_le_mul_left (32*R) (Nat.le_of_not_gt bad)
      omega
    have divs := Nat.mul_le_mul_left (32*R) (Nat.succ_le_iff.mpr q)
    rw [Nat.mul_succ] at divs
    have gap : 4*a/w + 32*R ≤ 4*y/w := by omega
    have gt := Nat.mul_le_mul_right w gap
    rw [Nat.add_mul,show 32*R*w = 8*(4*R*w) by ring] at gt
    have lb : 1*w ≤ 4*R*w := Nat.mul_le_mul_right w (by omega)
    omega

theorem earlierCell {w z y : ℕ} (pos : 0 < w)
    (zy : z ≤ y) (near : y-z < 2*w) : 4*y/w ≤ 4*z/w + 8 := by
  have hz := Nat.div_add_mod' (4*z) w
  have hy := Nat.div_add_mod' (4*y) w
  have mz := Nat.mod_lt (4*z) pos
  by_contra bad
  have big : 4*z/w + 9 ≤ 4*y/w := by omega
  have gt := Nat.mul_le_mul_right w big
  rw [Nat.add_mul] at gt
  omega

theorem enclosingBin {d R w n : ℕ} (far : 4*R*w < d) (bound : d ≤ n) :
    ∃ l < Nat.log 2 n + 1, R*w < 2^l ∧ 2^l ≤ d ∧ d < 2*2^l := by
  have e : 4*R*w = 4*(R*w) := Nat.mul_assoc _ _ _
  have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [pow_succ'] at upper
  exact ⟨Nat.log 2 d, Nat.lt_succ_of_le (Nat.log_mono_right bound), by omega,
    Nat.pow_log_le_self 2 (by omega), upper⟩

/-- The two sets are chosen together. Every potential earlier
partner in the prescribed bin already belongs to P. -/
theorem choosePool (A X : Finset ℕ) (sector : ℕ → ℕ) {w R K : ℕ}
    (sub : A ⊆ X) (many : X.card ≤ K*A.card) (pos : 0 < w) (r : 2 ≤ R)
    (kp : 0 < K) :
    ∃ (E P : Finset ℕ), E ⊆ A ∧ E ⊆ P ∧ P ⊆ X ∧
      A.card ≤ 64*R*E.card ∧ P.card ≤ 18*K*E.card ∧
      (∀ a ∈ E, ∀ y ∈ E,
        4*gateIndex X sector a/w % (32*R) = 4*gateIndex X sector y/w % (32*R)) ∧
      ∀ y ∈ E, ∀ z ∈ X, z < y → sector z = sector y →
        gateIndex X sector y - gateIndex X sector z < 2*w → z ∈ P := by
  let f (z : ℕ) := 4*gateIndex X sector z/w
  obtain ⟨q,_,large,small⟩ := richResidue (M := 32*R) A X f (by omega) kp many
  let E := A.filter fun y => f y % (32*R) = q
  let P := X.filter fun z => q ∈ (range 9).image (fun i => (f z + i) % (32*R))
  have cell (y : ℕ) (hy : y ∈ E) : f y % (32*R) = q := (mem_filter.mp hy).2
  have inPool (y : ℕ) (hy : y ∈ E) (z : ℕ) (hz : z ∈ X)
      (sites : f z ≤ f y) (back : f y ≤ f z + 8) : z ∈ P := by
    apply mem_filter.mpr
    refine ⟨hz,mem_image.mpr ⟨f y - f z, mem_range.mpr (by omega), ?_⟩⟩
    rw [Nat.add_sub_of_le sites,cell y hy]
  refine ⟨E,P,filter_subset _ _,?_,filter_subset _ _,?_,small,?_,?_⟩
  · intro y hy
    exact inPool y hy y (sub (mem_filter.mp hy).1) le_rfl (by omega)
  · rw [show 64*R = 2*(32*R) by ring]
    exact large
  · intro a ha y hy
    exact (cell a ha).trans (cell y hy).symm
  · intro y hy z hz zy same near
    have before := (gateIndex_strict hz zy same).le
    exact inPool y hy z hz (Nat.div_le_div_right (Nat.mul_le_mul_left 4 before))
      (earlierCell pos before near)

end LargeTransversals.Upper.Search.LevelPick

end

section

/-!
# Obstructions and the common level

Every failed bin has one obstructing set of at most B vertices and
one exceptional partner. Take their unions separately. The first
is the private forbidden set of the gate. The second is used only
for thinning in the original gate order. The earlier successful
bin is queried after the private obstructions and the whole pool
of possible partners have been fixed.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset

variable {V : Type*} (X : Finset ℕ) (sector : ℕ → ℕ) (C : LevelCert V)

theorem oneObstruction (B j y l : ℕ) :
    ∃ (U : Finset V) (e : ℕ), U.card ≤ B ∧
      (¬ Success X sector C B y j (2^l) →
        ∀ a ∈ X, a < y → sector a = sector y → a ≠ e →
          2^l ≤ gateIndex X sector y - gateIndex X sector a →
          gateIndex X sector y - gateIndex X sector a < 2*2^l →
          ¬ C j a y U) := by
  by_cases works : Success X sector C B y j (2^l)
  · exact ⟨∅,0,by simp,fun bad => False.elim (bad works)⟩
  by_contra none
  apply works
  intro U hu e
  by_contra bad
  apply none
  refine ⟨U,e,hu,?_⟩
  intro _ a ha ay same ne lo hi cert
  exact bad ⟨a,ha,ay,same,ne,lo,hi,cert⟩

theorem blockingSets (n B j : ℕ) (mono : C.Mono) :
    ∃ (S : ℕ → Finset V) (F : ℕ → Finset ℕ),
      (∀ y, (S y).card ≤ B * (Nat.log 2 n + 1)) ∧
      (∀ y, (F y).card ≤ Nat.log 2 n + 1) ∧
      ∀ y l, l < Nat.log 2 n + 1 → ¬ Success X sector C B y j (2^l) →
        ∀ a ∈ X, a < y → sector a = sector y → a ∉ F y →
          2^l ≤ gateIndex X sector y - gateIndex X sector a →
          gateIndex X sector y - gateIndex X sector a < 2*2^l →
          ¬ C j a y (S y) := by
  classical
  choose U e bound using oneObstruction X sector C B j
  let D := range (Nat.log 2 n + 1)
  let S (y : ℕ) := D.biUnion (U y)
  let F (y : ℕ) := D.image (e y)
  refine ⟨S,F,?_,?_,?_⟩
  · intro y
    have b := card_biUnion_le_card_mul D (U y) B (fun l _ => (bound y l).1)
    rw [show D.card = Nat.log 2 n + 1 by exact card_range _,mul_comm] at b
    exact b
  · intro y
    exact card_image_le.trans (card_range _).le
  · intro y l hl bad a ha ay same clear lo hi cert
    have member : l ∈ D := mem_range.mpr hl
    have sub : U y l ⊆ S y := fun _ hv => mem_biUnion.mpr ⟨l,member,hv⟩
    have ne : a ≠ e y l := fun eq => clear (mem_image.mpr ⟨l,member,eq.symm⟩)
    exact (bound y l).2 bad a ha ay same ne lo hi (mono sub cert)

/-- The finite selection lemma for the left search. Here n bounds the
number of gates, R is the permitted multiplicative growth, J the
number of levels, and B the obstacle budget in a robust bin. -/
theorem exists_pick {n R J B : ℕ} (mono : C.Mono) (size : X.card ≤ n)
    (r : 2 ≤ R) (steps : n < R^J) (jpos : 0 < J) :
    Nonempty (LevelPick X sector C n R J B) := by
  let L := Nat.log 2 n + 1
  have lp : 0 < L := Nat.succ_pos _
  obtain ⟨A,j,w,AX,many,hj,hJ,dyadic,top,old⟩ :=
    commonStep X sector C n B r steps jpos
  have wp : 0 < w := by
    obtain ⟨l,_,e⟩ := dyadic
    rw [e]
    exact Nat.pow_pos (by decide)
  obtain ⟨E,P,EA,EP,PX,large,few,residue,available⟩ :=
    choosePool A X sector AX many wp r (by positivity)
  obtain ⟨S,F,small,cap,stop⟩ := blockingSets X sector C n B j mono
  obtain ⟨Y,YE,dense,free⟩ := thinEarlier E F cap
  have YA := YE.trans EA
  have YX := YA.trans AX
  have loss : E.card ≤ 2*L*Y.card :=
    dense.trans (Nat.mul_le_mul_right _ (show L+1 ≤ 2*L by omega))
  have gap (a : ℕ) (ha : a ∈ Y) (y : ℕ) (hy : y ∈ Y)
      (ay : a < y) (same : sector a = sector y) :=
    residueGap wp r (gateIndex_strict (YX ha) ay same).le (residue a (YE ha) y (YE hy))
  refine ⟨{
    Y := Y
    pool := P
    j := j
    w := w
    S := S
    sub := YE.trans EP
    inside := PX
    level := ⟨hj,hJ⟩
    dyadic := dyadic
    many := ?_
    few := ?_
    small := small
    residue := fun a ha y hy => residue a (YE ha) y (YE hy)
    gap := gap
    close := ?_
    robust := ?_
  }⟩
  · calc
      X.card ≤ L^2 * A.card := many
      _ ≤ L^2 * (64*R*E.card) := Nat.mul_le_mul_left _ large
      _ ≤ L^2 * (64*R*(2*L*Y.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ loss)
      _ = 128*R*L^3*Y.card := by ring
  · calc
      P.card ≤ 18*L^2*E.card := few
      _ ≤ 18*L^2*(2*L*Y.card) := Nat.mul_le_mul_left _ loss
      _ = 36*L^3*Y.card := by ring
  · intro a ha y hy ay same cert
    rcases gap a ha y hy ay same with near | far
    · exact near
    obtain ⟨l,hl,high,lo,hi⟩ :=
      enclosingBin far ((Nat.sub_le _ _).trans ((gateIndex_le X sector y).trans size))
    have bad := no_success_above X sector C n B hj hl ((top y (YA hy)).trans_lt high)
    exact False.elim (stop y l hl bad a (YX ha) ay same (free a ha y hy ay) lo hi cert)
  · intro y hy wide
    obtain ⟨prev,chooseOld⟩ := old y (YA hy) wide
    refine ⟨prev,?_⟩
    intro W hw e
    obtain ⟨b,hb,by',same,ne,lo,hi,cert⟩ := chooseOld W hw e
    exact ⟨b,available y (YE hy) b hb by' same hi,by',same,ne,lo,hi,cert⟩

end LargeTransversals.Upper.Search.LevelPick

end

section

/-!
# Comparisons on an intact rail interval

Consecutive rail vertices are consecutive in the path that keeps the
edge. Thus sliding one argument of a comparison along an intact interval
does not change its outcome when the other argument stays outside.
This also handles two pairs with overlapping intact intervals.
-/

namespace LargeTransversals.Upper.Search.LevelPick.ReplayOrder

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t a b c d : V}
    {r : G.Walk s t} {p : G.Walk a b} {q : G.Walk c d}

def pos (r : G.Walk s t) (p : G.Walk a b) (x : ℕ) : ℕ :=
  p.support.idxOf (r.getVert x)

theorem pos_ne (hr : r.IsPath) {x y : ℕ}
    (hx : x ≤ r.length) (hy : y ≤ r.length) (ne : x ≠ y)
    (mx : r.getVert x ∈ p.support) (my : r.getVert y ∈ p.support) :
    pos r p x ≠ pos r p y := by
  intro eq
  apply ne
  apply hr.getVert_injOn hx hy
  exact (p.getVert_support_idxOf mx).symm.trans
    ((congrArg p.getVert eq).trans (p.getVert_support_idxOf my))

theorem unit_step (hp : p.IsPath) {j : ℕ} (e : Restore.edge r j ∈ p.edges) :
    pos r p j + 1 = pos r p (j+1) ∨ pos r p (j+1) + 1 = pos r p j := by
  obtain ⟨i,hi,h⟩ := p.mk_mem_edges_iff_exists.mp e
  unfold pos
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · left
    rw [← h₁,← h₂,path_idx_get hp hi.le,path_idx_get hp hi]
  · right
    rw [← h₁,← h₂,path_idx_get hp hi.le,path_idx_get hp hi]

theorem slide (hr : r.IsPath) (hp : p.IsPath) {x y z : ℕ} (xy : x ≤ y)
    (yr : y ≤ r.length) (zr : z ≤ r.length) (mz : r.getVert z ∈ p.support)
    (outside : z < x ∨ y < z) (full : Restore.Intact r p x y) :
    (pos r p x < pos r p z ↔ pos r p y < pos r p z) ∧
    (pos r p z < pos r p x ↔ pos r p z < pos r p y) := by
  induction y,xy using Nat.le_induction with
  | base => exact ⟨Iff.rfl,Iff.rfl⟩
  | succ y xy ih =>
    have edge := full y xy (Nat.lt_succ_self _)
    have gap := unit_step hp edge
    have left := pos_ne hr (x := y) (by omega) zr (by omega)
      (p.fst_mem_support_of_mem_edges edge) mz
    have right := pos_ne hr (x := y+1) yr zr (by omega)
      (p.snd_mem_support_of_mem_edges edge) mz
    obtain ⟨lt,gt⟩ := ih (by omega) (by omega)
      (fun j lo hi => full j lo (Nat.lt_succ_of_lt hi))
    omega

theorem pairwise_order {S : List V} (nd : S.Nodup) (keep : V → Bool) :
    (S.filter keep).Pairwise fun u v => S.idxOf u < S.idxOf v := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  rw [nd.idxOf_getElem i hi,nd.idxOf_getElem j hj]
  exact ij

/-- Comparing only pairs in increasing original rail order determines
the entire filtered list, including its orientation. -/
theorem filter_eq (hr : r.IsPath) (hp : p.IsPath) (hq : q.IsPath)
    {Q : Finset ℕ} (bound : ∀ x ∈ Q, x ≤ r.length)
    {keep : V → Bool} (hk : ∀ v, keep v = true ↔ v ∈ Q.image r.getVert)
    (left : ∀ x ∈ Q, r.getVert x ∈ p.support)
    (right : ∀ x ∈ Q, r.getVert x ∈ q.support)
    (compare : ∀ x ∈ Q, ∀ y ∈ Q, x < y →
      (pos r p x < pos r p y ↔ pos r q x < pos r q y)) :
    p.support.filter keep = q.support.filter keep := by
  have mem (v : V) : v ∈ p.support.filter keep ↔ v ∈ q.support.filter keep := by
    rw [List.mem_filter,List.mem_filter,hk]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨?_,h⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact right x hx
    · rintro ⟨_,h⟩
      refine ⟨?_,h⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact left x hx
  have perm := (List.perm_ext_iff_of_nodup (hp.support_nodup.filter keep)
    (hq.support_nodup.filter keep)).mpr mem
  refine List.Perm.eq_of_pairwise (le := fun u v => p.support.idxOf u < p.support.idxOf v)
    (fun _ _ _ _ h₁ h₂ => False.elim (Nat.lt_asymm h₁ h₂))
    (pairwise_order hp.support_nodup keep) ?_ perm
  apply List.Pairwise.imp_of_mem _ (pairwise_order hq.support_nodup keep)
  intro u v hu hv lt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ((hk u).mp (List.mem_filter.mp hu).2)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ((hk v).mp (List.mem_filter.mp hv).2)
  change pos r q x < pos r q y at lt
  change pos r p x < pos r p y
  rcases lt_trichotomy x y with xy | xy | xy
  · exact (compare x hx y hy xy).mpr lt
  · subst y
    exact False.elim (Nat.lt_irrefl _ lt)
  · have back := compare y hy x hx xy
    have ne := pos_ne hr (bound x hx) (bound y hy) xy.ne.symm (left x hx) (left y hy)
    omega

end LargeTransversals.Upper.Search.LevelPick.ReplayOrder

end

section

/-!
# A finite code for the moving cut

The sum of the two ranks immediately before and immediately after a
coordinate puts every fixed cut in its own singleton interval.
One bit distinguishes the two sides of the moving cut. Its effect on
the queried positions is determined by its rank among representatives.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset SimpleGraph

def orderCost (d : ℕ) : ℕ := 2 ^ ((2 * (2*d + 1)) ^ 2)

theorem orderCost_mono {d e : ℕ} (le : d ≤ e) : orderCost d ≤ orderCost e := by
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_left (by omega) _

namespace ReplayOrder

def rank (A : Finset ℕ) (i : ℕ) : ℕ := (A.filter (· < i)).card

theorem rank_le (A : Finset ℕ) (i : ℕ) : rank A i ≤ A.card := card_filter_le _ _

theorem rank_mono (A : Finset ℕ) {i j : ℕ} (ij : i ≤ j) : rank A i ≤ rank A j := by
  apply card_le_card
  intro z hz
  obtain ⟨mem,lt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem,lt.trans_le ij⟩

theorem same_rank {A : Finset ℕ} {i j z : ℕ} (eq : rank A i = rank A j)
    (hz : z ∈ A) : z < i ↔ z < j := by
  have sets : A.filter (· < i) = A.filter (· < j) := by
    rcases le_total i j with le | le
    · refine eq_of_subset_of_card_le ?_ eq.ge
      intro x h
      obtain ⟨mem,lt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem,lt.trans_le le⟩
    · symm
      refine eq_of_subset_of_card_le ?_ eq.le
      intro x h
      obtain ⟨mem,lt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem,lt.trans_le le⟩
  simpa only [mem_filter,hz,true_and] using
    (show z ∈ A.filter (· < i) ↔ z ∈ A.filter (· < j) by rw [sets])

abbrev Zone (d : ℕ) := Bool × Fin (2*d+1)
abbrev Signature (a d : ℕ) := Fin (a+1) × Finset (Zone d × Zone d)

theorem card_signature (a d : ℕ) :
    Fintype.card (Signature a d) = (a+1) * orderCost d := by
  simp only [Signature,Zone,orderCost,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_finset,Fintype.card_bool,pow_two]

def tag (D : Finset ℕ) (i x : ℕ) : Zone D.card :=
  (decide (x < i),⟨rank D x + rank D (x+1),by
    have := rank_le D x
    have := rank_le D (x+1)
    omega⟩)

theorem tag_side {D : Finset ℕ} {i x y : ℕ}
    (eq : tag D i x = tag D i y) : x < i ↔ y < i := by
  have side : decide (x < i) = decide (y < i) := congrArg Prod.fst eq
  simpa using congrArg (fun b => b = true) side

theorem tag_clean {D : Finset ℕ} {i x y : ℕ}
    (eq : tag D i x = tag D i y) (xy : x < y) :
    ∀ z ∈ D, z < x ∨ y < z := by
  have sum : rank D x + rank D (x+1) = rank D y + rank D (y+1) :=
    congrArg (fun t => t.2.val) eq
  have l := rank_mono D xy.le
  have r : rank D (x+1) ≤ rank D (y+1) := rank_mono D (Nat.succ_le_succ xy.le)
  intro z hz
  have first := same_rank (show rank D x = rank D y by omega) hz
  have last := same_rank (show rank D (x+1) = rank D (y+1) by omega) hz
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {r : G.Walk s t} {Q D A : Finset ℕ} {rep : ℕ → ℕ}

/-- The possible initial paths vary in endpoints as well as in their cut. -/
structure Sample (r : G.Walk s t) (Q D : Finset ℕ) (rep : ℕ → ℕ) where
  a : V
  b : V
  p : G.Walk a b
  simple : p.IsPath
  all : ∀ x ∈ Q, r.getVert x ∈ p.support
  gate : ℕ
  represented : ∀ x ∈ Q, x < gate ↔ rep x < gate
  full : ∀ x ∈ Q, ∀ y ∈ Q, x < y → (x < gate ↔ y < gate) →
    (∀ z ∈ D, z < x ∨ y < z) → Restore.Intact r p x y

namespace Sample

variable (u v : Sample r Q D rep)

def table : Finset (Zone D.card × Zone D.card) :=
  ((Q ×ˢ Q).filter fun z => z.1 < z.2 ∧ pos r u.p z.1 < pos r u.p z.2).image
    fun z => (tag D u.gate z.1,tag D u.gate z.2)

def signature (A : Finset ℕ) : Signature A.card D.card :=
  (⟨rank A u.gate,Nat.lt_succ_of_le (rank_le _ _)⟩,u.table)

omit [DecidableEq V] in
theorem intact {x y : ℕ} (hx : x ∈ Q) (hy : y ∈ Q) (xy : x ≤ y)
    (eq : tag D u.gate x = tag D u.gate y) : Restore.Intact r u.p x y := by
  rcases xy.eq_or_lt with h | h
  · intro j _ _
    omega
  · exact u.full x hx y hy h (tag_side eq) (tag_clean eq h)

theorem same_tag (cover : ∀ x ∈ Q, rep x ∈ A)
    (same : u.signature A = v.signature A) {x : ℕ} (hx : x ∈ Q) :
    tag D u.gate x = tag D v.gate x := by
  have eq : rank A u.gate = rank A v.gate := congrArg (fun t => t.1.val) same
  have sides : x < u.gate ↔ x < v.gate :=
    (u.represented x hx).trans ((same_rank eq (cover x hx)).trans (v.represented x hx).symm)
  simp only [tag,sides]

end Sample
end ReplayOrder
end LargeTransversals.Upper.Search.LevelPick

end

section

/-!
# Counting filtered replay orders

Two samples with the same signature agree on the comparison of every
two retained vertices. For two pairs x < y and u < v with matching
zones, enlarge each to (min x u, max y v), one endpoint at a time.
At each enlargement the other endpoint is outside the intact interval.
This avoids separating the diagonal and off-diagonal matrix entries.
-/

namespace LargeTransversals.Upper.Search.LevelPick

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
    {r : G.Walk s t} {Q D A : Finset ℕ} {rep : ℕ → ℕ}

namespace ReplayOrder.Sample

variable (u v : Sample r Q D rep)

theorem enlarge (hr : r.IsPath) (bound : ∀ x ∈ Q, x ≤ r.length)
    {l x y h : ℕ} (hl : l ∈ Q) (hx : x ∈ Q) (hy : y ∈ Q) (hh : h ∈ Q)
    (lx : l ≤ x) (xy : x < y) (yh : y ≤ h)
    (le : tag D u.gate l = tag D u.gate x) (ri : tag D u.gate y = tag D u.gate h) :
    pos r u.p x < pos r u.p y ↔ pos r u.p l < pos r u.p h := by
  have first := slide hr u.simple lx (bound _ hx) (bound _ hy) (u.all _ hy)
    (Or.inr xy) (u.intact hl hx lx le)
  have last := slide hr u.simple yh (bound _ hh) (bound _ hl) (u.all _ hl)
    (Or.inl (lx.trans_lt xy)) (u.intact hy hh yh ri)
  exact first.1.symm.trans last.2

theorem same_entry (hr : r.IsPath) (bound : ∀ x ∈ Q, x ≤ r.length)
    {x y z w : ℕ} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) (hw : w ∈ Q)
    (xy : x < y) (zw : z < w)
    (le : tag D u.gate x = tag D u.gate z) (ri : tag D u.gate y = tag D u.gate w) :
    pos r u.p x < pos r u.p y ↔ pos r u.p z < pos r u.p w := by
  have low : min x z ∈ Q ∧ tag D u.gate (min x z) = tag D u.gate x := by
    rcases le_total x z with h | h
    · rw [min_eq_left h]
      exact ⟨hx,rfl⟩
    · rw [min_eq_right h]
      exact ⟨hz,le.symm⟩
  have high : max y w ∈ Q ∧ tag D u.gate y = tag D u.gate (max y w) := by
    rcases le_total y w with h | h
    · rw [max_eq_right h]
      exact ⟨hw,ri⟩
    · rw [max_eq_left h]
      exact ⟨hy,rfl⟩
  have h₁ := u.enlarge hr bound low.1 hx hy high.1 (min_le_left _ _) xy
    (le_max_left _ _) low.2 high.2
  have h₂ := u.enlarge hr bound low.1 hz hw high.1 (min_le_right _ _) zw
    (le_max_right _ _) (low.2.trans le) (ri.symm.trans high.2)
  exact h₁.trans h₂.symm

theorem transfer (hr : r.IsPath) (bound : ∀ x ∈ Q, x ≤ r.length)
    (cover : ∀ x ∈ Q, rep x ∈ A) (same : u.signature A = v.signature A)
    {x y : ℕ} (hx : x ∈ Q) (hy : y ∈ Q) (xy : x < y)
    (positive : pos r u.p x < pos r u.p y) : pos r v.p x < pos r v.p y := by
  have mem : (tag D u.gate x,tag D u.gate y) ∈ u.table :=
    mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy,positive⟩,rfl⟩
  have te : u.table = v.table := congrArg Prod.snd same
  rw [te,u.same_tag v cover same hx,u.same_tag v cover same hy] at mem
  obtain ⟨⟨z,w⟩,good,eq⟩ := mem_image.mp mem
  obtain ⟨zw,ll,lt⟩ := mem_filter.mp good
  obtain ⟨hz,hw⟩ := mem_product.mp zw
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  exact (v.same_entry hr bound hz hw hx hy ll xy left right).mp lt

theorem same_list (hr : r.IsPath) (bound : ∀ x ∈ Q, x ≤ r.length)
    (cover : ∀ x ∈ Q, rep x ∈ A) (same : u.signature A = v.signature A)
    {keep : V → Bool} (hk : ∀ x, keep x = true ↔ x ∈ Q.image r.getVert) :
    u.p.support.filter keep = v.p.support.filter keep := by
  apply filter_eq hr u.simple v.simple bound hk u.all v.all
  intro x hx y hy xy
  exact ⟨u.transfer v hr bound cover same hx hy xy,v.transfer u hr bound cover same.symm hx hy xy⟩

end ReplayOrder.Sample

open ReplayOrder

/-- A uniform set of all possible filtered initial orders. There is
one linear factor for the moving cut and a fixed factor depending only
on the number of stationary cuts. Even the endpoints of the fixed cuts
can be queried. -/
theorem filtered_orders (hr : r.IsPath) (Q D A : Finset ℕ)
    (bound : ∀ x ∈ Q, x ≤ r.length) (rep : ℕ → ℕ) (cover : ∀ x ∈ Q, rep x ∈ A)
    (keep : V → Bool) (hk : ∀ v, keep v = true ↔ v ∈ Q.image r.getVert) :
    ∃ U : Finset (List V), U.card ≤ (A.card+1)*orderCost D.card ∧
      ∀ {a b : V} (p : G.Walk a b), p.IsPath → (∀ x ∈ Q, r.getVert x ∈ p.support) →
        ∀ i : ℕ, (∀ x ∈ Q, x < i ↔ rep x < i) →
        (∀ x ∈ Q, ∀ y ∈ Q, x < y → (x < i ↔ y < i) →
          (∀ j ∈ D, j < x ∨ y < j) → Restore.Intact r p x y) →
        p.support.filter keep ∈ U := by
  classical
  let word (w : Signature A.card D.card) : List V :=
    if h : ∃ u : Sample r Q D rep, u.signature A = w then
      (Classical.choose h).p.support.filter keep
    else []
  refine ⟨univ.image word,?_,?_⟩
  · exact card_image_le.trans ((card_univ.trans (card_signature _ _)).le)
  · intro a b p hp all i atRep intact
    let u : Sample r Q D rep := ⟨a,b,p,hp,all,i,atRep,intact⟩
    have ok : ∃ v : Sample r Q D rep, v.signature A = u.signature A := ⟨u,rfl⟩
    refine mem_image.mpr ⟨u.signature A,mem_univ _,?_⟩
    unfold word
    rw [dite_eq_left ok]
    exact (Classical.choose ok).same_list u hr bound cover (Classical.choose_spec ok) hk

end LargeTransversals.Upper.Search.LevelPick

end
