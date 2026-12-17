module

public import LPTLCT.Upper.Search.RestoreGap
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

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
