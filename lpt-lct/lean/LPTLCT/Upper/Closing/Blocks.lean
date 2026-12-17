module

public import LPTLCT.Upper.Physical.ShortRows
public import LPTLCT.Upper.Physical.Collect

/-! # Three contacts in one row -/

@[expose] public section
noncomputable section
namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Y Z P J : Finset V} {m s L b T r0 Δ σ r : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

namespace Receivers

/-- A triple spends a few rows and ordinary columns. Each pair of gates
has a path whose internal vertices lie in this private region. -/
structure Tripod (X : Receivers C H r0 Δ) (Z P : Finset V) (r : ℕ) where
  rows : Finset (Fin m)
  cols : Finset V
  row_sub : rows ⊆ Table.rows X.E
  col_sub : cols ⊆ Table.gates X.E
  few_rows : rows.card ≤ 3
  few_cols : cols.card ≤ 1
  gate : Fin 3 → V
  inj : Function.Injective gate
  route : ∀ a b, a ≠ b →
    ∃ q : G.Walk (gate a) (gate b), q.IsPath ∧ r ≤ q.length ∧
      q.support.toFinset ⊆ insert (gate a) (insert (gate b)
        ((cols ∪ rows.biUnion (body R)) \ (Z ∪ P)))

variable {X : Receivers C H r0 Δ}

def Tripod.Fits (a : X.Tripod Z P r) (S : Finset (Fin m)) (U Y : Finset V) : Prop :=
  a.rows ⊆ S ∧ (∀ i, a.gate i ∈ U) ∧ Disjoint a.cols Y

/-- A run of 2r+1 ordered marks contains three at spacing at least r.
We number runs separately in each row. -/
def blocks (X : Receivers C H r0 Δ) (S : Finset (Fin m)) (U : Finset V) (r : ℕ) :=
  S.biUnion fun i => (range ((X.marks U i).card / (2*r+1))).image (Prod.mk i)

theorem blocks_card (X : Receivers C H r0 Δ) (S : Finset (Fin m)) (U : Finset V) (r : ℕ) :
    (X.blocks S U r).card = ∑ i ∈ S, (X.marks U i).card / (2*r+1) := by
  rw [blocks,card_biUnion]
  · refine sum_congr rfl (fun i _ => ?_)
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),card_range]
  intro i _ j _ ne
  exact disjoint_left.mpr fun z hi hj => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj eq).1.symm

namespace Run

variable {S : Finset (Fin m)} (t : ↥(X.blocks S U r))

abbrev row := t.val.1
abbrev idx (a : Fin 3) := t.val.2 * (2*r+1) + a.val * r

lemma spec : row t ∈ S ∧ t.val.2 < (X.marks U (row t)).card / (2*r+1) := by
  rcases t with ⟨⟨i,j⟩,h⟩
  simpa [row,blocks] using h

lemma top (a : Fin 3) : idx t a < (t.val.2+1) * (2*r+1) := by
  have := Nat.mul_le_mul_right r (show a.val ≤ 2 by omega)
  rw [Nat.succ_mul]
  unfold idx
  omega

lemma valid (a : Fin 3) : idx t a < (X.ordered U (row t)).length := by
  rw [X.ordered_len]
  exact lt_of_lt_of_le (top t a)
    ((Nat.mul_le_mul_right _ (spec t).2).trans (Nat.div_mul_le_self _ _))

def gate (a : Fin 3) := (X.ordered U (row t))[idx t a]'(valid t a)

lemma hit (a : Fin 3) : gate t a ∈ U ∧ (row t, gate t a) ∈ X.E := by
  rw [← X.mem_marks, ← X.ordered_set]
  exact List.mem_toFinset.mpr (List.getElem_mem (valid t a))

omit [DecidableEq V] [Fintype V] in
private lemma spaced {l : List V} (p : V → ℕ) (h : l.Pairwise (fun x y => p x < p y))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (le : i ≤ j) :
    p l[i] + (j-i) ≤ p l[j] := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    have hj' : j < l.length := by omega
    have := List.pairwise_iff_getElem.mp h j (j+1) hj' hj (by omega)
    specialize ih hj'
    omega

lemma gap (a b : Fin 3) (ne : a ≠ b) :
    r ≤ Nat.dist (X.pos (row t) (gate t a)) (X.pos (row t) (gate t b)) := by
  suffices aux : ∀ x y : Fin 3, x < y →
      X.pos (row t) (gate t x) + r ≤ X.pos (row t) (gate t y) by
    unfold Nat.dist
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := aux a b lt
      omega
    · have := aux b a lt
      omega
  intro x y xy
  have d := Nat.mul_le_mul_right r (show x.val+1 ≤ y.val from xy)
  rw [Nat.succ_mul] at d
  have le : idx t x + r ≤ idx t y := by unfold idx; omega
  have := spaced _ (X.ordered_lt U (row t)) (valid t x) (valid t y) (by omega)
  unfold gate
  omega

lemma injective (hr : 0 < r) : Function.Injective (gate t) := by
  intro i j eq
  by_contra ne
  have := gap t i j ne
  rw [eq,Nat.dist_self] at this
  omega

variable (u : ↥(X.blocks S U r))

private lemma before (hi : row t = row u) (hj : t.val.2 < u.val.2) (a b : Fin 3) :
    X.pos (row t) (gate t a) < X.pos (row u) (gate u b) := by
  have less : idx t a < idx u b := (top t a).trans_le
    ((Nat.mul_le_mul_right (2*r+1) hj).trans (Nat.le_add_right _ _))
  have ht := valid t a
  unfold gate
  rw [hi] at ht
  simpa only [hi] using
    (List.pairwise_iff_getElem.mp (X.ordered_lt U (row u)) _ _ ht (valid u b) less)

private lemma earlier (hi : row t = row u) (hj : t.val.2 < u.val.2) (a b c d : Fin 3) :
    Disjoint (X.span (row t) (gate t a) (gate t b)) (X.span (row u) (gate u c) (gate u d)) := by
  have cmp := before t u hi hj
  have l := max_lt (lt_min (cmp a c) (cmp a d)) (lt_min (cmp b c) (cmp b d))
  rw [hi] at l ⊢
  exact walkSpan_disjoint (R.row (row u)).simple _ l
    (max_le (X.pos_le (hit u c).2) (X.pos_le (hit u d).2))

lemma disjoint (ne : t ≠ u) (a b c d : Fin 3) :
    Disjoint (X.span (row t) (gate t a) (gate t b)) (X.span (row u) (gate u c) (gate u d)) := by
  by_cases eq : row t = row u
  · rcases lt_trichotomy t.val.2 u.val.2 with h|h|h
    · exact earlier t u eq h a b c d
    · exact (ne (Subtype.ext (Prod.ext eq h))).elim
    · exact (earlier u t eq.symm h c d a b).symm
  exact Disjoint.mono (X.span_subset ..) (X.span_subset ..) (R.starts eq)

variable (cov : X.Cover W W Z P J σ)

include cov in
lemma obstacle (hr : 0 < r)
    (none : ¬ ∃ a : X.Tripod Z P r, a.Fits S U Y) :
    ∃ a b : Fin 3, a ≠ b ∧
      ¬Disjoint (X.joinSpoke (hit t a).2 (hit t b).2).support.toFinset P := by
  by_contra! clean
  apply none
  let i := row t
  have active := X.rowOf (hit t 0).2
  have hz : Disjoint (body R i) Z := cov.rows _ active
  refine ⟨⟨{i},∅,singleton_subset_iff.mpr active,empty_subset _,
    by simp,by simp,gate t,injective t hr,?_⟩,singleton_subset_iff.mpr (spec t).1,
    fun a => (hit t a).1,disjoint_empty_left _⟩
  intro a b ne
  let e := (hit t a).2
  let f := (hit t b).2
  refine ⟨X.joinSpoke e f,X.joinSpoke_path e f (fun h => ne (injective t hr h)),?_,?_⟩
  · rw [X.joinSpoke_length]
    have := gap t a b ne
    omega
  intro v hv
  rcases mem_insert.mp (X.joinSpoke_body e f hv) with h|h
  · exact mem_insert.mpr (Or.inl h)
  rcases mem_insert.mp h with h|h
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h))
  have off := disjoint_left.mp hz h
  have away := disjoint_left.mp (clean a b ne) hv
  exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
    ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,mem_singleton_self _,h⟩),
      fun he => (mem_union.mp he).elim off away⟩))

end Run

/-- If no one-row triple is available, every complete block pays for a
different encounter with P. Only the endpoints may be reused. -/
theorem Cover.few_blocks (cov : X.Cover W W Z P J σ) {S : Finset (Fin m)}
    (sub : U ⊆ W) (hr : 0 < r) (none : ¬ ∃ a : X.Tripod Z P r, a.Fits S U Y) :
    (X.blocks S U r).card ≤ dirt P.card (circumference G J) := by
  choose a b diff bad using fun t : ↥(X.blocks S U r) => Run.obstacle t cov hr none
  let q (t : ↥(X.blocks S U r)) : Pollution.Job G P Z W :=
    let x := Run.hit t (a t)
    let y := Run.hit t (b t)
    have ne := (Run.injective t hr).ne (diff t)
    ⟨_,_,sub x.1,sub y.1,ne,X.joinSpoke x.2 y.2,X.joinSpoke_ext cov x.2 y.2 ne,bad t⟩
  have off (t : ↥(X.blocks S U r)) :
      (q t).p.support.toFinset \ Z ⊆ X.channel (Run.hit t (a t)).2 (Run.hit t (b t)).2 :=
    X.channel_sub _ _ (cov.inside_sample (sub (Run.hit t (a t)).1))
      (cov.inside_sample (sub (Run.hit t (b t)).1))
  have apart : Pairwise (fun i j => Disjoint ((q i).p.support.toFinset \ Z)
      ((q j).p.support.toFinset \ Z)) := fun i j ne =>
    Disjoint.mono (off i) (off j)
      (X.channel_disjoint _ _ _ _ (Run.disjoint i j ne _ _ _ _))
  have cnt := pollution_clipped cov.member cov.block cov.inside_sample cov.away cov.long
    cov.tail cov.inside cov.separate q apart
  rw [Fintype.card_coe] at cnt
  have dim : 0 < circumference G J := by have := cov.long; omega
  apply (Nat.le_div_iff_mul_le dim).mpr
  rwa [mul_comm]


end Receivers
end LargeTransversals.Upper.Physical
end
