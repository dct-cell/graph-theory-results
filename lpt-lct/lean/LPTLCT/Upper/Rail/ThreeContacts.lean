module

public import LPTLCT.Upper.Rail.ManyContacts
public import LPTLCT.Upper.Rail.Intervals

@[expose] public section

/-!
# Jumping over disjoint intervals

Between the two ends of one jump the preceding token set consists of
complete pairs and just the first end of that jump. This gives both
connectivity and a precise description of the gap vacated by the jump.
Outside every closed jump interval only complete pairs have been passed.
-/

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph

namespace Attach

variable {I : Type} [DecidableEq I] {S : Finset I} {z : I × Fin 2 → ℕ}
  {i : I} {k : ℕ}

/-- The two positions of each jump form a closed interval, disjoint
from the other such intervals. -/
structure Intervals (S : Finset I) (z : I × Fin 2 → ℕ) : Prop where
  strict : ∀ i ∈ S, z (i,0) < z (i,1)
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    z (i,1) < z (j,0) ∨ z (j,1) < z (i,0)

namespace Intervals

variable (d : Intervals S z)
include d

omit [DecidableEq I] in
theorem bounds (hi : i ∈ S) (a : Fin 2) :
    z (i,0) ≤ z (i,a) ∧ z (i,a) ≤ z (i,1) := by
  have h := d.strict i hi
  fin_cases a
  · exact ⟨le_rfl,h.le⟩
  · exact ⟨h.le,le_rfl⟩

theorem crossing (hi : i ∈ S) (lo : z (i,0) < k) (hi' : k ≤ z (i,1)) :
    let L := S.filter fun j => z (j,1) < k
    before (tokens S) z k = insert (i,0) (tokens L) ∧ (i,0) ∉ tokens L := by
  dsimp only
  refine ⟨?_, by simp [hi'.not_gt]⟩
  ext ⟨j,a⟩
  by_cases eq : j = i
  · subst j
    fin_cases a <;> simp [hi, lo, hi'.not_gt]
  · by_cases hj : j ∈ S
    · have iff : z (j,a) < k ↔ z (j,1) < k := by
        have b := d.bounds hj a
        rcases d.apart j hj i hi eq with left | right <;> omega
      simp [hj, eq, iff]
    · simp [hj, eq]

theorem weave : Weave S z := by
  intro c b test i hi
  let k := z (i,1)
  have init : First (tokens S) z (before (tokens S) z k) := by
    refine ⟨filter_subset _ _, ?_⟩
    intro u hu v hv out
    have le : k ≤ z v := le_of_not_gt fun lt => out (mem_before.mpr ⟨hv,lt⟩)
    exact (mem_before.mp hu).2.trans_le le
  obtain ⟨eq, fresh⟩ := d.crossing hi (d.strict i hi) le_rfl
  have odd : (before (tokens S) z k).card % 2 = 1 := by
    rw [eq, card_insert_of_notMem fresh, card_tokens]
    omega
  have parity := test _ init odd
  rw [eq, count_insert fresh, count_tokens] at parity
  dsimp only at parity
  apply bit_equal.mp
  have := bit_mod (c i)
  omega

omit [DecidableEq I] in
theorem outside (free : ∀ j ∈ S, k < z (j,0) ∨ z (j,1) < k) :
    (before (tokens S) z k).card % 2 = 0 := by
  have eq : before (tokens S) z k = tokens (S.filter fun j => z (j,1) < k) := by
    ext ⟨j,a⟩
    by_cases hj : j ∈ S
    · have iff : z (j,a) < k ↔ z (j,1) < k := by
        have := d.bounds hj a
        rcases free j hj with left | right <;> omega
      simp [hj, iff]
    · simp [hj]
  rw [eq, card_tokens]
  omega

theorem gap (hi : i ∈ S) (lo : z (i,0) < k) (top : k < z (i,1)) :
    (before (tokens S) z k).card % 2 ≠ 0 ∧
    ∀ j ∈ S, ∀ a, z (j,a) ≠ k := by
  constructor
  · obtain ⟨eq, fresh⟩ := d.crossing hi lo top.le
    rw [eq, card_insert_of_notMem fresh, card_tokens]
    omega
  · intro j hj a eq
    by_cases e : j = i
    · subst j
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one] at eq <;> omega
    · have := d.bounds hj a
      rcases d.apart j hj i hi e with left | right <;> omega

end Intervals
end Attach

/-- Apply the disjoint jumps. Each reserved third contact remains on the
new rail, while every open interval passed over by a jump is completely
free for use by the next detours. -/
theorem jump_gaps {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {x y : V} {P : G.Walk x y} {w t B : ℕ}
    (hp : P.IsPath) (D : Detours P I 3 w)
    (r : Sparse.Gaps (fun i a => D.pos (i,a)) t B) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ P.support.toFinset ∪ r.J.biUnion D.outer ∧
      w*r.J.card ≤ Q.length ∧ (∀ g ∈ r.L, ∀ i ∈ g, D.contact i (r.pick i 2) ∈ Q.support) ∧
      (∀ j ∈ r.J, ∀ k, r.a j < k → k < r.b j → P.getVert k ∉ Q.support) := by
  let choice := fun i (a : Fin 2) => r.pick i a.castSucc
  let z := fun x : I × Fin 2 => D.pos (x.1, choice x.1 x.2)
  have inj (i : I) (_ : i ∈ r.J) : Function.Injective (choice i) :=
    fun _ _ eq => Fin.ext (congrArg (fun v : Fin 3 => v.val) ((r.pick i).injective eq))
  have intervals : Attach.Intervals r.J z := ⟨r.strict, r.apart⟩
  obtain ⟨q, simple, sub, long, kept⟩ :=
    choose_positions hp D r.J choice inj intervals.weave
  refine ⟨q, simple, sub, long, ?_, ?_⟩
  · intro g hg i hi
    apply (kept _ (D.onPath i (r.pick i 2))).mpr
    exact Or.inl (intervals.outside (r.outside g hg i hi))
  · intro j hj k lo top hit
    have le : k ≤ P.length := by
      have h := List.idxOf_lt_length_of_mem (D.onPath j (r.pick j 1))
      rw [Walk.length_support] at h
      exact top.le.trans (Nat.le_of_lt_succ h)
    have prior := (kept _ (P.getVert_mem_support k)).mp hit
    rw [path_idx_get hp le] at prior
    obtain ⟨odd, miss⟩ := intervals.gap hj lo top
    obtain ⟨i,hi,a,eq⟩ := prior.resolve_left odd
    apply miss i hi a
    change P.support.idxOf (D.contact i (choice i a)) = k
    rw [eq, path_idx_get hp le]

end LargeTransversals.Upper.Rail
