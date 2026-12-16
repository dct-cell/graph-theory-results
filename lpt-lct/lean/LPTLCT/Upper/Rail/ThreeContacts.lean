module

public import LPTLCT.Upper.Rail.ManyContacts
public import LPTLCT.Upper.Rail.Batching

@[expose] public section

section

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

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-!
## End-to-end replacement with three contacts

Use the first split of each triple. A collection of disjoint jumps
either already visits enough detours or vacates enough intervals for
the many-contact case. The estimates keep the original ambient scale.
-/

private theorem combine_bounds {a K ε δ : ℝ} (ha : 0 < a) (small : a ≤ 1)
    (hK : 0 < K) (hd : 0 < δ) {m N w t L B j l r : ℕ}
    (hN : 1 ≤ N) (ht : 2 ≤ t) (hL : 2 ≤ L)
    (loss : ((2*B*L*t^5 : ℕ) : ℝ) * (N : ℝ)^δ ≤ K * (N : ℝ)^ε)
    (mass : m ≤ 2*B*t*(j+l)) (jumps : w*j ≤ r)
    (batches : a*w*l ≤ ((L*t^4 : ℕ) : ℝ)*(N : ℝ)^δ*r) :
    a/(2*K)*w*m ≤ (N : ℝ)^ε*r := by
  let T := ((L*t^4 : ℕ) : ℝ)*(N : ℝ)^δ
  have big : 1 ≤ T := by
    have h₁ : (1 : ℝ) ≤ ((L*t^4 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Nat.zero_lt_of_lt hL; positivity : 0 < L*t^4)
    exact one_le_mul_of_one_le_of_one_le h₁
      (Real.one_le_rpow (by exact_mod_cast hN) hd.le)
  have easy : a*w*j ≤ T*r := by
    rw [mul_assoc]
    apply mul_le_mul (small.trans big) _ (by positivity) (by linarith)
    exact_mod_cast jumps
  have est : a*w*m ≤ 2*K*((N : ℝ)^ε*r) := by
    calc
      _ ≤ a*w*((2*B*t*(j+l) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mass) (by positivity)
      _ = ((2*B*t : ℕ) : ℝ) * (a*w*j + a*w*l) := by
        simp only [Nat.cast_mul,Nat.cast_add]
        ring
      _ ≤ ((2*B*t : ℕ) : ℝ) * (T*r + T*r) :=
        mul_le_mul_of_nonneg_left (add_le_add easy batches) (by positivity)
      _ = 2 * (((2*B*L*t^5 : ℕ) : ℝ)*(N : ℝ)^δ) * r := by
        unfold T
        push_cast
        ring
      _ ≤ 2 * (K*(N : ℝ)^ε) * r := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (est.trans_eq (mul_comm (2*K) _))

private theorem batch_card {I : Type} [Fintype I] [DecidableEq I]
    {z : I → Fin 3 → ℕ} {t B : ℕ} (r : Sparse.Gaps z t B) (ht : 2 ≤ t) :
    Fintype.card r.L ≤ Fintype.card I := by
  rw [Fintype.card_coe]
  calc
    _ = ∑ _ ∈ r.L, 1 := by simp
    _ ≤ ∑ g ∈ r.L, g.card := sum_le_sum fun g hg => by rw [(r.groups g hg).1];omega
    _ = (r.L.biUnion id).card := by rw [card_biUnion r.disjoint];rfl
    _ ≤ _ := card_le_univ _

/-- Given three contacts on one rail per detour, with arbitrary routes
between two of the three inside each private support, the rail can be
replaced between its prescribed endpoints with power loss as small as
desired. -/
theorem three (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ Three ε c := by
  obtain ⟨δ,K,hδ,hK,hlevels⟩ := levels ε hε
  obtain ⟨a,ha,small,power⟩ := chains δ hδ
  refine ⟨a/(2*K),by positivity,?_⟩
  intro V I _ _ _ _ G x y N w P hp size D
  rcases Nat.eq_zero_or_pos N with zero|hN
  · have empty : Fintype.card I = 0 := by omega
    exact ⟨P,hp,subset_union_left,by rw [empty];simp;positivity⟩
  obtain ⟨t,L,B,ht,hL,hB,large,manySize,threeSize,loss⟩ := hlevels _ hN
  obtain ⟨r⟩ := Sparse.gaps (fun i j => D.pos (i,j)) D.pos_injective ht hB
    ((Nat.mul_le_mul_right 3 size).trans threeSize)
  obtain ⟨Q,hq,sub,jump,keep,skip⟩ := jump_gaps hp D r
  obtain ⟨E,incl⟩ := batches_detours hp D r sub keep skip
  obtain ⟨U,hu,inside,bound⟩ := many power ha ((batch_card r ht).trans size)
    hL ht manySize large hq E
  rw [Fintype.card_coe] at bound
  rcases le_total Q.length U.length with le|le
  · exact ⟨U,hu,inside.trans incl,combine_bounds ha small hK hδ hN ht hL loss
      r.count (jump.trans le) bound⟩
  have top : Q.support.toFinset ⊆ D.allowed := by
    apply sub.trans
    apply union_subset_union Subset.rfl
    intro v hv
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  exact ⟨Q,hq,top,combine_bounds ha small hK hδ hN ht hL loss r.count jump
    (bound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by positivity)))⟩

end LargeTransversals.Upper.Rail

end
