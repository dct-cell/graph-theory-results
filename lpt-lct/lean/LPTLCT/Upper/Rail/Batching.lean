module

public import LPTLCT.Upper.Rail.Intervals
public import LPTLCT.Upper.Basic

@[expose] public section

section

/-!
# Supports of the grouped detours

Each batch uses the part of the old rail between its first and last
representatives, together with the old detours in that batch. These sets
are pairwise disjoint. The whole intervening rail interval was vacated
by a jump, so none of the sets meets the new rail.
-/

namespace LargeTransversals.Upper.Rail.Batch

open Finset Sparse
open scoped Classical
noncomputable section

variable {V I : Type} [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {x y : V} {w t B : ℕ} {P Q : G.Walk x y}
    (D : Detours P I 3 w) (r : Gaps (fun i a => D.pos (i, a)) t B)

/-- The representative in the old interval, and the contact left on the
new rail. -/
abbrev anchor (i : I) := D.contact i (r.pick i 0)
abbrev mark (i : I) := D.contact i (r.pick i 2)

/-- Closed interval from the first representative to the last one.
For an empty group this formula gives the empty interval. -/
def span (g : r.L) : Finset V :=
  P.support.toFinset.filter fun v =>
    ∃ i ∈ g.val, ∃ j ∈ g.val, r.a i ≤ P.support.idxOf v ∧ P.support.idxOf v ≤ r.a j

def outer (g : r.L) : Finset V := span D r g ∪ g.val.biUnion D.outer

theorem span_sub (g : r.L) : span D r g ⊆ P.support.toFinset :=
  filter_subset _ _

theorem anchor_mem {g : r.L} {i : I} (hi : i ∈ g.val) : anchor D r i ∈ span D r g :=
  mem_filter.mpr ⟨List.mem_toFinset.mpr (D.onPath _ _), i, hi, i, hi, le_rfl, le_rfl⟩

theorem span_clear
    (skip : ∀ j ∈ r.J, ∀ k, r.a j < k → k < r.b j → P.getVert k ∉ Q.support)
    (g : r.L) : Disjoint (span D r g) Q.support.toFinset := by
  obtain ⟨j, hj, openGap⟩ := r.inside g.val g.property
  apply disjoint_left.mpr
  intro v hv hq
  obtain ⟨hP, i, hi, i', hi', lo, up⟩ := mem_filter.mp hv
  have h := skip j hj (P.support.idxOf v) ((openGap i hi).1.trans_le lo)
    (up.trans_lt (openGap i' hi').2)
  rw [P.getVert_support_idxOf (List.mem_toFinset.mp hP)] at h
  exact h (List.mem_toFinset.mp hq)

theorem span_apart {g e : r.L} (h : g ≠ e) : Disjoint (span D r g) (span D r e) := by
  have ne : g.val ≠ e.val := fun eq => h (Subtype.ext eq)
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨_, i, hi, j, hj, lo, up⟩ := mem_filter.mp hv
  obtain ⟨_, i', hi', j', hj', lo', up'⟩ := mem_filter.mp hw
  rcases r.ordered g.val g.property e.val e.property ne with left | right
  · exact (left j hj i' hi').not_ge (lo'.trans up)
  · exact (right i hi j' hj').not_ge (lo.trans up')

theorem outer_clear (hq : Q.support.toFinset ⊆ P.support.toFinset ∪ r.J.biUnion D.outer)
    (skip : ∀ j ∈ r.J, ∀ k, r.a j < k → k < r.b j → P.getVert k ∉ Q.support)
    (g : r.L) : Disjoint (outer D r g) Q.support.toFinset := by
  apply disjoint_left.mpr
  intro v hv hvq
  rcases mem_union.mp hv with h | h
  · exact disjoint_left.mp (span_clear D r skip g) h hvq
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
  rcases mem_union.mp (hq hvq) with p | p
  · exact disjoint_left.mp (D.off i) hvi p
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp p
  have ne : i ≠ j := fun eq =>
    disjoint_left.mp (r.groups g.val g.property).2 hi (eq.symm ▸ hj)
  exact disjoint_left.mp (D.apart i j ne) hvi hvj

theorem outer_apart (g e : r.L) (h : g ≠ e) : Disjoint (outer D r g) (outer D r e) := by
  have ne : g.val ≠ e.val := fun eq => h (Subtype.ext eq)
  apply disjoint_left.mpr
  intro v hv hw
  rcases mem_union.mp hv with a | a
  · rcases mem_union.mp hw with b | b
    · exact disjoint_left.mp (span_apart D r h) a b
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (D.off j) hj (span_sub D r g a)
  obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp a
  rcases mem_union.mp hw with b | b
  · exact disjoint_left.mp (D.off i) hvi (span_sub D r e b)
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp b
  have hij : i ≠ j := fun eq =>
    disjoint_left.mp (r.disjoint g.property e.property ne) hi (eq.symm ▸ hj)
  exact disjoint_left.mp (D.apart i j hij) hvi hvj

theorem outer_allowed (g : r.L) : outer D r g ⊆ D.allowed := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · exact mem_union_left _ (span_sub D r g h)
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)

end
end LargeTransversals.Upper.Rail.Batch

end

section

/-!
# Routing between two reserved contacts

Travel down the first old detour to its representative, along the
vacated interval between the representatives, and up the second old
detour. Distinct old detours have disjoint supports, including their
contacts, and each meets the middle path only at its intended joint.
-/

namespace LargeTransversals.Upper.Rail.Batch

open Finset Sparse
open SimpleGraph (Walk)

variable {V I : Type} [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {x y : V} {w t B : ℕ} {P : G.Walk x y}
    (D : Detours P I 3 w) (r : Gaps (fun i a => D.pos (i, a)) t B)

private theorem forward_path (hp : P.IsPath) {g : r.L} {i j : I}
    (hi : i ∈ g.val) (hj : j ∈ g.val) (h : r.a i ≤ r.a j) :
    ∃ M : G.Walk (anchor D r i) (anchor D r j), M.IsPath ∧
      M.support.toFinset ⊆ span D r g := by
  have at_pos (u : I) : P.getVert (r.a u) = anchor D r u :=
    P.getVert_support_idxOf (D.onPath _ _)
  have high : r.a j ≤ P.length := by
    have hm := List.idxOf_lt_length_of_mem (D.onPath j (r.pick j 0))
    rw [Walk.length_support] at hm
    exact Nat.le_of_lt_succ hm
  refine ⟨(walkSlice P h).copy (at_pos i) (at_pos j), ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_copy]
    exact (walkSlice_path hp h).support_nodup
  rw [Walk.support_copy, walkSlice_verts P h high]
  intro v hv
  obtain ⟨k, hlo, hup, rfl⟩ := mem_walkSpan.mp hv
  apply mem_filter.mpr
  refine ⟨List.mem_toFinset.mpr (P.getVert_mem_support _), i, hi, j, hj, ?_⟩
  rw [path_idx_get hp (hup.trans high)]
  exact ⟨hlo, hup⟩

private theorem middle_path (hp : P.IsPath) {g : r.L} {i j : I}
    (hi : i ∈ g.val) (hj : j ∈ g.val) :
    ∃ M : G.Walk (anchor D r i) (anchor D r j), M.IsPath ∧
      M.support.toFinset ⊆ span D r g := by
  rcases le_total (r.a i) (r.a j) with le | le
  · exact forward_path D r hp hi hj le
  obtain ⟨M, simple, hm⟩ := forward_path D r hp hj hi le
  exact ⟨M.reverse, simple.reverse, by rwa [vertices_reverse]⟩

/-- All vertices available on one original arm from its reserved contact. -/
private def arm (i : I) : Finset V :=
  insert (mark D r i) (insert (anchor D r i) (D.outer i))

private theorem arm_mem {i : I} {v : V} (h : v ∈ arm D r i) :
    (∃ a, v = D.contact i a) ∨ v ∈ D.outer i := by
  rcases mem_insert.mp h with eq | h
  · exact Or.inl ⟨_, eq⟩
  rcases mem_insert.mp h with eq | h
  · exact Or.inl ⟨_, eq⟩
  exact Or.inr h

private theorem arm_apart {i j : I} (ne : i ≠ j) :
    Disjoint (arm D r i) (arm D r j) := by
  apply disjoint_left.mpr
  intro v hi hj
  rcases arm_mem D r hi with ⟨a, he⟩ | he <;> rcases arm_mem D r hj with ⟨b, hf⟩ | hf
  · exact ne (congrArg Prod.fst (D.inj (a₁ := (i, a)) (a₂ := (j, b)) (he.symm.trans hf)))
  · exact disjoint_left.mp (D.off j) hf (he.symm ▸ List.mem_toFinset.mpr (D.onPath i a))
  · exact disjoint_left.mp (D.off i) he (hf.symm ▸ List.mem_toFinset.mpr (D.onPath j b))
  · exact disjoint_left.mp (D.apart i j ne) he hf

private theorem arm_meets {g : r.L} {i : I} (hi : i ∈ g.val) {v : V}
    (hv : v ∈ arm D r i) (hs : v ∈ span D r g) : v = anchor D r i := by
  rcases mem_insert.mp hv with eq | hv
  · subst v
    obtain ⟨j, hj, gap⟩ := r.inside g.val g.property
    obtain ⟨_, l, hl, u, hu, low, high⟩ := mem_filter.mp hs
    have h₁ : r.a j < r.y i := (gap l hl).1.trans_le low
    have h₂ : r.y i < r.b j := high.trans_lt (gap u hu).2
    exact ((r.outside g.val g.property i hi j hj).elim h₁.asymm h₂.asymm).elim
  rcases mem_insert.mp hv with h | h
  · exact h
  exact (disjoint_left.mp (D.off i) h (span_sub D r g hs)).elim

private theorem arm_sub {g : r.L} {i : I} (hi : i ∈ g.val) {v : V}
    (hv : v ∈ arm D r i) : v = mark D r i ∨ v ∈ outer D r g := by
  rcases mem_insert.mp hv with h | h
  · exact Or.inl h
  right
  rcases mem_insert.mp h with eq | h
  · exact mem_union_left _ (eq.symm ▸ anchor_mem D r hi)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- A connection between two chosen contacts in a single batch. -/
theorem route (hp : P.IsPath) {g : r.L} {i j : I}
    (hi : i ∈ g.val) (hj : j ∈ g.val) (ne : i ≠ j) :
    ∃ T : G.Walk (mark D r i) (mark D r j), T.IsPath ∧ w ≤ T.length ∧
      T.support.toFinset ⊆ insert (mark D r i) (insert (mark D r j) (outer D r g)) := by
  obtain ⟨M, simple, hm⟩ := middle_path D r hp hi hj
  have branch (l : I) : ∃ A : G.Walk (mark D r l) (anchor D r l),
      A.IsPath ∧ w ≤ A.length ∧ A.support.toFinset ⊆ arm D r l :=
    D.route l _ _ ((r.pick l).injective.ne (by decide : (2 : Fin 3) ≠ 0))
  obtain ⟨A, ha, len, suba⟩ := branch i
  obtain ⟨B', hb, _, subb⟩ := branch j
  have subr : B'.reverse.support.toFinset ⊆ arm D r j := by rwa [vertices_reverse]
  have left : (A.append M).IsPath := join_path ha simple fun _ va vm =>
    arm_meets D r hi (suba (List.mem_toFinset.mpr va)) (hm (List.mem_toFinset.mpr vm))
  refine ⟨(A.append M).append B'.reverse, ?_, ?_, ?_⟩
  · apply join_path left hb.reverse
    intro v vl vr
    have hv := subr (List.mem_toFinset.mpr vr)
    rcases (Walk.mem_support_append_iff _ _).mp vl with va | vm
    · exact (disjoint_left.mp (arm_apart D r ne) (suba (List.mem_toFinset.mpr va)) hv).elim
    exact arm_meets D r hj hv (hm (List.mem_toFinset.mpr vm))
  · rw [Walk.length_append, Walk.length_append]
    omega
  · rw [vertices_append, vertices_append]
    intro v hv
    rw [mem_insert, mem_insert]
    rcases mem_union.mp hv with h | h
    · rcases mem_union.mp h with h | h
      · exact (arm_sub D r hi (suba h)).imp_right Or.inr
      · exact Or.inr (Or.inr (mem_union_left _ (hm h)))
    · exact Or.inr (arm_sub D r hj (subr h))

end LargeTransversals.Upper.Rail.Batch

end

section

/-!
# From triples to batches of contacts

A jump vacates a subpath of the original rail. Each full batch along
this subpath gives a new detour with one contact for each of its rows.
All its possible connections use the same private set of vertices.
-/

namespace LargeTransversals.Upper.Rail

open Finset Sparse

/-- Given the path obtained by jumping, convert every full batch to a
detour. The ambient vertex set allowed by the original system still
contains every vertex allowed by the new one. -/
theorem batches_detours {V I : Type} [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {x y : V} {w t B : ℕ} {P Q : G.Walk x y}
    (hp : P.IsPath) (D : Detours P I 3 w)
    (r : Gaps (fun i a => D.pos (i, a)) t B)
    (hq : Q.support.toFinset ⊆ P.support.toFinset ∪ r.J.biUnion D.outer)
    (keep : ∀ g ∈ r.L, ∀ i ∈ g, D.contact i (r.pick i 2) ∈ Q.support)
    (skip : ∀ j ∈ r.J, ∀ k, r.a j < k → k < r.b j → P.getVert k ∉ Q.support) :
    ∃ E : Detours Q r.L t w, E.allowed ⊆ D.allowed := by
  classical
  let e (g : r.L) : Fin t ≃ g.val :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (r.groups _ g.property).1)).symm
  let row (g : r.L) (a : Fin t) := (e g a).val
  have mem (g : r.L) (a : Fin t) : row g a ∈ g.val := (e g a).property
  have inj : Function.Injective (fun v : r.L × Fin t => row v.1 v.2) := by
    rintro ⟨g, a⟩ ⟨h, b⟩ eq
    change row g a = row h b at eq
    have gh : g = h := by
      by_contra ne
      have dis := r.disjoint g.property h.property (fun x => ne (Subtype.ext x))
      exact disjoint_left.mp dis (mem g a) (eq.symm ▸ mem h b)
    subst h
    exact Prod.ext rfl ((e g).injective (Subtype.ext eq))
  let E : Detours Q r.L t w := {
    contact := fun g a => Batch.mark D r (row g a)
    inj := by
      intro u v eq
      apply inj
      exact congrArg Prod.fst (D.inj
        (a₁ := (row u.1 u.2, r.pick (row u.1 u.2) 2))
        (a₂ := (row v.1 v.2, r.pick (row v.1 v.2) 2)) eq)
    onPath := fun g a => keep g.val g.property _ (mem g a)
    outer := Batch.outer D r
    off := Batch.outer_clear D r hq skip
    apart := Batch.outer_apart D r
    route := fun g a b ne => Batch.route D r hp (mem g a) (mem g b)
      (fun eq => ne ((e g).injective (Subtype.ext eq)))
  }
  refine ⟨E, ?_⟩
  intro v hv
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp (hq h) with h | h
    · exact mem_union_left _ h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  obtain ⟨g, _, hg⟩ := mem_biUnion.mp h
  exact Batch.outer_allowed D r g hg

end LargeTransversals.Upper.Rail

end

section

/-!
# Uniform parameters for grouping detours

Use the same small positive power for the width of the batches and for
the two-rail loss. We may take the binary depth to be linear in this
width, since `t ≤ 2^t`. This avoids a separate logarithmic estimate and
works for every positive ambient size.
-/

namespace LargeTransversals.Upper.Rail

open Real

private theorem width_pow {δ : ℝ} {k N t : ℕ}
    (hk : 1 ≤ δ * (k : ℝ)) (hN : 1 ≤ N) (ht : (N : ℝ)^δ ≤ t) :
    N ≤ t^k := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := (zero_le_one.trans h)
  have bound : (N : ℝ) ≤ (t : ℝ)^k := by
    calc
      _ = (N : ℝ)^(1 : ℝ) := (rpow_one _).symm
      _ ≤ (N : ℝ)^(δ * (k : ℝ)) := rpow_le_rpow_of_exponent_le h hk
      _ = ((N : ℝ)^δ)^k := rpow_mul_natCast hp _ _
      _ ≤ _ := pow_le_pow_left₀ (rpow_nonneg hp _) ht k
  exact_mod_cast bound

private theorem binary_depth {N t k : ℕ} (h : N ≤ t^k) :
    N*3 ≤ 2^(2 + k*t) := by
  calc
    _ ≤ 2^2 * t^k := by rw [Nat.mul_comm N 3]; exact Nat.mul_le_mul (by decide) h
    _ ≤ 2^2 * (2^t)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm t k]

private theorem depth_loss {k t L : ℕ} (ht : 2 ≤ t) :
    2 * (2 + k*t) * L * t^5 ≤ (2 * (2+k) * L) * t^6 := by
  have bound : 2 + k*t ≤ (2+k)*t := by rw [Nat.add_mul]; omega
  calc
    _ ≤ 2 * ((2+k)*t) * L * t^5 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound))
    _ = _ := by ring

/-- The combined integer losses and the two-rail power loss together cost
at most `K * N^ε`, where `K` depends only on `ε`. -/
theorem levels (ε : ℝ) (hε : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ Levels ε δ K := by
  let δ := ε / 7
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkp : 0 < k := Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 1 / δ).trans hk)
  have hkδ : 1 ≤ δ * (k : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  let L : ℕ := k + 1
  let A : ℕ := 3^L + 1
  let C : ℝ := (A : ℝ) + 2
  let D : ℕ := 2 * (2 + k) * L
  have hL : 2 ≤ L := by unfold L; omega
  have hA : 2 ≤ A := by
    have h : 0 < (3 : ℕ)^L := by positivity
    unfold A
    omega
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨δ, (D : ℝ) * C^6, hδ, by positivity, ?_⟩
  intro N hN
  let t := A + ⌈(N : ℝ)^δ⌉₊
  have ht : 2 ≤ t := by unfold t; omega
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow := one_le_rpow h1 hδ.le
  have hpos := (zero_le_one.trans hpow)
  have hlow : (N : ℝ)^δ ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  have hhigh : (t : ℝ) ≤ C * (N : ℝ)^δ := by
    unfold t C
    rw [Nat.cast_add]
    linarith [Nat.ceil_lt_add_one hpos, le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) A) hpow]
  have hwidth := width_pow hkδ hN hlow
  refine ⟨t, L, 2+k*t, ht, hL, by omega, ?_, ?_, binary_depth hwidth, ?_⟩
  · unfold t A
    omega
  · rw [show L = k+1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ hwidth
  have hcost : ((2*(2+k*t)*L*t^5 : ℕ) : ℝ) ≤ (D : ℝ) * (t : ℝ)^6 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (depth_loss ht)
  have hp : ((N : ℝ)^δ)^6 * (N : ℝ)^δ = (N : ℝ)^ε := by
    rw [← pow_succ, ← rpow_mul_natCast (zero_le_one.trans h1)]
    congr 1
    norm_num [δ]
  calc
    _ ≤ ((D : ℝ) * (t : ℝ)^6) * (N : ℝ)^δ := mul_le_mul_of_nonneg_right hcost hpos
    _ ≤ ((D : ℝ) * (C * (N : ℝ)^δ)^6) * (N : ℝ)^δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hhigh 6) (Nat.cast_nonneg _)) hpos
    _ = (D : ℝ) * C^6 * (((N : ℝ)^δ)^6 * (N : ℝ)^δ) := by ring
    _ = _ := by rw [hp]

end LargeTransversals.Upper.Rail

end
