module

public import LPTLCT.Upper.Physical.SparseCuts

@[expose] public section

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Quantitative obstruction bound

A dense obstruction at a meeting is paid for by a dyadic budget.
At all other meetings we bound the fraction of affected rays directly.
The same estimates apply simultaneously to every physical vertex.
-/

noncomputable section

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J] [Fintype J]
    {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r D A L : ℕ}
    {P : Finset (Finset (Occurrence J Y V))}

namespace Packing

variable (p : Packing (allRays labels rays) D A L P)
    (data : Rays labels line rays w g r)

include p data

theorem source_exposure (x : J) (z : V) (ray : A ≤ r) (size : g = 1 ∨ A ≤ g) :
    (A : ℝ) * (∑ B ∈ P,
      ((B.filter fun e => e.1 = x ∧ departure line g z e).card : ℝ)) ≤ 2 * ((g : ℝ) * r) := by
  rw [p.tally]
  exact_mod_cast data.departures p.cover x z ray size

theorem one_batch (x : J) (z : V) (pos : 0 < D) (tall : A ≤ D)
    (B : Finset (Occurrence J Y V)) (hb : B ∈ P) :
    (A : ℝ) * ((owned B x).card * ((B.filter (arrival line z)).card : ℝ) / B.card) ≤
      2 * ((owned B x).card : ℝ) +
        if B.card ≤ A * (hits B z).card then (A : ℝ) * g else 0 := by
  have size := p.large _ hb
  have hd : 0 < (B.card : ℝ) := by exact_mod_cast pos.trans_le size
  by_cases h : B.card ≤ A * (hits B z).card
  · rw [ite_eq_left h]
    have cap : ((B.filter (arrival line z)).card : ℝ) ≤ B.card := by
      exact_mod_cast card_filter_le B (arrival line z)
    have own : ((owned B x).card : ℝ) ≤ g := by
      exact_mod_cast data.batch_left (p.sub B hb) (p.common B hb) x
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply (div_le_iff₀ hd).mpr
    exact mul_le_mul own cap (by positivity) (by positivity)
  · rw [ite_eq_right h,add_zero,← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    have arrivals := data.arrivals (p.sub B hb) (p.common B hb) z
    have hh : (A : ℝ) * (B.filter (arrival line z)).card ≤ 2 * B.card := by
      have s := Nat.mul_le_mul_left A arrivals
      rw [mul_add,mul_one] at s
      exact_mod_cast (show A * (B.filter (arrival line z)).card ≤ 2 * B.card by omega)
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (owned B x).card)]

theorem target_exposure (x : J) (z : V) (pos : 0 < D) (tall : A ≤ D)
    (bound : (L+1) * (2*A) * A ≤ r) :
    (A : ℝ) * (∑ B ∈ P, ((owned B x).card : ℝ) * (B.filter (arrival line z)).card / B.card)
      ≤ 3 * ((g : ℝ) * r) := by
  rw [mul_sum]
  apply le_trans (sum_le_sum (p.one_batch data x z pos tall))
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul]
  have count := (p.rare z).trans (budget_cap _ _ _)
  have slack : ((exceptional A P z).card : ℝ) * A ≤ r := by
    exact_mod_cast (Nat.mul_le_mul_right A count).trans bound
  have lt := mul_le_mul_of_nonneg_left slack (Nat.cast_nonneg (α := ℝ) g)
  unfold exceptional at lt
  linarith [p.assigned_cap data x]

theorem point_loss (x : J) (z : V) (pos : 0 < D) (tall : A ≤ D)
    (ray : A ≤ r) (size : g = 1 ∨ A ≤ g) (bound : (L+1) * (2*A) * A ≤ r)
    (ample : 40 * L^6 ≤ A) :
    8 * (L : ℝ)^6 * exposure P line g x z ≤ (g : ℝ) * r := by
  have h : 40 * (L : ℝ)^6 ≤ A := by exact_mod_cast ample
  have c := mul_le_mul_of_nonneg_right h (exposure_nonneg P line g x z)
  have d := mul_le_mul_of_nonneg_left (exposure_split P line g x z) (Nat.cast_nonneg (α := ℝ) A)
  linarith [p.source_exposure data x z ray size,p.target_exposure data x z pos tall bound]

end Packing

/-- All asymptotic requirements in this step are explicit integers. -/
structure Limits (g r D L : ℕ) : Prop where
  log : 256 ≤ L
  group : g = 1 ∨ L^32 ≤ g
  ray : L^32 ≤ r
  batch : L^32 * g ≤ D

namespace Limits

variable (s : Limits g r D L)

include s

theorem Lpos : 0 < L := by have := s.log; omega

theorem gpos : 0 < g := s.group.elim (fun h => by omega) fun h =>
  (pow_pos s.Lpos _).trans_le h

theorem rpos : 0 < r := (pow_pos s.Lpos _).trans_le s.ray

theorem tall : L^32 ≤ D := (Nat.le_mul_of_pos_right _ s.gpos).trans s.batch

theorem Dpos : 0 < D := (pow_pos s.Lpos _).trans_le s.tall

theorem room : 2 * g ≤ D := by
  have h : 2 ≤ L := by have := s.log; omega
  exact (Nat.mul_le_mul_right g (h.trans (Nat.le_self_pow (by decide : 32 ≠ 0) L))).trans s.batch

theorem group_small : g = 1 ∨ L^8 ≤ g :=
  s.group.imp_right (fun h => (Nat.pow_le_pow_right s.Lpos (by decide : 8 ≤ 32)).trans h)

theorem total : (L+1) * (2*L^8) * L^8 ≤ r := by
  have big := s.log
  calc
    _ ≤ 2 * L * (2*L^8) * L^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = 4 * L^17 := by ring
    _ ≤ L * L^17 := Nat.mul_le_mul_right _ (by omega)
    _ = L^18 := by ring
    _ ≤ L^32 := Nat.pow_le_pow_right s.Lpos (by decide)
    _ ≤ r := s.ray

theorem ample : 40 * L^6 ≤ L^8 := by
  have big := s.log
  calc
    _ ≤ L * L^6 := Nat.mul_le_mul_right _ (by omega)
    _ = L^7 := by ring
    _ ≤ _ := Nat.pow_le_pow_right s.Lpos (by decide)

end Limits

end
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## Encoding all deletions by a finite test family

Two optional points suffice to encode every set of at most two vertices,
including the empty set when there are no physical vertices. At most two
single-point bounds are charged to a test.
-/

noncomputable section

variable {V Y J : Type*} [DecidableEq V]
    {P : Finset (Finset (Occurrence J Y V))}

abbrev Test (V : Type*) := Option V × Option V

def deleted (b : Test V) : Finset V :=
  match b with
  | (none,none) => ∅
  | (some x,none) | (none,some x) => {x}
  | (some x,some y) => {x,y}

theorem test_size (b : Test V) : (deleted b).card ≤ 2 := by
  rcases b with ⟨_ | x,_ | y⟩ <;> simp [deleted]
  exact (card_insert_le _ _).trans (by simp)

theorem test_of_size (Z : Finset V) (h : Z.card ≤ 2) : ∃ b : Test V, deleted b = Z := by
  rcases lt_trichotomy Z.card 1 with zero | one | two
  · exact ⟨(none,none),(card_eq_zero.mp (by omega : Z.card = 0)).symm⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    exact ⟨(some x,none),rfl⟩
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (show Z.card = 2 by omega)
    exact ⟨(some x,some y),rfl⟩

omit [DecidableEq V] in
theorem test_count [Fintype V] :
    Fintype.card (Test V) = (Fintype.card V + 1)^2 := by simp [Test,sq]

def forbidden (line : Y → Finset V) (g : ℕ) (b : Test V) (e : Edge P) : Prop :=
  ∃ z ∈ deleted b, blocked line g z e

instance forbiddenDec (line : Y → Finset V) (g : ℕ) (b : Test V) :
    DecidablePred (forbidden (P := P) line g b) := fun _ => by
  unfold forbidden
  infer_instance

variable [DecidableEq J]

theorem test_total (P : Finset (Finset (Occurrence J Y V))) (line : Y → Finset V) (g : ℕ)
    (X : Finset J) (b : Test V) (x : J) :
    (∑ e ∈ (univ : Finset (Edge P)).filter (fun e =>
      e.src = x ∧ e.dst ∈ X ∧ forbidden line g b e), e.weight) ≤
      ∑ z ∈ deleted b, exposure P line g x z := by
  unfold exposure
  rw [sum_filter,sum_comm (s := deleted b)]
  refine sum_le_sum fun e _ => ?_
  have nn (z : V) (_ : z ∈ deleted b) :
      0 ≤ if e.src = x ∧ blocked line g z e then e.share else 0 := by
    split
    · exact e.share_nonneg
    · exact le_rfl
  split
  next yes =>
    obtain ⟨hz,_,z,mem,block⟩ := yes
    have pick := single_le_sum nn mem
    rw [ite_eq_left (And.intro hz block)] at pick
    exact e.weight_le.trans pick
  next => exact sum_nonneg nn

variable [DecidableEq Y] [Fintype J] {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r D L : ℕ}

theorem Packing.loss (p : Packing (allRays labels rays) D (L^8) L P)
    (data : Rays labels line rays w g r) (s : Limits g r D L)
    (X : Finset J) (b : Test V) (x : J) :
    4 * (L : ℝ)^6 *
      (∑ e ∈ (univ : Finset (Edge P)).filter (fun e =>
        e.src = x ∧ e.dst ∈ X ∧ forbidden line g b e), e.weight) ≤ (g : ℝ) * r := by
  have cap := Nat.pow_le_pow_right s.Lpos (by decide : 8 ≤ 32)
  have sum : 8 * (L : ℝ)^6 * (∑ z ∈ deleted b, exposure P line g x z) ≤
      2 * ((g : ℝ) * r) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ deleted b, (g : ℝ) * r := by
        refine sum_le_sum fun z _ => ?_
        exact p.point_loss data x z s.Dpos (cap.trans s.tall) (cap.trans s.ray)
          s.group_small s.total s.ample
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast test_size b) (by positivity)
  have result := mul_le_mul_of_nonneg_left (test_total P line g X b x)
    (show 0 ≤ 4 * (L : ℝ)^6 by positivity)
  linarith

end
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
## From two directed half-walks to robust passages

Put all the rays of every proposed half-walk into one set. On a pair of
surviving walks the visited groups have identical membership in every cut
uncrossed by an available passage. For singleton groups, the line needed
at an intermediate departure is that of the preceding arrival.
-/

noncomputable section

variable {V Y J : Type*} [DecidableEq V] [DecidableEq Y] [DecidableEq J]
    {labels : J → Finset Y} {line : Y → Finset V}
    {rays : Y → Finset (Finset V)} {w : V → ℕ} {g r D L A : ℕ}
    {P : Finset (Finset (Occurrence J Y V))} {X : Finset J}
    {i j x z : J} {b : Test V}

/-- The half-walks carry a label for each step between two occurrences
of rays at a common meeting. -/
abbrev Plan (P : Finset (Finset (Occurrence J Y V))) (X : Finset J) (line : Y → Finset V)
    (g L : ℕ) (i j : J) :=
  Mix.Connections X (Edge.src (P := P)) Edge.dst Edge.weight (forbidden line g) L i j

namespace Plan

open scoped Classical

variable (c : Plan P X line g L i j)

def pool : Finset (Edge P) :=
  univ.biUnion fun k => (c.left k ++ c.right k).toFinset

def support : Finset (Occurrence J Y V) :=
  c.pool.image Edge.first ∪ c.pool.image Edge.last

theorem support_bound (hL : 256 ≤ L) : c.support.card ≤ L^10 := by
  have edges : c.pool.card ≤ (L+1) * (2 * L^6) := by
    have one (k : Fin (L+1)) (_ : k ∈ (univ : Finset (Fin (L+1)))) :
        (c.left k ++ c.right k).toFinset.card ≤ 2 * L^6 := by
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_append,two_mul]
      exact Nat.add_le_add (c.left_short k) (c.right_short k)
    unfold pool
    refine card_biUnion_le.trans ?_
    simpa only [smul_eq_mul,card_univ,Fintype.card_fin] using sum_le_card_nsmul _ _ _ one
  calc
    _ ≤ (c.pool.image Edge.first).card + (c.pool.image Edge.last).card := card_union_le _ _
    _ ≤ c.pool.card + c.pool.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ 2 * (2 * L * (2 * L^6)) := by
      rw [← two_mul]
      exact Nat.mul_le_mul_left _ (edges.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = 8 * L^7 := by ring
    _ ≤ L * L^7 := Nat.mul_le_mul_right _ (by omega)
    _ = L^8 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

omit [DecidableEq V] [DecidableEq Y] [DecidableEq J] in
theorem follows_head {es : List (Edge P)} (h : Mix.Follows X Edge.src Edge.dst x es z) :
    x ∈ X := by
  cases es with
  | nil => exact h.2
  | cons => exact h.2.1

omit [DecidableEq V] [DecidableEq Y] [DecidableEq J] in
theorem follows_edge {es : List (Edge P)} (h : Mix.Follows X Edge.src Edge.dst x es z)
    (e : Edge P) (he : e ∈ es) : e.src ∈ X ∧ e.dst ∈ X := by
  induction es generalizing x with
  | nil => exact False.elim (List.not_mem_nil he)
  | cons a t ih =>
    obtain ⟨hsrc,hx,rest⟩ := h
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨hsrc.symm ▸ hx,follows_head rest⟩
    · exact ih rest old

omit [DecidableEq Y] in
theorem ends (e : Edge P) (he : e ∈ c.pool) : e.src ∈ X ∧ e.dst ∈ X := by
  obtain ⟨k,_,h⟩ := mem_biUnion.mp he
  obtain ⟨u,_,left,right⟩ := c.meeting k
  exact (List.mem_append.mp (List.mem_toFinset.mp h)).elim
    (follows_edge left e) (follows_edge right e)

theorem covers (e : Edge P) (he : e ∈ c.pool) :
    e.first ∈ c.support ∧ e.last ∈ c.support :=
  ⟨mem_union_left _ (mem_image_of_mem _ he),mem_union_right _ (mem_image_of_mem _ he)⟩

omit [DecidableEq Y] [DecidableEq J] in
theorem safe_test (e : Edge P) (h : ¬forbidden line g b e) :
    Disjoint e.first.2.2 (deleted b) ∧
      (1 < g → Disjoint (line e.first.2.1) (deleted b)) ∧
      Disjoint e.last.2.2 (deleted b) ∧ Disjoint (line e.last.2.1) (deleted b) := by
  exact ⟨disjoint_left.mpr (fun z hz hb => h ⟨z,hb,Or.inl (Or.inl hz)⟩),
    fun hg => disjoint_left.mpr (fun z hz hb => h ⟨z,hb,Or.inl (Or.inr ⟨hg,hz⟩)⟩),
    disjoint_left.mpr (fun z hz hb => h ⟨z,hb,Or.inr (Or.inl hz)⟩),
    disjoint_left.mpr (fun z hz hb => h ⟨z,hb,Or.inr (Or.inr hz)⟩)⟩

variable [Fintype J]
variable (p : Packing (allRays labels rays) D A L P)

include p

theorem valid (e : Occurrence J Y V) (h : e ∈ c.support) :
    Valid labels rays X e := by
  rcases mem_union.mp h with h' | h'
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact ⟨(c.ends a ha).1,mem_allRays.mp (p.sub _ a.mem a.first_mem)⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact ⟨(c.ends a ha).2,mem_allRays.mp (p.sub _ a.mem a.last_mem)⟩

/-- A singleton group away from the two prescribed ends needs its unique
line intact. This is implied by any surviving arrival at the group. -/
def Ready (labels : J → Finset Y) (line : Y → Finset V) (g : ℕ)
    (i j : J) (b : Test V) (x : J) :=
  g ≤ 1 → x ≠ i → x ≠ j → ∀ y ∈ labels x, Disjoint (line y) (deleted b)

theorem transmit (data : Rays labels line rays w g r) (q : J → Prop)
    (fixed : ∀ e ∈ c.support, ∀ f ∈ c.support, ¬Disjoint e.2.2 f.2.2 →
      Safe line g i j (deleted b) e → Safe line g i j (deleted b) f → (q e.1 ↔ q f.1))
    {es : List (Edge P)} (h : Mix.Follows X Edge.src Edge.dst x es z)
    (ready : Ready labels line g i j b x)
    (inc : ∀ e ∈ es, e ∈ c.pool) (clear : ∀ e ∈ es, ¬forbidden line g b e) :
    q x ↔ q z := by
  induction es generalizing x with
  | nil => exact iff_of_eq (congrArg q h.1)
  | cons e t ih =>
    obtain ⟨eq,_,rest⟩ := h
    subst x
    obtain ⟨head,tail⟩ := c.covers e (inc _ List.mem_cons_self)
    obtain ⟨ray1,line1,ray2,line2⟩ := safe_test e (clear _ List.mem_cons_self)
    have lhs : Safe line g i j (deleted b) e.first := by
      refine ⟨ray1,?_⟩
      intro ok
      by_cases many : 1 < g
      · exact line1 many
      obtain ⟨ni,nj⟩ := ok.resolve_left many
      exact ready (le_of_not_gt many) ni nj _ (c.valid p _ head).2.1
    have rhs : Safe line g i j (deleted b) e.last := ⟨ray2,fun _ => line2⟩
    have overlap : ¬ Disjoint e.first.2.2 e.last.2.2 := by
      obtain ⟨u,hu⟩ := p.common _ e.mem
      exact not_disjoint_iff.mpr ⟨u,hu _ e.first_mem,hu _ e.last_mem⟩
    have next : Ready labels line g i j b e.dst := by
      intro single _ _ y hy
      have eq : y = e.last.2.1 := card_le_one.mp ((data.size e.dst).le.trans single)
        _ hy _ (c.valid p _ tail).2.1
      exact eq.symm ▸ line2
    exact (fixed _ head _ tail overlap lhs rhs).trans
      (ih rest next (fun a ha => inc a (List.mem_cons_of_mem _ ha))
        (fun a ha => clear a (List.mem_cons_of_mem _ ha)))

include c in
theorem links (data : Rays labels line rays w g r) (hL : 256 ≤ L) :
    Links labels line rays g X (L^10) i j := by
  refine ⟨c.support,c.support_bound hL,c.valid p,?_⟩
  intro Z small q qi qj
  obtain ⟨b,rfl⟩ := test_of_size Z small
  by_contra no
  have fixed : ∀ e ∈ c.support, ∀ f ∈ c.support, ¬Disjoint e.2.2 f.2.2 →
      Safe line g i j (deleted b) e → Safe line g i j (deleted b) f → (q e.1 ↔ q f.1) := by
    intro e he f hf meet se sf
    constructor
    · intro u
      by_contra v
      exact no ⟨e,he,f,hf,u,v,meet,se,sf⟩
    · intro u
      by_contra v
      exact no ⟨f,hf,e,he,u,v,fun d => meet d.symm,sf,se⟩
  obtain ⟨k,ok⟩ := c.avoids b
  obtain ⟨z,_,left,right⟩ := c.meeting k
  have pool_in (e : Edge P) (he : e ∈ c.left k ++ c.right k) : e ∈ c.pool :=
    mem_biUnion.mpr ⟨k,mem_univ _,List.mem_toFinset.mpr he⟩
  have sl : Ready labels line g i j b i := fun _ ne => (ne rfl).elim
  have sr : Ready labels line g i j b j := fun _ _ ne => (ne rfl).elim
  have l := c.transmit p data q fixed left sl
    (fun e h => pool_in e (List.mem_append.mpr (Or.inl h)))
    (fun e h => ok e (List.mem_append.mpr (Or.inl h)))
  have r := c.transmit p data q fixed right sr
    (fun e h => pool_in e (List.mem_append.mpr (Or.inr h)))
    (fun e h => ok e (List.mem_append.mpr (Or.inr h)))
  exact qj (r.mpr (l.mp qi))

end Plan
end
end LargeTransversals.Upper.Cluster

end

section

namespace LargeTransversals.Upper.Cluster

open Finset

/-!
# Robust clusters of groups of disjoint lines

The input is a set of labelled rays. The proof first assigns rays to
high-multiplicity meetings and splits the weighted passage graph using
sparse cuts. Reversible walks on the surviving parts supply small sets
of passages that continue to connect each prescribed pair after arbitrary
deletion of up to two physical vertices.
-/

variable {V Y J : Type*} [DecidableEq V] [Fintype V]
  [DecidableEq Y] [DecidableEq J] [Fintype J]

/-- A constant fraction of all groups is retained in disjoint parts.
For each pair in a common part, at most `L^10` ray occurrences suffice
for every deletion test simultaneously. -/
theorem parts (labels : J → Finset Y) (line : Y → Finset V)
    (rays : Y → Finset (Finset V)) (w : V → ℕ)
    {g r L D : ℕ} (data : Rays labels line rays w g r)
    (large : 256 ≤ L) (size : Fintype.card J * g * r ≤ 2^L)
    (order : (Fintype.card V + 1)^2 ≤ 2^L)
    (group : g = 1 ∨ L^32 ≤ g) (ray : L^32 ≤ r) (batch : L^32 * g ≤ D)
    (weights : 100 * D * (∑ z, w z) ≤ Fintype.card J * g * r^2) :
    ∃ P : Finset (Finset J), (P : Set (Finset J)).PairwiseDisjoint id ∧
      Fintype.card J ≤ 32 * ∑ X ∈ P, X.card ∧
      ∀ X ∈ P, D ≤ g * L^2 * X.card ∧
        ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Links labels line rays g X (L^10) i j := by
  have lim : Limits g r D L := ⟨large,group,ray,batch⟩
  have pos : 0 < (g : ℝ) * r := by exact_mod_cast Nat.mul_pos lim.gpos lim.rpos
  have groups : Fintype.card J ≤ 2^L :=
    ((Nat.le_mul_of_pos_right (Fintype.card J) lim.gpos).trans
      (Nat.le_mul_of_pos_right _ lim.rpos)).trans size
  obtain ⟨P,p⟩ := pack (allRays labels rays) lim.Dpos (L^8) (data.total_high.trans size)
  have est := p.estimates data lim.Dpos lim.room lim.rpos weights
  obtain ⟨Q,fam,count⟩ := est.parts large groups pos
  refine ⟨Q,fam.disj,count,?_⟩
  intro X hx
  have good := fam.good X hx
  refine ⟨est.part_size lim.Lpos pos good,?_⟩
  intro i hi j hj _
  obtain ⟨c⟩ : Nonempty (Plan P X line g L i j) :=
    Mix.connectors X (Edge.src (P := P)) Edge.dst Edge.weight
      (forbidden line g) large ((card_le_univ _).trans groups)
      ((test_count (V := V)).le.trans order) pos Edge.weight_nonneg
      est.symm (est.row_part X) (good.cut est.symm)
      (fun b x _ => p.loss data lim X b x) i j hi hj
  exact c.links p data large

end LargeTransversals.Upper.Cluster

end
