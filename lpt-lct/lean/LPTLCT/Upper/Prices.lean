module

public import LPTLCT.Upper.Menger

@[expose] public section

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

/-! # Telescoping and min-cost duality for vertex-disjoint paths -/

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B C D : Finset V}
  {k m : ℕ} {L : Linkage G A B k} {x y : V}

namespace Linkage

theorem sum_verts {R : Type*} [AddCommMonoid R] (M : Linkage G A B k) (w : V → R) :
    ∑ v ∈ M.verts, w v = ∑ i, ∑ v ∈ (M.link i).verts, w v :=
  sum_biUnion (fun _ _ _ _ h => M.disjoint h)

theorem card_verts (M : Linkage G A B k) :
    M.verts.card = ∑ i, ((M.link i).p.length + 1) := by
  simpa using M.sum_verts (fun _ => (1 : ℕ))

end Linkage

namespace Prices

variable (P : Prices L)

def weight (v : V) : ℕ := 1 + P.price v

theorem lo_lt_hi (v) : P.lo v < P.hi v := by
  rw [P.width]
  omega

theorem value_pos (hk : 0 < k) : 0 < P.value := by
  rw [← P.finish ⟨0,hk⟩]
  exact (Nat.zero_le _).trans_lt (P.lo_lt_hi _)

/-- Applying any monotone rescaling to the potential intervals preserves
their coverage along arbitrary walks. -/
theorem span (f : ℕ → ℕ) (mono : Monotone f) (p : G.Walk x y) :
    f (P.hi y) ≤ f (P.lo x) + ∑ v ∈ p.support.toFinset, (f (P.hi v) - f (P.lo v)) := by
  suffices aux : ∀ {u v} (q : G.Walk u v), q.IsPath →
      f (P.hi v) ≤ f (P.lo u) + ∑ z ∈ q.support.toFinset, (f (P.hi z) - f (P.lo z)) by
    refine (aux p.bypass p.bypass_isPath).trans (Nat.add_le_add_left ?_ _)
    exact sum_le_sum_of_subset (fun _ h =>
      List.mem_toFinset.mpr (p.support_bypass_subset_support (List.mem_toFinset.mp h)))
  intro u v q path
  induction q with
  | @nil w =>
    simp only [Walk.support_nil,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      sum_singleton]
    omega
  | @cons u w v a q ih =>
    obtain ⟨path',fresh⟩ := (Walk.cons_isPath_iff _ _).mp path
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using fresh)]
    have adj := mono (P.overlap a)
    have rest := ih path'
    omega

/-- The routed links have exact telescoping, including at the two ends. -/
theorem exact_span (f : ℕ → ℕ) (mono : Monotone f) (p : G.Walk x y) (path : p.IsPath)
    (chain : p.support.IsChain (fun u v => P.hi u = P.lo v)) :
    f (P.hi y) = f (P.lo x) + ∑ v ∈ p.support.toFinset, (f (P.hi v) - f (P.lo v)) := by
  induction p with
  | @nil w =>
    have := mono (P.lo_lt_hi w).le
    simp only [Walk.support_nil,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      sum_singleton]
    omega
  | @cons u w v a p ih =>
    obtain ⟨path',fresh⟩ := (Walk.cons_isPath_iff _ _).mp path
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using fresh)]
    rw [Walk.support_cons, ← p.cons_tail_support,List.isChain_cons_cons,
      p.cons_tail_support] at chain
    have rest := ih path' chain.2
    have eq : f (P.hi u) = f (P.lo w) := congrArg f chain.1
    have := mono (P.lo_lt_hi u).le
    omega

theorem link_span (f : ℕ → ℕ) (mono : Monotone f) (i : Fin k) :
    (∑ v ∈ (L.link i).verts, (f (P.hi v) - f (P.lo v))) = f P.value - f 0 := by
  have h := P.exact_span f mono _ (L.link i).isPath (P.tight i)
  rw [P.source _ (L.link i).hx,P.finish] at h
  unfold Link.verts
  omega

theorem walk_bound (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    P.value ≤ ∑ v ∈ p.support.toFinset, P.weight v := by
  have h := P.span id monotone_id p
  rw [P.source _ hx] at h
  simp only [id_eq,zero_add] at h
  refine (P.sink _ hy).trans (h.trans ?_)
  exact le_of_eq (sum_congr rfl (fun v _ => by simp [P.width,weight]))

theorem link_cost (i : Fin k) : ∑ v ∈ (L.link i).verts, P.weight v = P.value := by
  have eq : ∀ v, P.hi v - P.lo v = P.weight v := fun v => by simp [P.width,weight]
  simpa only [id_eq,eq,Nat.sub_zero] using P.link_span id monotone_id i

theorem mincost (i : Fin k) (l : Link G A B) :
    ∑ v ∈ (L.link i).verts, P.weight v ≤ ∑ v ∈ l.verts, P.weight v := by
  rw [P.link_cost]
  exact P.walk_bound l.hx l.hy l.p

theorem exact_cost : ∑ v ∈ L.verts, P.weight v = k * P.value := by
  rw [L.sum_verts]
  simp [P.link_cost]

theorem total_cost (M : Linkage G A B m) :
    m * P.value ≤ ∑ v ∈ M.verts, P.weight v := by
  rw [M.sum_verts]
  calc
    _ = ∑ _i : Fin m, P.value := by simp
    _ ≤ _ := sum_le_sum (fun i _ => P.walk_bound (M.link i).hx (M.link i).hy (M.link i).p)

theorem weight_sum (S : Finset V) :
    ∑ v ∈ S, P.weight v = S.card + ∑ v ∈ S, P.price v := by
  simp [weight,sum_add_distrib]

theorem compare (M : Linkage G A B m) :
    m * P.value ≤ M.verts.card + ∑ v ∈ L.verts, P.price v := by
  have h := P.total_cost M
  rw [P.weight_sum] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  have e : ∑ v ∈ M.verts, P.price v = ∑ v ∈ M.verts ∩ L.verts, P.price v := by
    symm
    exact sum_subset inter_subset_left (fun v hv hv' => P.off _ (fun h' =>
      hv' (mem_inter.mpr ⟨hv,h'⟩)))
  rw [e]
  exact sum_le_sum_of_subset inter_subset_right

include P in
theorem minimal (M : Linkage G A B k) : L.verts.card ≤ M.verts.card := by
  have h := P.compare M
  have e := P.exact_cost
  rw [P.weight_sum] at e
  omega

theorem value_bound (M : Linkage G A B m) : (m - k) * P.value ≤ M.verts.card := by
  have h := P.compare M
  have e := P.exact_cost
  rw [P.weight_sum] at e
  rw [Nat.sub_mul]
  omega

variable [Fintype V]

theorem value_bound_univ (M : Linkage G A B m) :
    (m - k) * P.value ≤ Fintype.card V :=
  (P.value_bound M).trans (card_le_univ _)

/-- Strong duality for vertex costs equal to one. -/
theorem duality : L.verts.card + ∑ v, P.price v = k * P.value := by
  have e := P.exact_cost
  have eq : ∑ v ∈ L.verts, P.price v = ∑ v, P.price v :=
    sum_subset (subset_univ _) (fun v _ h => P.off v h)
  rwa [P.weight_sum,eq] at e

theorem sum_price : ∑ v, P.price v ≤ k * P.value := by
  rw [← P.duality]
  exact Nat.le_add_left _ _

end Prices

/-- Simultaneously choose a minimum-order linkage and an integral dual
certificate. -/
theorem mincost_linkage [Fintype V] (h : Nonempty (Linkage G A B k)) :
    ∃ L : Linkage G A B k, Nonempty (Prices L) ∧
      ∀ M : Linkage G A B k, L.verts.card ≤ M.verts.card := by
  obtain ⟨L,⟨P⟩⟩ := priced_linkage h
  exact ⟨L,⟨P⟩,P.minimal⟩

end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

/-!
# Price clipping and the volume used by crossing paths

For an interval of integral endpoints, a link spanning the interval must pay
its width in physical vertices and clipped surcharges. The latter can be paid
once over all the links of any vertex-disjoint family.
-/

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B C D : Finset V}
  {k m : ℕ} {L : Linkage G A B k} {x y : V}

namespace Prices

variable (P : Prices L)

/-- Length of the intersection with [a,b]. -/
def part (a b : ℕ) (v : V) : ℕ := min b (P.hi v) - max a (P.lo v)

/-- Surcharge in [a,b] after paying one unit for the physical vertex. -/
def charge (a b : ℕ) (v : V) : ℕ := P.part a b v - 1

private def clipAt (a b r : ℕ) := min b r - a

private theorem clipAt_mono (a b) : Monotone (clipAt a b) := by
  intro u v h
  unfold clipAt
  omega

private theorem part_eq (a b v) :
    P.part a b v = clipAt a b (P.hi v) - clipAt a b (P.lo v) := by
  unfold part clipAt
  omega

theorem charge_le (a b v) : P.charge a b v ≤ P.price v := by
  unfold charge part
  have := P.width v
  omega

theorem part_sum (a b) (i : Fin k) :
    ∑ v ∈ (L.link i).verts, P.part a b v = min b P.value - a := by
  simp only [part_eq]
  rw [P.link_span _ (clipAt_mono a b)]
  simp [clipAt]

theorem walk_cross {a b : ℕ} (p : G.Walk x y)
    (start : P.lo x ≤ a) (finish : b ≤ P.hi y) :
    b - a ≤ p.support.toFinset.card + ∑ v ∈ p.support.toFinset, P.charge a b v := by
  have h := P.span _ (clipAt_mono a b) p
  have up : clipAt a b (P.hi y) = b - a := by unfold clipAt; omega
  have dn : clipAt a b (P.lo x) = 0 := by unfold clipAt; omega
  rw [up,dn,zero_add] at h
  calc
    _ ≤ ∑ v ∈ p.support.toFinset, P.part a b v := by simpa only [part_eq] using h
    _ ≤ ∑ v ∈ p.support.toFinset, (1 + P.charge a b v) := by
      exact sum_le_sum (fun v _ => by unfold charge; omega)
    _ = _ := by simp [sum_add_distrib]

theorem walk_cross_either {a b : ℕ} (p : G.Walk x y)
    (h : P.lo x ≤ a ∧ b ≤ P.hi y ∨ P.lo y ≤ a ∧ b ≤ P.hi x) :
    b - a ≤ p.support.toFinset.card + ∑ v ∈ p.support.toFinset, P.charge a b v := by
  rcases h with ⟨h,g⟩ | ⟨h,g⟩
  · exact P.walk_cross p h g
  · simpa only [Walk.support_reverse,List.toFinset_reverse] using P.walk_cross p.reverse h g

variable [Fintype V]

/-- All unit-discounted surcharges on the band are paid for by the k
tilings of the selected paths. -/
theorem clip (a b : ℕ) : ∑ v, P.charge a b v ≤ k * (b - a) := by
  have h : ∑ v ∈ L.verts, P.charge a b v = ∑ v, P.charge a b v := by
    refine sum_subset (subset_univ _) ?_
    intro v _ hv
    exact Nat.eq_zero_of_le_zero ((P.charge_le a b v).trans_eq (P.off v hv))
  rw [← h,L.sum_verts]
  calc
    _ ≤ ∑ i : Fin k, ∑ v ∈ (L.link i).verts, P.part a b v :=
      sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => Nat.sub_le _ _))
    _ = k * (min b P.value - a) := by simp [P.part_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (min_le_left _ _) _)

/-- In particular a family of m disjoint crossings costs at least
(m − k) times the band width in physical vertices. -/
theorem crossings {a b : ℕ} (M : Linkage G C D m)
    (h : ∀ i, (P.lo (M.link i).x ≤ a ∧ b ≤ P.hi (M.link i).y) ∨
      (P.lo (M.link i).y ≤ a ∧ b ≤ P.hi (M.link i).x)) :
    (m - k) * (b - a) ≤ M.verts.card := by
  have sum : m * (b - a) ≤ M.verts.card + ∑ v ∈ M.verts, P.charge a b v := by
    calc
      _ = ∑ _i : Fin m, (b - a) := by simp
      _ ≤ ∑ i, ((M.link i).verts.card + ∑ v ∈ (M.link i).verts, P.charge a b v) :=
        sum_le_sum (fun i _ => P.walk_cross_either (M.link i).p (h i))
      _ = _ := by rw [sum_add_distrib,← M.sum_verts,M.card_verts]; simp
  have bound := (sum_le_sum_of_subset (f := P.charge a b) (subset_univ M.verts)).trans (P.clip a b)
  rw [Nat.sub_mul]
  omega

/-- If only the last vertex may be outside a given region, the loss is
at most one vertex for each crossing. -/
theorem crossings_region {a b : ℕ} (M : Linkage G C D m)
    (h : ∀ i, (P.lo (M.link i).x ≤ a ∧ b ≤ P.hi (M.link i).y) ∨
      (P.lo (M.link i).y ≤ a ∧ b ≤ P.hi (M.link i).x))
    {Y : Finset V} (inside : ∀ i, ∀ v ∈ (M.link i).verts, v ≠ (M.link i).y → v ∈ Y) :
    (m - k) * (b - a) ≤ Y.card + m := by
  let ends := univ.image fun i => (M.link i).y
  have he : ends.card ≤ m := card_image_le.trans (by simp)
  have sub : M.verts ⊆ Y ∪ ends := by
    intro v hv
    obtain ⟨i,hi⟩ := Linkage.mem_verts.mp hv
    by_cases e : v = (M.link i).y
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
    · exact mem_union_left _ (inside i v hi e)
  exact (P.crossings M h).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left he _)))

end Prices
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

/-! # The clipped-price bound with arbitrary real interval endpoints -/

namespace Prices

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {L : Linkage G A B k} {x y : V} (P : Prices L)

/-- Signed telescoping on an occupied path. -/
theorem telescope (f : ℕ → ℝ) (p : G.Walk x y) (path : p.IsPath)
    (chain : p.support.IsChain (fun u v => P.hi u = P.lo v)) :
    ∑ v ∈ p.support.toFinset, (f (P.hi v) - f (P.lo v)) = f (P.hi y) - f (P.lo x) := by
  induction p with
  | nil => simp
  | @cons u w v a p ih =>
    obtain ⟨path',fresh⟩ := (Walk.cons_isPath_iff _ _).mp path
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using fresh)]
    rw [Walk.support_cons, ← p.cons_tail_support,List.isChain_cons_cons,
      p.cons_tail_support] at chain
    rw [ih path' chain.2,chain.1]
    ring

/-- The clipped-price estimate in the real-interval form of the paper. -/
theorem real_clip [Fintype V] (a b : ℝ) (hab : a ≤ b) :
    ∑ v, max 0 (min b (P.hi v : ℝ) - max a (P.lo v : ℝ) - 1) ≤ (k : ℝ) * (b - a) := by
  let f (t : ℕ) := max a (min b (t : ℝ))
  let g (v : V) := max 0 (min b (P.hi v : ℝ) - max a (P.lo v : ℝ) - 1)
  have vanish (v : V) (hv : v ∉ L.verts) : g v = 0 := by
    have eq : (P.hi v : ℝ) = (P.lo v : ℝ) + 1 := by
      exact_mod_cast (by rw [P.width,P.off v hv,add_zero] : P.hi v = P.lo v + 1)
    unfold g
    apply max_eq_left
    linarith only [eq,min_le_right b (P.hi v : ℝ),le_max_right a (P.lo v : ℝ)]
  have le (v) : g v ≤ f (P.hi v) - f (P.lo v) := by
    have b₁ : (P.lo v : ℝ) ≤ P.hi v := by exact_mod_cast (P.lo_lt_hi v).le
    have b₂ : f (P.lo v) ≤ f (P.hi v) := max_le_max le_rfl (min_le_min le_rfl b₁)
    have b₃ : min b (P.hi v : ℝ) ≤ f (P.hi v) := le_max_right _ _
    have b₄ : f (P.lo v) ≤ max a (P.lo v : ℝ) :=
      max_le_max le_rfl (min_le_right _ _)
    unfold g
    exact max_le (sub_nonneg.mpr b₂) (by linarith only [b₃,b₄])
  have at_end : f P.value ≤ b := max_le hab (min_le_left _ _)
  have at_start : a ≤ f 0 := le_max_left _ _
  have inside : ∑ v ∈ L.verts, g v = ∑ v, g v :=
    sum_subset (subset_univ _) (fun v _ hv => vanish v hv)
  change ∑ v, g v ≤ _
  rw [← inside,L.sum_verts]
  calc
    _ ≤ ∑ _i : Fin k, (b-a) := by
      apply sum_le_sum
      intro i _
      refine (sum_le_sum (fun v _ => le v)).trans ?_
      have e := P.telescope f _ (L.link i).isPath (P.tight i)
      rw [P.source _ (L.link i).hx,P.finish] at e
      exact e.trans_le (sub_le_sub at_end at_start)
    _ = _ := by simp [mul_sub]

end Prices
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

/-!
# Complementary slackness for an arbitrary minimum-order linkage

One choice of integral prices works for every minimum-order linkage of a
fixed size. In particular a system of lines can be chosen before the
prices. The right endpoints are the actual weighted distances at all
vertices used by a selected link.
-/

namespace Prices

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
  {k : ℕ} {L : Linkage G A B k} (P : Prices L) {x y : V}

theorem paid (q : G.Walk x y) :
    P.hi y ≤ P.lo x + ∑ v ∈ q.support.toFinset, P.weight v := by
  have e : ∀ v, P.hi v - P.lo v = P.weight v := by intro v; simp [P.width,weight]
  simpa only [id_eq,e] using P.span id monotone_id q

theorem paid_eq {q : G.Walk x y} (hq : q.IsPath)
    (chain : q.support.IsChain (fun v w => P.hi v = P.lo w)) :
    P.hi y = P.lo x + ∑ v ∈ q.support.toFinset, P.weight v := by
  have e : ∀ v, P.hi v - P.lo v = P.weight v := by intro v; simp [P.width,weight]
  simpa only [id_eq,e] using P.exact_span id monotone_id q hq chain

theorem chain_of_paid_eq {q : G.Walk x y} (hq : q.IsPath)
    (eq : P.hi y = P.lo x + ∑ v ∈ q.support.toFinset, P.weight v) :
    q.support.IsChain (fun v w => P.hi v = P.lo w) := by
  induction q with
  | nil => simp
  | @cons u v z edge q ih =>
    obtain ⟨path,fresh⟩ := (Walk.cons_isPath_iff _ _).mp hq
    rw [Walk.support_cons,List.toFinset_cons,sum_insert (by simpa using fresh)] at eq
    have edge' := P.overlap edge
    have width : P.hi u = P.lo u + P.weight u := P.width u
    have rest := P.paid q
    rw [Walk.support_cons,← q.cons_tail_support,List.isChain_cons_cons,q.cons_tail_support]
    exact ⟨by omega, ih path (by omega)⟩

/-- The right endpoint of every occupied vertex is attained as a
minimum weight through that vertex, including both ends. -/
theorem distance {v} (hv : v ∈ L.verts) :
    (∃ u ∈ A, ∃ q : G.Walk u v, q.IsPath ∧ q.support.toFinset ⊆ L.verts ∧
      ∑ w ∈ q.support.toFinset, P.weight w = P.hi v) ∧
    ∀ u ∈ A, ∀ q : G.Walk u v, P.hi v ≤ ∑ w ∈ q.support.toFinset, P.weight w := by
  constructor
  · obtain ⟨i,hi⟩ := Linkage.mem_verts.mp hv
    have h := Link.mem_verts.mp hi
    let q := (L.link i).p.takeUntil v h
    let r := (L.link i).p.dropUntil v h
    have eq : q.append r = (L.link i).p := (L.link i).p.take_spec h
    have chain := P.tight i
    rw [← eq,Walk.support_append] at chain
    have simple : q.IsPath := (L.link i).isPath.takeUntil _
    refine ⟨(L.link i).x,(L.link i).hx,q,simple,?_,?_⟩
    · intro z hz
      exact Linkage.mem_verts.mpr ⟨i, Link.mem_verts.mpr
        ((L.link i).p.support_takeUntil_subset_support h (List.mem_toFinset.mp hz))⟩
    · have dist := P.paid_eq simple chain.left_of_append
      rw [P.source _ (L.link i).hx,zero_add] at dist
      exact dist.symm
  · intro u hu q
    simpa only [P.source u hu,zero_add] using P.paid q

variable [Fintype V]

include P in
/-- Equality of total cost forces equality on every link, and every
positive-price vertex must be occupied. -/
theorem other_optimum (M : Linkage G A B k) (opt : M.verts.card ≤ L.verts.card) :
    Nonempty (Prices M) := by
  have low := P.total_cost M
  have up := sum_le_sum_of_subset (f := P.price) (subset_univ M.verts)
  have eq := P.duality
  have low' := low
  rw [P.weight_sum] at low'
  have all : (∑ v ∈ M.verts, P.price v) = ∑ v, P.price v := by omega
  have total : (∑ _ : Fin k, P.value) =
      ∑ i, ∑ v ∈ (M.link i).verts, P.weight v := by
    rw [← M.sum_verts,P.weight_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have paid (i) : P.value = ∑ v ∈ (M.link i).verts, P.weight v :=
    (sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => P.walk_bound (M.link j).hx (M.link j).hy (M.link j).p)).mp total i (mem_univ _)
  have fin (i) : P.hi (M.link i).y = P.value := by
    have h := P.paid (M.link i).p
    rw [P.source _ (M.link i).hx,zero_add] at h
    exact le_antisymm (h.trans_eq (paid i).symm) (P.sink _ (M.link i).hy)
  refine ⟨⟨P.price,P.lo,P.hi,P.value,P.width,?_,P.source,P.sink,P.overlap,?_,fin⟩⟩
  · intro v hv
    have h := sum_le_sum_of_subset (f := P.price) (subset_univ (insert v M.verts))
    rw [sum_insert hv,all] at h
    omega
  · intro i
    apply P.chain_of_paid_eq (M.link i).isPath
    rw [P.source _ (M.link i).hx,zero_add,fin]
    exact paid i

end Prices

/-- In the minimum-order formulation the optimally chosen linkage is an
input. The dual produced here has integer vertex prices. -/
theorem prices_of_minimum {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {A B : Finset V} {k : ℕ} (L : Linkage G A B k)
    (opt : ∀ M : Linkage G A B k, L.verts.card ≤ M.verts.card) :
    Nonempty (Prices L) := by
  obtain ⟨M,⟨P⟩⟩ := priced_linkage (show Nonempty (Linkage G A B k) from ⟨L⟩)
  exact P.other_optimum L (opt M)

end LargeTransversals.Upper

end
