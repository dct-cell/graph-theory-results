module

public import LPTLCT.Upper.Rail.ManyContacts

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Wire Route
open scoped Sym2

/-! ## Realising consecutive pairs on a rail -/

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {l : I → V} {S : Finset I}

abbrev orderOn (P : G.Walk a b) (l : I → V) (i : I) := P.support.idxOf (l i)

theorem orderOn_inj (onPath : ∀ i, l i ∈ P.support) (inj : Function.Injective l) :
    Function.Injective (orderOn P l) := by
  intro i j e
  exact inj ((P.getVert_support_idxOf (onPath i)).symm.trans
    ((congrArg P.getVert e).trans (P.getVert_support_idxOf (onPath j))))

private theorem run_between (hp : P.IsPath) (onPath : ∀ i, l i ∈ P.support)
    (i j : I) (e : orderOn P l i < orderOn P l j) :
    ∃ q : G.Walk (l i) (l j), q.IsPath ∧ q.support.toFinset ⊆ P.support.toFinset ∧
      (∀ x ∈ q.support.toFinset, orderOn P l i ≤ P.support.idxOf x ∧
        P.support.idxOf x ≤ orderOn P l j) ∧ q.edges ⊆ P.edges := by
  have le : orderOn P l j ≤ P.length := by
    have h := List.idxOf_lt_length_of_mem (onPath j)
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  refine ⟨(walkSlice P e.le).copy (P.getVert_support_idxOf (onPath i))
    (P.getVert_support_idxOf (onPath j)),?_,?_,?_,?_⟩
  · rw [Walk.isPath_copy]; exact walkSlice_path hp _
  · rw [Walk.support_copy,walkSlice_verts P _ le]
    exact walkSpan_subset _ _ _
  · rw [Walk.support_copy,walkSlice_verts P _ le]
    intro v hv
    obtain ⟨k,lo,hi,rfl⟩ := mem_walkSpan.mp hv
    rw [path_idx_get hp (hi.trans le)]
    exact ⟨lo,hi⟩
  rw [Walk.edges_copy,walkSlice,Walk.edges_copy,Walk.edges_take,Walk.edges_drop]
  exact fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h)

variable [Fintype V]

/-- An even collection of marks joined in consecutive pairs by disjoint
intervals of the rail. -/
structure Strips (P : G.Walk a b) (l : I → V) (S : Finset I) where
  U : Finset V
  F : Flux V
  legal : Legal G F
  edges : ∀ x y, 0 < F x y → s(x,y) ∈ P.edges
  inside : U ⊆ P.support.toFinset
  low : ∀ v ∈ U, ∃ i ∈ S, orderOn P l i ≤ P.support.idxOf v
  marks : ∀ i ∈ S, l i ∈ U
  degree : ∀ v, row F v + count S (fun i => l i = v) = 2 * present U v
  colours : ∀ c, ClosedBy F c → Paired S (orderOn P l) (fun i => c (l i))
  contact : ∀ c, ClosedBy F c → ∀ v ∈ U, ∃ i ∈ S, c v ↔ c (l i)

private theorem arc_degree {x y : V} (q : G.Walk x y) (path : q.IsPath) (v : V) :
    row (Route.read q).wt v + (bit (x = v) + bit (y = v)) = 2 * present q.support.toFinset v := by
  have h := read_path q path v
  change row (Route.read q).wt v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) =
    (if v ∈ q.support.toFinset then 2 else 0) at h
  unfold bit present
  split_ifs at h ⊢ <;> omega

theorem strips (hp : P.IsPath) (onPath : ∀ i, l i ∈ P.support) (inj : Function.Injective l)
    (S : Finset I) (even : S.card % 2 = 0) : Nonempty (Strips P l S) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨⟨∅,0,⟨fun _ _ => rfl,fun _ _ e => (Nat.lt_irrefl _ e).elim⟩,
        fun _ _ e => (Nat.lt_irrefl _ e).elim,empty_subset _,by simp,by simp,
        by simp [row,present],by simp [Paired,before],by simp⟩⟩
    obtain ⟨i,j,T,d,hi,hj,eq,ord,tail,sub,et⟩ :=
      first_two ne even (orderOn_inj onPath inj)
    obtain ⟨s⟩ := ih _ sub et
    obtain ⟨q,hq,into,span,edges⟩ := run_between hp onPath i j ord
    have dis : Disjoint q.support.toFinset s.U := by
      apply Finset.disjoint_left.mpr
      intro v hv hu
      obtain ⟨k,hk,le⟩ := s.low _ hu
      exact (tail k hk).not_ge (le.trans (span _ hv).2)
    have il : l i ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
    have jr : l j ∈ q.support.toFinset := List.mem_toFinset.mpr q.end_mem_support
    have ii : i ∉ insert j T := by simp [hi,d]
    have same (c : V → Prop) (h : ClosedBy ((Route.read q).wt + s.F) c) (v)
        (hv : v ∈ q.support.toFinset) : c v ↔ c (l i) :=
      ⟨read_united q c (take_closed h).1 v hv _ il,
        read_united q c (take_closed h).1 _ il v hv⟩
    subst S
    refine ⟨⟨q.support.toFinset ∪ s.U,(Route.read q).wt + s.F,
      add_legal (read_legal q) s.legal,?_,union_subset into s.inside,?_,?_,?_,?_,?_⟩⟩
    · intro x y pos
      rcases Nat.add_pos_iff_pos_or_pos.mp pos with p|p
      · exact edges (List.mem_toFinset.mp (wt_pos.mp p))
      exact s.edges _ _ p
    · intro v hv
      rcases mem_union.mp hv with h|h
      · exact ⟨i,mem_insert_self _ _,(span _ h).1⟩
      obtain ⟨u,hu,le⟩ := s.low v h
      exact ⟨u,mem_insert_of_mem (mem_insert_of_mem hu),le⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact mem_union_left _ il
      rcases mem_insert.mp h with rfl|h
      · exact mem_union_left _ jr
      exact mem_union_right _ (s.marks k h)
    · intro v
      rw [row_add,count_insert ii,count_insert hj,present_union dis]
      have first := arc_degree q hq v
      have rest := s.degree v
      omega
    · intro c h
      exact Paired.cons d hi hj ord tail (same c h _ jr).symm
        (s.colours c (take_closed h).2)
    intro c h v hv
    rcases mem_union.mp hv with h'|h'
    · exact ⟨i,mem_insert_self _ _,same _ h _ h'⟩
    obtain ⟨k,hk,e⟩ := s.contact c (take_closed h).2 v h'
    exact ⟨k,mem_insert_of_mem (mem_insert_of_mem hk),e⟩

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Wire Route
open scoped Sym2

/-! ## Reading every edge of a connected incidence pattern -/

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {l r : I → V} {S : Finset I}

noncomputable def bars (l r : I → V) (S : Finset I) : Flux V :=
  ∑ i ∈ S, bar (l i) (r i)

theorem bars_legal (link : ∀ i, G.Adj (l i) (r i)) (S : Finset I) :
    Legal G (bars l r S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [bars,sum_empty]
    exact ⟨fun _ _ => rfl,fun _ _ h => (Nat.lt_irrefl _ h).elim⟩
  | @insert i s fresh ih =>
    rw [bars,sum_insert fresh]
    exact add_legal (bar_legal (link i)) ih

theorem bars_pos (l r : I → V) {i : I} (hi : i ∈ S) :
    0 < bars l r S (l i) (r i) := by
  simp only [bars,Finset.sum_apply]
  exact (bar_pos (l i) (r i)).trans_le (single_le_sum
    (f := fun j => bar (l j) (r j) (l i) (r i)) (fun _ _ => Nat.zero_le _) hi)

theorem bars_mem (h : 0 < bars l r S x y) :
    ∃ i ∈ S, s(l i,r i) = s(x,y) := by
  simp only [bars,Finset.sum_apply] at h
  by_contra! no
  apply h.ne'
  exact sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos fun e =>
    no i hi (bar_iff.mp e)

variable [Fintype V]

theorem bars_row (l r : I → V) (S : Finset I) (v : V) :
    row (bars l r S) v = count S (fun i => l i = v) + count S (fun i => r i = v) := by
  have h : row (bars l r S) v = ∑ i ∈ S, row (bar (l i) (r i)) v := by
    simp only [row,bars,Finset.sum_apply]
    exact sum_comm
  rw [h,count,count,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [row_bar]
  unfold atom bit
  split_ifs <;> rfl

/-- Every positive entry appears on the path, even when the ambient
graph has shortcuts between other vertices of the collection. -/
theorem path_with_edges {F : Flux V} {U : Finset V} (leg : Legal G F)
    (conn : United F U) (bal : Balanced F U (some (x,y))) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = U ∧
      ∀ u v, s(u,v) ∈ p.edges ↔ 0 < F u v := by
  have first : x ∈ U := bal.tip_mem (by simp [tip])
  have last : y ∈ U := bal.tip_mem (by simp [tip])
  obtain ⟨p,hp⟩ := (conn.reach leg first last).exists_isPath
  have below (u v : V) : (Route.read p).wt u v ≤ F u v := by
    rcases Nat.eq_zero_or_pos ((Route.read p).wt u v) with nil|pos
    · exact nil.trans_le (Nat.zero_le _)
    have edge : leg.graph.Adj u v :=
      p.adj_of_mem_edges (List.mem_toFinset.mp (wt_pos.mp pos))
    exact ((Route.read p).wt_le u v).trans edge
  obtain ⟨same,full⟩ := conn.exhaust bal _ (read_legal p) (read_path p hp)
    ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩ below
  refine ⟨p.mapLe leg.sub,hp.mapLe leg.sub,by simpa [Route.read] using same,?_⟩
  intro u v
  rw [← congrFun (congrFun full u) v,wt_pos]
  simp [Route.read]

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Wire
open scoped Sym2

/-! ## Realising an abstract chain as a path

Discard the first and last matching edges. This leaves a path with
both free ends on the second rail. The discarded first-rail marks can
now lie inside a used interval of that rail without causing any overlap.
-/

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {a b d e : V} {P : G.Walk a b} {Q : G.Walk d e}
    {S : Finset I} {u v : I} {l r : I → V}

section
variable (L : Strips P l ((S.erase u).erase v)) (R : Strips Q r S)

private theorem chain_balance (dis : Disjoint P.support.toFinset Q.support.toFinset)
    (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v) :
    Balanced (L.F + R.F + bars l r ((S.erase u).erase v)) (L.U ∪ R.U)
      (some (r u,r v)) := by
  have apart := Disjoint.mono L.inside R.inside dis
  intro z
  have one := L.degree z
  have two := R.degree z
  rw [count_erase_two hu hv ne] at two
  have tips : tip (some (r u,r v)) z = bit (r u = z) + bit (r v = z) := by
    simp only [tip,bit]
    split_ifs <;> rfl
  have eq : (if z ∈ L.U ∪ R.U then 2 else 0) = 2 * present (L.U ∪ R.U) z := by
    unfold present
    split <;> rfl
  rw [row_add,row_add,bars_row,tips,eq,present_union apart]
  omega

private theorem chain_connected (link : ∀ i, G.Adj (l i) (r i))
    (conn : ∀ c : I → Prop, Paired ((S.erase u).erase v) (orderOn P l) c →
      Paired S (orderOn Q r) c → ∀ i ∈ S, ∀ j ∈ S, c i ↔ c j) :
    United (L.F + R.F + bars l r ((S.erase u).erase v)) (L.U ∪ R.U) := by
  intro c closed
  obtain ⟨h,hB⟩ := take_closed closed
  obtain ⟨hL,hR⟩ := take_closed h
  let T := (S.erase u).erase v
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have merge (i) (hi : i ∈ T) : c (l i) ↔ c (r i) :=
    across (bars_legal link _) hB (bars_pos l r hi)
  have left : Paired T (orderOn P l) (fun i => c (r i)) := by
    intro k has
    have shift : count (before T (orderOn P l) k) (fun i => c (l i)) =
        count (before T (orderOn P l) k) (fun i => c (r i)) :=
      count_congr (fun i hi => merge i (mem_before.mp hi).1)
    rw [← shift]
    exact L.colours c hL _ has
  have common := conn _ left (R.colours _ hR)
  have touch (z) (hz : z ∈ L.U ∪ R.U) : ∃ i ∈ S, c z ↔ c (r i) := by
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,hi,eq⟩ := L.contact c hL z h
      exact ⟨i,sub hi,eq.trans (merge i hi)⟩
    exact R.contact c hR z h
  intro x hx y hy
  obtain ⟨i,hi,ix⟩ := touch _ hx
  obtain ⟨j,hj,jy⟩ := touch _ hy
  exact (ix.trans ((common i hi j hj).trans jy.symm)).mp

end

theorem Chain.path (hP : P.IsPath) (hQ : Q.IsPath)
    (dis : Disjoint P.support.toFinset Q.support.toFinset)
    (hl : ∀ i, l i ∈ P.support) (hr : ∀ i, r i ∈ Q.support)
    (il : Function.Injective l) (ir : Function.Injective r)
    (link : ∀ i, G.Adj (l i) (r i)) (ch : Chain (orderOn P l) (orderOn Q r) S)
    (many : 2 ≤ S.card) :
    ∃ (x y : V) (p : G.Walk x y) (T : Finset I), p.IsPath ∧
      p.support.toFinset ⊆ P.support.toFinset ∪ Q.support.toFinset ∧
      (∀ u v, s(u,v) ∈ p.edges →
        s(u,v) ∈ P.edges ∨ s(u,v) ∈ Q.edges ∨ ∃ i ∈ T, s(l i,r i) = s(u,v)) ∧
      (∀ i ∈ T, s(l i,r i) ∈ p.edges) ∧ T.card + 2 = S.card := by
  obtain ⟨even,u,hu,v,hv,ne,conn⟩ := ch.resolve_left (by omega)
  let T := (S.erase u).erase v
  have step : v ∈ S.erase u := mem_erase.mpr ⟨ne.symm,hv⟩
  have size : T.card + 2 = S.card := by
    unfold T
    rw [card_erase_of_mem step,card_erase_of_mem hu]
    omega
  obtain ⟨L⟩ := strips hP hl il T (by omega)
  obtain ⟨R⟩ := strips hQ hr ir S even
  have legal := add_legal (add_legal L.legal R.legal) (bars_legal link T)
  obtain ⟨p,sp,support,edges⟩ := path_with_edges legal
    (chain_connected L R link conn) (chain_balance L R dis hu hv ne)
  refine ⟨_,_,p,T,sp,support.le.trans (union_subset_union L.inside R.inside),?_,?_,size⟩
  · intro x y h
    rcases Nat.add_pos_iff_pos_or_pos.mp ((edges _ _).mp h) with h|h
    · rcases Nat.add_pos_iff_pos_or_pos.mp h with h|h
      · exact Or.inl (L.edges x y h)
      exact Or.inr (Or.inl (R.edges x y h))
    exact Or.inr (Or.inr (bars_mem h))
  intro i hi
  exact (edges _ _).mpr (Nat.add_pos_right _ (bars_pos l r hi))

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open scoped Sym2

/-! ## A simple path using many edges of a matching

This is the two-disjoint-path version of Theorem 1.3 of Bucić,
Christoph, Pokrovskiy and Steiner. The two paths may be longer than
the lists of marked points. Every edge of the new path is certified
to be in one of the given paths or in the given matching.
-/

private theorem loss {a ε δ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (he : 2 * δ ≤ ε) (half : 2 * δ ≤ 1) :
    ∃ N : ℕ, ∀ m k : ℕ, N ≤ m → a * m ≤ (m : ℝ)^δ * k →
      2 ≤ k ∧ (m : ℝ)^(1 - ε) ≤ ((k-2 : ℕ) : ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4/a)^(δ⁻¹))
  refine ⟨N+1,?_⟩
  intro m k large hk
  have one : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have pos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one one
  have first : 4 ≤ a * (m : ℝ)^δ := by
    have bound := Real.rpow_le_rpow (by positivity : 0 ≤ (4/a)^(δ⁻¹))
      (hN.le.trans (Nat.cast_le.mpr (show N ≤ m by omega))) hd.le
    rw [Real.rpow_inv_rpow (by positivity) hd.ne'] at bound
    exact (div_le_iff₀ ha).mp bound |>.trans_eq (mul_comm _ _)
  have main : 4 * (m : ℝ)^(1 - 2*δ) ≤ (k : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos pos δ)
    calc
      _ ≤ (m : ℝ)^δ * ((a * (m : ℝ)^δ) * (m : ℝ)^(1 - 2*δ)) := by gcongr
      _ = a * (((m : ℝ)^δ * (m : ℝ)^δ) * (m : ℝ)^(1 - 2*δ)) := by ring
      _ = a * m := by
        rw [← Real.rpow_add pos,← Real.rpow_add pos,show δ+δ+(1-2*δ)=1 by ring,
          Real.rpow_one]
      _ ≤ _ := hk
  have lo := Real.one_le_rpow one (sub_nonneg.mpr half)
  have two : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) ≤ k)
  refine ⟨two,?_⟩
  rw [Nat.cast_sub two,Nat.cast_ofNat]
  have mono := Real.rpow_le_rpow_of_exponent_le one (by linarith : 1-ε ≤ 1-2*δ)
  linarith

/-- Uniform threshold for all finite graphs with two disjoint rails
and a matching of sufficiently many edges between them. -/
theorem bcps (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {a b d e : V} {P : G.Walk a b} {Q : G.Walk d e}
    {l r : I → V}, N ≤ Fintype.card I → P.IsPath → Q.IsPath →
    Disjoint P.support.toFinset Q.support.toFinset →
    (∀ i, l i ∈ P.support) → (∀ i, r i ∈ Q.support) →
    Function.Injective l → Function.Injective r → (∀ i, G.Adj (l i) (r i)) →
    ∃ (x y : V) (p : G.Walk x y) (T : Finset I), p.IsPath ∧
      p.support.toFinset ⊆ P.support.toFinset ∪ Q.support.toFinset ∧
      (∀ u v, s(u,v) ∈ p.edges →
        s(u,v) ∈ P.edges ∨ s(u,v) ∈ Q.edges ∨ ∃ i ∈ T, s(l i,r i) = s(u,v)) ∧
      (∀ i ∈ T, s(l i,r i) ∈ p.edges) ∧ (Fintype.card I : ℝ)^(1-ε) ≤ T.card := by
  let δ := min ε 1 / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,_,h⟩ := chains _ hd
  obtain ⟨N,hN⟩ := loss ha hd (show 2*δ ≤ ε by unfold δ; linarith [min_le_left ε 1])
    (by unfold δ; linarith [min_le_right ε 1])
  refine ⟨N,?_⟩
  intro V I _ _ _ _ G s t d e P Q l r big hp hq dis hl hr il ir link
  obtain ⟨S,ch,bound⟩ := h (orderOn P l) (orderOn Q r) (orderOn_inj hl il)
    (orderOn_inj hr ir) le_rfl
  obtain ⟨many,long⟩ := hN _ _ big bound
  obtain ⟨x,y,p,T,path,sub,uses,hit,size⟩ := ch.path hp hq dis hl hr il ir link many
  rw [show S.card - 2 = T.card by omega] at long
  exact ⟨x,y,p,T,path,sub,uses,hit,long⟩

end LargeTransversals.Upper.Rail

end
