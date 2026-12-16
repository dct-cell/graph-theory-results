module

public import LPTLCT.Upper.Reversal

@[expose] public section

section

/-! # Closing the two moving ends and excluding colour conflicts -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V I : Type*} [DecidableEq V] [Fintype I] {G : SimpleGraph V} {A H U : Finset V}
    {σ d : ℕ} {D : Scheme I V} {t : ProtectedLoop G A σ}
    {w : Wiring D t H U} {i j : I}

namespace State

variable {p : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j))}

/-- At time zero use both terminal links and join their distinct terminals
through the protected graph. -/
theorem finish_path (s : State w i j p) (hi : D.base i) (hj : D.base j)
    (long : LongJoin G H U d) :
    ∃ q : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j)),
      Exterior p.support.toFinset q ∧ 2 ≤ q.length ∧ d ≤ 2*q.length := by
  obtain ⟨l,lx,ly,hl⟩ := w.base_link i hi
  obtain ⟨r,rx,ry,hr⟩ := w.base_link j hj
  have ne : l.y ≠ r.y := by rw [ly,ry]; exact s.pair.different
  have ex : l.x ≠ r.x := by rw [lx,rx]; exact s.ends_ne
  have dij : i ≠ j := fun h => s.pair.different (congrArg D.color h)
  have clean := w.zone_separate ex ne dij hl hr
  have lu : l.y ∈ U := by rw [ly]; exact w.terminal _
  have ru : r.y ∈ U := by rw [ry]; exact w.terminal _
  obtain ⟨q,hq,sub,len⟩ := long _ lu _ ru ne
  refine ⟨(l.across r q).copy lx rx,⟨?_,?_⟩,?_,?_⟩
  · rw [Walk.isPath_copy]
    exact Link.across_path clean hq sub
  · intro v hv vp
    rw [Walk.support_copy] at hv
    have h := List.mem_toFinset.mpr hv
    rw [Link.vertices_across,mem_union,mem_union] at h
    have vh := disjoint_left.mp s.outside vp
    rcases h with (h | h) | h
    · rcases hl v h with e | e | z
      · exact Or.inl (e.trans lx)
      · exact (vh (e.symm ▸ l.hy)).elim
      · exact (disjoint_left.mp (s.fresh _ (Or.inl (D.available _))) vp z).elim
    · exact (vh (sub h)).elim
    · rcases hr v h with e | e | z
      · exact Or.inr (e.trans rx)
      · exact (vh (e.symm ▸ r.hy)).elim
      · exact (disjoint_left.mp (s.fresh _ (Or.inr (D.available _))) vp z).elim
  · rw [Walk.length_copy]
    exact Link.across_long w.apart _
  · rw [Walk.length_copy,Link.length_across]
    omega

theorem finish (s : State w i j p) (hi : D.base i) (hj : D.base j)
    (long : LongJoin G H U d) :
    2*p.length + d ≤ 2*(t.p.length + 1 + σ) := by
  obtain ⟨q,hq,ln,len⟩ := s.finish_path hi hj long
  have cyc : (p.append q.reverse).IsCycle := by
    apply close_cycle s.path hq.1.reverse (Or.inr (by rwa [Walk.length_reverse]))
    intro v hv h
    rw [Walk.support_reverse,List.mem_reverse] at h
    exact hq.2 v h (List.mem_toFinset.mpr hv)
  have keep : s(t.x,t.y) ∈ (p.append q.reverse).edges := by
    rw [Walk.edges_append,List.mem_append]
    exact Or.inl s.edge
  have bound := t.best _ _ cyc keep
  rw [Walk.length_append,Walk.length_reverse] at bound
  omega

/-- The two histories can be resolved in either order. The induction
charges only the two initial delivery times. -/
theorem resolve (s : State w i j p) (long : LongJoin G H U d) :
    2*p.length + d ≤ 2*(t.p.length + 1 + σ + (D.time i + D.time j)) := by
  generalize e : D.time i + D.time j = n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    by_cases hb : D.base j
    · by_cases ha : D.base i
      · have := s.finish ha hb long
        omega
      · obtain ⟨l,q,s',lt,paid⟩ := s.reverse.step ha
        rw [Walk.length_reverse] at paid
        have := ih (D.time j + D.time l) (by omega) s' rfl
        omega
    · obtain ⟨l,q,s',lt,paid⟩ := s.step hb
      have := ih (D.time i + D.time l) (by omega) s' rfl
      omega

end State

theorem Wiring.uniform (w : Wiring D t H U) (spare : D.Spare)
    (long : LongJoin G H U d) (big : 6*D.T + 2*σ < d) : D.Uniform := by
  by_contra bad
  obtain ⟨i,j,h⟩ := D.first_conflict spare bad
  obtain ⟨p,s,len⟩ := start_state w h
  have bound := s.resolve long
  have gap := D.close_of_block h.block_eq
  have a := h.live₁
  have b := h.live₂
  omega

end Pollution
end LargeTransversals.Upper

end

section

/-! # Running all the chains with a shared clock -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {A H U : Finset V}
    {σ T d : ℕ}

/-- The chain interiors are disjoint across jobs. Common terminals are allowed. -/
structure Fleet (G : SimpleGraph V) (A H U : Finset V) (I : Type*) where
  q : I → Chain G A H U
  dis : Pairwise fun i j => Disjoint (q i).toJob.interior (q j).toJob.interior
  uh : U ⊆ H
  da : Disjoint A H

namespace Fleet

variable (f : Fleet G A H U I) (t : ProtectedLoop G A σ)

abbrev Tag := Σ i, (f.q i).Tag

def coord (i : I) (a : (f.q i).Tag) : ℕ := t.idx ((f.q i).point a)

theorem point (i : I) (a : (f.q i).Tag) :
    t.p.getVert (f.coord t i a) = (f.q i).point a := t.getVert_idx ((f.q i).point_mem a)

theorem index {i j : I} {a : (f.q i).Tag} {b : (f.q j).Tag}
    (eq : f.coord t i a = f.coord t j b) : i = j := by
  by_contra ne
  have e : (f.q i).point a = (f.q j).point b :=
    (f.point t i a).symm.trans ((congrArg t.p.getVert eq).trans (f.point t j b))
  exact disjoint_left.mp (f.dis ne) ((f.q i).point_inside a)
    (e.symm ▸ (f.q j).point_inside b)

def plan (ht : 0 < T) : Scheme f.Tag V where
  T := T
  positive := ht
  pos := fun a => f.coord t a.1 a.2
  color := fun a => (f.q a.1).shade a.2
  base := fun a => (f.q a.1).base a.2
  prev := fun a => ⟨a.1,(f.q a.1).prev a.2⟩
  inherits := fun a => (f.q a.1).inherits a.2
  successor := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ha hb eq
    have e : i = j := congrArg Sigma.fst eq
    subst j
    have same : (f.q i).prev a = (f.q i).prev b := eq_of_heq (Sigma.mk.inj eq).2
    exact congrArg (Sigma.mk i) ((f.q i).successor a b ha hb same)
  unique := by
    rintro ⟨i,a⟩ ⟨j,b⟩ col eq
    change f.coord t i a = f.coord t j b at eq
    have e := f.index t eq
    subst j
    have same : (f.q i).point a = (f.q i).point b := t.idx_inj
      ((f.q i).point_mem a) ((f.q i).point_mem b) eq
    exact congrArg (Sigma.mk i) ((f.q i).point_inj a b col same)

def wiring (ht : 0 < T) : Wiring (f.plan t ht) t H U where
  zone := fun a => (f.q a.1).zone a.2
  off := fun a => (f.q a.1).zone_off _
  exclusive := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    by_cases e : i = j
    · subst j
      exact (f.q i).zone_disjoint (fun h => ne (congrArg (Sigma.mk i) h))
    · exact Disjoint.mono ((f.q i).zone_subset a) ((f.q j).zone_subset b) (f.dis e)
  bounded := fun a => t.idx_le ((f.q a.1).point_mem a.2)
  terminal := fun a => (f.q a.1).shade_mem a.2
  inH := f.uh
  apart := f.da
  source := by
    rintro ⟨i,a⟩ h
    obtain ⟨p,hp⟩ := (f.q i).source a h
    exact ⟨_,hp.copy (f.point t _ _).symm rfl⟩
  step := by
    rintro ⟨i,a⟩ h
    obtain ⟨p,hp⟩ := (f.q i).step a h
    exact ⟨_,hp.copy (f.point t _ _).symm (f.point t _ _).symm⟩

def endBlock (T : ℕ) (i : I) := f.coord t i (f.q i).terminal / T

def Paired (T : ℕ) := ∀ i, ∃ j, i ≠ j ∧ f.endBlock t T j = f.endBlock t T i

theorem spare (ht : 0 < T) (paired : f.Paired t T) : (f.plan t ht).Spare := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ne same
  change f.coord t i a = f.coord t j b at same
  have e := f.index t same
  subst j
  have diff : a ≠ b := fun eq => ne (congrArg (Sigma.mk i) eq)
  have ea : (f.q i).point a = (f.q i).point (f.q i).terminal :=
    (f.q i).duplicated a b diff (t.idx_inj ((f.q i).point_mem a) ((f.q i).point_mem b) same)
  obtain ⟨j,nij,ej⟩ := paired i
  refine ⟨⟨j,(f.q j).terminal⟩,Or.inl rfl,?_,?_⟩
  · change f.endBlock t T j = f.coord t i a / T
    rw [ej,endBlock,coord,coord,ea]
  · exact fun h => nij (f.index t (i := j) (j := i) (a := (f.q j).terminal) (b := a) h).symm

def last (i : I) : f.Tag := ⟨i,(f.q i).last⟩

theorem no_exit (ht : 0 < T) (i : I) (a : f.Tag) (h : ¬ (f.plan t ht).base a) :
    (f.plan t ht).prev a ≠ f.last i := by
  obtain ⟨j,b⟩ := a
  intro eq
  have e : j = i := congrArg Sigma.fst eq
  subst j
  exact (f.q i).last_no_exit b h (eq_of_heq (Sigma.mk.inj eq).2)

private theorem terminal_cost {R C : Type*} (D : Scheme R C) (clean : D.Uniform)
    (a z : R) (base : D.base z) (ne : D.color a ≠ D.color z) (same : D.pos a = D.pos z) :
    D.time a = D.T := by
  have ze := (D.time_base z base).trans_lt D.positive
  refine le_antisymm (D.time_le a) (le_of_not_gt ?_)
  intro early
  exact ne (clean a z early ze (by rw [Scheme.block,Scheme.block,same]))

theorem timeout (ht : 0 < T) (clean : (f.plan t ht).Uniform) (i : I) :
    (f.plan t ht).time (f.last i) = T :=
  terminal_cost (f.plan t ht) clean (f.last i) ⟨i,(f.q i).terminal⟩ (Or.inl rfl)
    (f.q i).last_shade (congrArg t.idx (f.q i).last_point)

theorem paired_bound [Fintype I] (ht : 0 < T) (paired : f.Paired t T)
    (long : LongJoin G H U d) (big : 6*T + 2*σ < d) :
    Fintype.card I * T ≤ (t.p.length+T) * (7*(Nat.log 2 T + 1)) := by
  classical
  have w := f.wiring t ht
  have clean := w.uniform (f.spare t ht paired) long big
  let X := univ.image f.last
  have inj : Function.Injective f.last := fun i j e => congrArg Sigma.fst e
  have card : X.card = Fintype.card I := (card_image_of_injective univ inj).trans card_univ
  have charge : X.card*T ≤ ∑ i, (f.plan t ht).price i := by
    apply (f.plan t ht).collect
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact f.no_exit t ht i
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact f.timeout t ht clean i
  rw [card] at charge
  exact charge.trans ((f.plan t ht).total_price clean w.bounded)

end Fleet
end Pollution
end LargeTransversals.Upper

end

section

/-! # A finite packing bound for paths met by a different member -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {A H U : Finset V}
    {σ d T : ℕ}

namespace Pollution.Fleet

variable (f : Fleet G A H U I) (t : ProtectedLoop G A σ)

/-- Retain an arbitrary subset of the jobs. -/
def restrict (S : Finset I) : Fleet G A H U S where
  q := fun i => f.q i
  dis := fun _ _ ne => f.dis (fun eq => ne (Subtype.ext eq))
  uh := f.uh
  da := f.da

theorem block_le (i : I) : f.endBlock t T i ≤ t.p.length / T :=
  Nat.div_le_div_right (t.idx_le ((f.q i).point_mem _))

include f t

/-- Discard just the jobs whose last contact is the unique last contact
in that block. A one-visit job kept by this rule would itself force a conflict. -/
theorem all_bound [Fintype I] (ht : 0 < T) (long : LongJoin G H U d)
    (big : 6*T + 2*σ < d) :
    Fintype.card I * T ≤ (t.p.length+T) * (8*(Nat.log 2 T + 1)) := by
  classical
  let B := f.endBlock t T
  let s := univ.filter fun i => ∃ j, i ≠ j ∧ B j = B i
  have mem : ∀ i, i ∈ s ↔ ∃ j, i ≠ j ∧ B j = B i := by
    intro i
    simp only [s,mem_filter,mem_univ,true_and]
  have pair : (f.restrict s).Paired t T := by
    intro i
    obtain ⟨j,ne,e⟩ := (mem _).mp i.property
    exact ⟨⟨j,(mem _).mpr ⟨i,ne.symm,e.symm⟩⟩,
      fun h => ne (congrArg Subtype.val h),e⟩
  have paid := (f.restrict s).paired_bound t ht pair long big
  rw [Fintype.card_coe] at paid
  have left : (univ \ s).card ≤ t.p.length / T + 1 := by
    have bd : ∀ i ∈ univ \ s, B i ∈ range (t.p.length/T+1) := by
      intro i _
      exact mem_range.mpr (Nat.lt_succ_of_le (f.block_le t i))
    have inj : Set.InjOn B ↑(univ \ s) := by
      intro i hi j _ e
      by_contra ne
      exact (mem_sdiff.mp hi).2 ((mem i).mpr ⟨j,ne,e.symm⟩)
    exact (card_le_card_of_injOn B bd inj).trans_eq (card_range _)
  have small : (univ \ s).card*T ≤ t.p.length+T := by
    refine (Nat.mul_le_mul_right T left).trans ?_
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have total := card_sdiff_add_card_eq_card (subset_univ s)
  rw [card_univ] at total
  rw [← total,Nat.add_mul]
  nlinarith only [paid,small,Nat.zero_le ((t.p.length+T)*Nat.log 2 T)]

/-- Numerical conversion after taking the horizon to be the block size. -/
theorem bound [Fintype I] (hd : 100*(σ+1) ≤ d) (long : LongJoin G H U d) :
    d * Fintype.card I ≤ 10000*(A.card+d)*(Nat.log 2 d + 1) := by
  let T := d/100
  have ht : 0 < T := by unfold T; omega
  have big : 6*T + 2*σ < d := by unfold T; omega
  have cap := f.all_bound t ht long big
  have le : t.p.length + T ≤ A.card + d := by
    have := t.card
    unfold T
    omega
  have logle : Nat.log 2 T ≤ Nat.log 2 d := Nat.log_mono_right (by unfold T; omega)
  calc
    _ ≤ (200*T)*Fintype.card I := Nat.mul_le_mul_right _ (by unfold T; omega)
    _ = 200*(Fintype.card I*T) := by ring
    _ ≤ 200*((t.p.length+T)*(8*(Nat.log 2 T+1))) := Nat.mul_le_mul_left _ cap
    _ = 1600*((t.p.length+T)*(Nat.log 2 T+1)) := by ring
    _ ≤ 10000*((A.card+d)*(Nat.log 2 d+1)) :=
      Nat.mul_le_mul (by decide) (Nat.mul_le_mul le (Nat.add_le_add_right logle 1))
    _ = _ := by rw [Nat.mul_assoc]

end Pollution.Fleet

open Pollution

/-- Section 6. Interior-disjoint paths between protected terminals may have
common ends. If they all meet the same member, their number is at most
a logarithmic factor times its relative length. -/
theorem pollution_bound [Fintype I] (h : Deficit G A σ) (uh : U ⊆ H)
    (da : Disjoint A H) (hd : 100*(σ+1) ≤ d) (long : LongJoin G H U d)
    (jobs : I → Job G A H U)
    (dis : Pairwise fun i j => Disjoint ((jobs i).p.support.toFinset \ H)
      ((jobs j).p.support.toFinset \ H)) :
    d * Fintype.card I ≤ 10000*(A.card+d)*(Nat.log 2 d + 1) := by
  obtain ⟨t⟩ := h.track
  rcases le_or_gt 2 t.p.length with big | small
  · obtain ⟨G',le,⟨t'⟩⟩ := t.close big
    let f : Fleet G' A H U I :=
      ⟨fun i => ⟨(jobs i).mapLe le,uh,da⟩,fun i j ne => by
        simp only [Job.mapLe_interior]
        exact dis ne,uh,da⟩
    exact f.bound t' hd (long.mapLe le)
  · have card := t.card
    have one := Job.count_le jobs dis da
    calc
      _ ≤ d*2 := Nat.mul_le_mul_left d (by omega)
      _ ≤ 10000*(A.card+d) := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end LargeTransversals.Upper

end

section

/-! # Trimming a job at the last and first surrounding block contacts -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A H U J : Finset V} {x y z : V}

private theorem tail_to_set (p : G.Walk z x) (hx : x ∈ H) :
    ∃ y ∈ H, ∃ q : G.Walk z y, q.IsPath ∧ q.support.toFinset ⊆ p.support.toFinset ∧
      ∀ v ∈ q.support, v ∈ H → v = y := by
  obtain ⟨l,sub⟩ := inner_link (mem_singleton_self z) hx p (Subset.refl _)
  have e : l.x = z := mem_singleton.mp l.hx
  refine ⟨l.y,l.hy,l.p.copy e rfl,?_,?_,?_⟩
  · rw [Walk.isPath_copy]; exact l.isPath
  · rw [Walk.support_copy]; exact sub
  · rw [Walk.support_copy]; exact fun v hv vh => l.right v vh hv

/-- Crop around a chosen visitor. The two new ends are distinct because the
two original halves meet only at the visitor, which lies outside both sets. -/
theorem Job.clip (j : Job G A H U) (uh : U ⊆ H) (da : Disjoint A H) (dj : Disjoint A J) :
    ∃ k : Job G A (H ∪ J) (U ∪ (J \ H)), k.interior ⊆ j.interior := by
  obtain ⟨z,hz,za⟩ := not_disjoint_iff.mp j.hit
  have zout : z ∉ H ∪ J := disjoint_left.mp (disjoint_union_right.mpr ⟨da,dj⟩) za
  obtain ⟨a,b,_,_,e⟩ := j.ext.1.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hz)
  have split : (a.append b).IsPath := by rw [← e]; exact j.ext.1
  obtain ⟨u,hu,l,hl,sl,ol⟩ := tail_to_set a.reverse (mem_union_left J (uh j.hx))
  obtain ⟨v,hv,r,hr,sr,orr⟩ := tail_to_set b (mem_union_left J (uh j.hy))
  rw [vertices_reverse] at sl
  have joint : ∀ w ∈ l.support, w ∈ r.support → w = z := by
    intro w wl wr
    exact join_unique split (List.mem_toFinset.mp (sl (List.mem_toFinset.mpr wl)))
      (List.mem_toFinset.mp (sr (List.mem_toFinset.mpr wr)))
  have ne : u ≠ v := by
    intro h
    have h' := joint _ l.end_mem_support (h.symm ▸ r.end_mem_support)
    exact zout (h' ▸ hu)
  have sub : (l.reverse.append r).support.toFinset ⊆ j.p.support.toFinset := by
    rw [vertices_append,vertices_reverse,e,vertices_append]
    exact union_subset_union sl sr
  have legal : ∀ w ∈ (l.reverse.append r).support, w ∈ H ∪ J → w ∈ U ∪ (J \ H) := by
    intro w hw h
    by_cases wh : w ∈ H
    · have hwp := List.mem_toFinset.mp (sub (List.mem_toFinset.mpr hw))
      exact mem_union_left _ ((j.ext.2 w hwp wh).elim
        (fun e => e.symm ▸ j.hx) (fun e => e.symm ▸ j.hy))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left wh,wh⟩)
  have ext : Exterior (H ∪ J) (l.reverse.append r) := by
    refine ⟨join_path hl.reverse hr ?_,?_⟩
    · intro w wl wr
      rw [Walk.support_reverse,List.mem_reverse] at wl
      exact joint w wl wr
    · intro w hw h
      rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hw
      exact hw.imp (fun wl => ol w wl h) (fun wr => orr w wr h)
  have hit : ¬ Disjoint (l.reverse.append r).support.toFinset A :=
    not_disjoint_iff.mpr ⟨z,List.mem_toFinset.mpr
      (Walk.support_subset_support_append_right _ _ r.start_mem_support),za⟩
  exact ⟨⟨u,v,legal _ (l.reverse.append r).start_mem_support hu,
    legal _ (l.reverse.append r).end_mem_support hv,ne,_,ext,hit⟩,
    sdiff_subset_sdiff sub subset_union_left⟩

end Pollution
end LargeTransversals.Upper

end

section

/-! # Reaching a block from protected terminals -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A H U J : Finset V} {x y : V}

private def inside_link (G : SimpleGraph V) (h : x ∈ J) : Link G {x} J where
  x := x
  y := x
  hx := mem_singleton_self _
  hy := h
  p := .nil
  isPath := .nil
  left := fun _ h _ => mem_singleton.mp h
  right := fun _ _ h => List.mem_singleton.mp h

private theorem inside_verts (G : SimpleGraph V) (h : x ∈ J) :
    (inside_link G h).verts = {x} := by
  simp [inside_link,Link.verts]

private theorem pair_tails (G : SimpleGraph V) (tail : ∀ y : ↥U, Link G {y.val} J)
    (tin : ∀ y, (tail y).verts ⊆ H)
    (td : Pairwise fun i j => Disjoint (tail i).verts (tail j).verts)
    (hx : x ∈ U ∪ (J \ H)) (hy : y ∈ U ∪ (J \ H)) (ne : x ≠ y) :
    ∃ (l : Link G {x} J) (r : Link G {y} J), l.verts ⊆ H ∪ J ∧ r.verts ⊆ H ∪ J ∧
      Disjoint l.verts r.verts := by
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact ⟨tail ⟨x,hx⟩,tail ⟨y,hy⟩,(tin _).trans subset_union_left,
      (tin _).trans subset_union_left,td (fun e => ne (congrArg Subtype.val e))⟩
  · obtain ⟨yj,yh⟩ := mem_sdiff.mp hy
    refine ⟨tail ⟨x,hx⟩,inside_link G yj,(tin _).trans subset_union_left,?_,?_⟩
    · rw [inside_verts,singleton_subset_iff]; exact mem_union_right _ yj
    · rw [inside_verts,disjoint_singleton_right]
      exact fun h => yh (tin _ h)
  · obtain ⟨xj,xh⟩ := mem_sdiff.mp hx
    refine ⟨inside_link G xj,tail ⟨y,hy⟩,?_,(tin _).trans subset_union_left,?_⟩
    · rw [inside_verts,singleton_subset_iff]; exact mem_union_right _ xj
    · rw [inside_verts,disjoint_singleton_left]
      exact fun h => xh (tin _ h)
  · obtain ⟨xj,_⟩ := mem_sdiff.mp hx
    obtain ⟨yj,_⟩ := mem_sdiff.mp hy
    refine ⟨inside_link G xj,inside_link G yj,?_,?_,?_⟩
    · rw [inside_verts,singleton_subset_iff]; exact mem_union_right _ xj
    · rw [inside_verts,singleton_subset_iff]; exact mem_union_right _ yj
    · rw [inside_verts,inside_verts,disjoint_singleton_left,mem_singleton]; exact ne

/-- Any two distinct terminals, including the new terminal points of
trimmed paths on the block, connect via a long path within the block. -/
theorem LongJoin.with_tails [Fintype V] (g : TwoOn G J)
    (tail : ∀ y : ↥U, Link G {y.val} J) (tin : ∀ y, (tail y).verts ⊆ H)
    (td : Pairwise fun i j => Disjoint (tail i).verts (tail j).verts) :
    LongJoin G (H ∪ J) (U ∪ (J \ H)) (circumference G J) := by
  intro x hx y hy ne
  obtain ⟨l,r,hl,hr,dis⟩ := pair_tails G tail tin td hx hy ne
  have ly : l.y ≠ r.y := fun e => disjoint_left.mp dis l.y_mem (e.symm ▸ r.y_mem)
  obtain ⟨q,hq,sub,len⟩ := g.long_path l.hy r.hy ly
  have lq : (l.p.append q).IsPath := by
    apply join_path l.isPath hq
    exact fun v hv h => l.right v (sub (List.mem_toFinset.mpr h)) hv
  have p : ((l.p.append q).append r.p.reverse).IsPath := by
    apply join_path lq r.isPath.reverse
    intro v hv hv'
    rw [Walk.mem_support_append_iff] at hv
    rw [Walk.support_reverse,List.mem_reverse] at hv'
    rcases hv with h | h
    · exact (disjoint_left.mp dis (Link.mem_verts.mpr h) (Link.mem_verts.mpr hv')).elim
    · exact r.right _ (sub (List.mem_toFinset.mpr h)) hv'
  refine ⟨((l.p.append q).append r.p.reverse).copy (mem_singleton.mp l.hx)
    (mem_singleton.mp r.hx),?_,?_,?_⟩
  · rw [Walk.isPath_copy]; exact p
  · rw [Walk.support_copy,vertices_append,vertices_append,vertices_reverse]
    exact union_subset (union_subset hl (sub.trans subset_union_right)) hr
  · rw [Walk.length_copy,Walk.length_append,Walk.length_append,Walk.length_reverse]
    omega

end Pollution
end LargeTransversals.Upper

end

section

/-! # Discarding affected paths after enlarging a protected set -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {G : SimpleGraph V}
    {A H U J : Finset V} {σ : ℕ}

/-- Attach protected terminals to a maximal missed block and crop each
affected path about a visit to A. Distinct paths remain interior-disjoint,
and their new terminals are far apart by the block circumference. -/
theorem pollution_clipped (h : Deficit G A σ) (bl : BlockOff G J A) (uh : U ⊆ H)
    (da : Disjoint A H) (hd : 100*(σ+1) ≤ circumference G J)
    (tail : ∀ y : ↥U, Link G {y.val} J) (tin : ∀ y, (tail y).verts ⊆ H)
    (td : Pairwise fun i j => Disjoint (tail i).verts (tail j).verts)
    (jobs : ι → Pollution.Job G A H U)
    (dis : Pairwise fun i j => Disjoint ((jobs i).p.support.toFinset \ H)
      ((jobs j).p.support.toFinset \ H)) :
    circumference G J * Fintype.card ι ≤
      10000*(A.card+circumference G J)*(Nat.log 2 (circumference G J)+1) := by
  choose trimmed sub using fun i => (jobs i).clip uh da bl.dis
  have inside : U ∪ (J \ H) ⊆ H ∪ J :=
    union_subset_union uh sdiff_subset
  exact pollution_bound h inside (disjoint_union_right.mpr ⟨da,bl.dis⟩) hd
    (Pollution.LongJoin.with_tails bl.two tail tin td) trimmed
    (fun i j ne => Disjoint.mono (sub i) (sub j) (dis ne))

end LargeTransversals.Upper

end
