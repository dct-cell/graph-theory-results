module

public import LPTLCT.Upper.Seed
public import LPTLCT.Upper.ForestFlow
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort

@[expose] public section

section

/-!
# Stabilising the initial marked cycle

A change multiplies length by a fixed factor, costs at most 4w and loses
at most the allowed number of marked vertices. Growth is measured by
integer powers to avoid rounding at intermediate stages.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {A X : Finset V}
    {m σ : ℕ} {a : ArmParams}

/-- Keep the actual distinct starting vertices of the certificate. -/
theorem Marked.witness_set (hm : Marked G A X m) :
    ∃ M ⊆ A, M.card = m ∧ Marked G M X M.card := by
  obtain ⟨L⟩ := hm.linkage
  let M := univ.image fun i => (L.link i).x
  have sub : M ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (L.link i).hx
  have count : M.card = m := by
    unfold M
    rw [card_image_of_injective _ L.x_injective,card_univ,Fintype.card_fin]
  refine ⟨M,sub,count,?_⟩
  rw [count]
  intro S sep
  choose f hf hs using fun i =>
    sep (show (L.link i).x ∈ M from mem_image_of_mem (fun j => (L.link j).x) (mem_univ i))
      (L.link i).hy (L.link i).p
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    apply disjoint_left.mp (L.disjoint ne) (Link.mem_verts.mpr (hs i))
    exact Link.mem_verts.mpr (eq.symm ▸ hs j)
  simpa using card_le_card_of_injOn f (s := univ) (t := S) (fun i _ => hf i) inj.injOn

omit [Fintype V] in
theorem Marked.retain (hm : Marked G A X A.card) (B : Finset V) :
    Marked G (A ∩ B) X (A ∩ B).card := by
  have sub : A ⊆ (A ∩ B) ∪ (A \ B) := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,hb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hb⟩)
  have total := card_sdiff_add_card_inter A B
  exact (hm.transfer sub).weaken (by omega)

omit [DecidableEq V] [Fintype V] in
theorem change_length_bound {a i r d d' : ℕ}
    (old : (a+1)^i*(2*r) ≤ a^i*d)
    (grow : (a+1)*d ≤ a*d') :
    (a+1)^(i+1)*(2*r) ≤ a^(i+1)*d' :=
  calc
    _ = (a+1)*((a+1)^i*(2*r)) := by rw [pow_succ']; ring
    _ ≤ (a+1)*(a^i*d) := Nat.mul_le_mul_left _ old
    _ = a^i*((a+1)*d) := by ring
    _ ≤ a^i*(a*d') := Nat.mul_le_mul_left _ grow
    _ = _ := by rw [pow_succ]; ring

/-- Make all admissible improvements while keeping the surviving marks.
The fuel is used only for induction. The bound on graph order excludes
its exhaustion. -/
theorem stabilise (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ A ∈ F, ConnectedOn G A) (hit : Hits 1 F X)
    (start : HasSeed G F (2*a.r)) : Nonempty (Anchored G F X a) := by
  suffices aux : ∀ fuel i : ℕ, i + fuel = a.rounds →
      ∀ (x : V) (d : G.Walk x x), d.IsCycle →
      (3*a.scale+1)^i*(2*a.r) ≤ (3*a.scale)^i*d.length →
      h F ∅ d.support.toFinset ≤ 14*a.r+i*(4*a.w) →
      ∀ M ⊆ d.support.toFinset, M.card ≤ 2*a.r →
      2*a.r ≤ M.card + i*a.loss → Marked G M X M.card →
      Nonempty (Anchored G F X a) by
    obtain ⟨x,d,hc,low,high⟩ := start
    have dl := low.trans (h_le_card _ _ _)
    rw [cycle_card hc] at dl
    obtain ⟨M,sub,card,cert⟩ := ((int.marked conn hit _).weaken low).witness_set
    exact aux a.rounds 0 (by omega) x d hc (by simpa using dl)
      (by rw [zero_mul]; omega) M sub card.le (by rw [zero_mul,card]; omega) cert
  intro fuel
  induction fuel with
  | zero =>
    intro i fi x d hc growth _ _ _ _ _ _
    have maxd : d.length ≤ Fintype.card V := (cycle_card hc).ge.trans (card_le_univ _)
    rw [show i = a.rounds by omega] at growth
    exact (fit.growth.not_ge (growth.trans (Nat.mul_le_mul_left _ maxd))).elim
  | succ fuel ih =>
    intro i fi x d hc growth cost M sub upper lower cert
    have lost := (Nat.mul_le_mul_right a.loss (show i ≤ a.rounds by omega)).trans fit.retained
    have marks : a.r ≤ M.card := by omega
    have cheap : 5*h F ∅ d.support.toFinset ≤ τ F := by
      refine le_trans (Nat.mul_le_mul_left 5 ?_) fit.budget
      exact cost.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right (4*a.w) (show i ≤ a.rounds by omega)) _)
    by_cases stable : ∀ (y : V) (e : G.Walk y y), e.IsCycle →
        (3*a.scale+1)*d.length ≤ 3*a.scale*e.length →
        (M \ e.support.toFinset).card ≤ a.loss →
        h F ∅ e.support.toFinset ≤ h F ∅ d.support.toFinset + 4*a.w → False
    · exact ⟨⟨x,d,hc,M,sub,marks,upper,cert,cheap,stable⟩⟩
    push Not at stable
    obtain ⟨y,e,he,long,ret,inc⟩ := stable
    refine ih (i+1) (by omega) y e he (change_length_bound growth long) ?_
      (M ∩ e.support.toFinset) inter_subset_right
      ((card_le_card inter_subset_left).trans upper) ?_ (cert.retain _)
    · rw [Nat.add_mul i 1,one_mul]
      omega
    · have total := card_sdiff_add_card_inter M e.support.toFinset
      rw [Nat.add_mul i 1,one_mul]
      omega

theorem anchored_exists (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (defi : ∀ A ∈ F, Deficit G A σ) (hit : Hits 1 F X) :
    Nonempty (Anchored G F X a) := by
  apply stabilise fit int (fun _ h => (defi _ h).connectedOn) hit
  have head := fit.marks
  have cap := fit.budget
  refine (seed_or_large (m := 2*a.r) int defi (by omega) (by omega)).resolve_right ?_
  rw [show 3*(2*a.r)/2 = 3*a.r by omega]
  exact fit.seed.not_ge

theorem Anchored.missed (z : Anchored G F X a) (fit : a.Fits (τ F) (Fintype.card V) σ) :
    ∃ P ∈ F, Disjoint z.d.support.toFinset P := by
  have low := fit.marks
  have cap := fit.budget
  have high := z.cheap
  obtain ⟨P,hp,ds⟩ := exists_missed_of_h_lt
    (show h F ∅ z.d.support.toFinset < τ F by omega)
  exact ⟨P,hp,ds.symm⟩

end LargeTransversals.Upper

end

section

/-! # A short interval of the cycle with few marks and many link ends -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {x y : V}

namespace ArmPartition

omit [DecidableEq V] in
theorem same_bucket {x y b : ℕ} (pos : 0 < b) (eq : x/b = y/b) : y < x+b := by
  have low := Nat.mul_div_le x b
  rw [eq] at low
  have sum := Nat.div_add_mod y b
  have lt := Nat.mod_lt y pos
  omega

def before (p : G.Walk x y) (M : Finset V) (i : ℕ) : Finset V :=
  M.filter fun v => p.support.idxOf v ≤ i

theorem count_marks {p : G.Walk x y} (hp : p.IsPath) (M : Finset V)
    {lo hi : ℕ} (ord : lo ≤ hi) (bound : hi ≤ p.length) :
    (walkSpan p lo hi ∩ M).card + (before p M lo).card ≤ (before p M hi).card + 1 := by
  let U := walkSpan p lo hi ∩ M
  let T := before p M lo
  have sub : U ∪ T ⊆ before p M hi := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨hv',hm⟩ := mem_inter.mp h
      obtain ⟨i,_,up,rfl⟩ := mem_walkSpan.mp hv'
      exact mem_filter.mpr ⟨hm,(path_idx_get hp (up.trans bound)).le.trans up⟩
    · obtain ⟨hm,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hm,e.trans ord⟩
  have overlap : U ∩ T ⊆ {p.getVert lo} := by
    intro v hv
    obtain ⟨uv,tv⟩ := mem_inter.mp hv
    obtain ⟨i,low,up,rfl⟩ := mem_walkSpan.mp (mem_inter.mp uv).1
    have lower := (mem_filter.mp tv).2
    rw [path_idx_get hp (up.trans bound)] at lower
    exact mem_singleton.mpr (congrArg p.getVert (le_antisymm lower low))
  have bound' := card_le_card overlap
  rw [card_singleton] at bound'
  exact (card_union_add_card_inter U T).ge.trans (Nat.add_le_add (card_le_card sub) bound')

end ArmPartition

variable [Fintype V] {F : Set (Finset V)} {X P : Finset V} {σ : ℕ} {a : ArmParams}

/-- A portion of the opened cycle where all admissible changes may lose marks. -/
structure ArmPiece (z : Anchored G F X a) where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi
  inRange : hi ≤ z.d.tail.length
  width : 10*a.scale*(hi-lo) ≤ z.d.length
  count : (walkSpan z.d.tail lo hi ∩ z.marks).card ≤ a.loss

namespace ArmPiece

variable {z : Anchored G F X a} (d : ArmPiece z)

def verts : Finset V := walkSpan z.d.tail d.lo d.hi

theorem subset : d.verts ⊆ z.d.support.toFinset :=
  (walkSpan_subset _ _ _).trans (cycle_open z.cycle).le

theorem short (fit : a.Fits (τ F) (Fintype.card V) σ) :
    80*(d.hi-d.lo) ≤ z.d.length :=
  (Nat.mul_le_mul_right _ (show 80 ≤ 10*a.scale from Nat.mul_le_mul_left 10 fit.scale)).trans d.width

end ArmPiece

open ArmPartition in
/-- Group the endpoints by their position and by the number of marks passed
up to that position. The extrema of one large group give the desired piece. -/
theorem Anchored.popular (z : Anchored G F X a) (fit : a.Fits (τ F) (Fintype.card V) σ)
    (L : Linkage G z.d.support.toFinset P a.p) :
    ∃ (d : ArmPiece z) (B : Finset (Fin a.p)),
      a.q+a.bad+2 ≤ B.card ∧ ∀ i ∈ B, (L.link i).x ∈ d.verts := by
  let pos (i : Fin a.p) := z.d.tail.support.idxOf (L.link i).x
  have inTail (i : Fin a.p) : (L.link i).x ∈ z.d.tail.support :=
    List.mem_toFinset.mp ((cycle_open z.cycle).ge (L.link i).hx)
  have idx (i : Fin a.p) : pos i ≤ z.d.tail.length := by
    have h := List.idxOf_lt_length_of_mem (inTail i)
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  let count (i : Fin a.p) := (before z.d.tail z.marks (pos i)).card
  have len (i : Fin a.p) : pos i ≤ z.d.length := (idx i).trans
    (by rw [Walk.length_tail]; exact Nat.sub_le _ _)
  have first (i : Fin a.p) : 10*a.scale*pos i / z.d.length < 20*a.scale+1 := by
    have h : 10*a.scale*pos i / z.d.length ≤ 10*a.scale := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm z.d.length]
      exact Nat.mul_le_mul_left _ (len i)
    omega
  have second (i : Fin a.p) : count i / a.loss < 2*a.r/a.loss+1 := by
    have small : count i ≤ 2*a.r :=
      (card_le_card (filter_subset _ _)).trans z.marks_hi
    exact Nat.lt_succ_of_le (Nat.div_le_div_right small)
  let code (i : Fin a.p) : Fin (20*a.scale+1) × Fin (2*a.r/a.loss+1) :=
    (⟨_,first i⟩,⟨_,second i⟩)
  obtain ⟨c,many⟩ := Fintype.exists_le_card_fiber_of_mul_le_card code
    (n := a.q+a.bad+2) (by rw [Fintype.card_prod]; simpa only [Fintype.card_fin] using fit.count)
  let B := univ.filter fun i => code i = c
  have hb : B.Nonempty := card_pos.mp (by change 0 < (univ.filter fun i => code i = c).card; omega)
  obtain ⟨i,hi,mi⟩ := exists_min_image B pos hb
  obtain ⟨j,hj,mj⟩ := exists_max_image B pos hb
  have eq := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have e₁ : 10*a.scale*pos i / z.d.length = 10*a.scale*pos j / z.d.length :=
    congrArg (fun t => t.1.val) eq
  have e₂ : count i / a.loss = count j / a.loss := congrArg (fun t => t.2.val) eq
  have short : 10*a.scale*(pos j-pos i) ≤ z.d.length := by
    rw [Nat.mul_sub_left_distrib]
    have diff := same_bucket (show 0 < z.d.length from lt_of_lt_of_le (by decide)
      z.cycle.three_le_length) e₁
    omega
  have light : (walkSpan z.d.tail (pos i) (pos j) ∩ z.marks).card ≤ a.loss := by
    have diff := same_bucket fit.loss e₂
    have cap := count_marks z.cycle.isPath_tail z.marks (mi j hj) (idx j)
    unfold count at diff
    omega
  refine ⟨⟨pos i,pos j,mi j hj,idx j,short,light⟩,B,many,fun k hk => ?_⟩
  exact mem_walkSpan.mpr ⟨_,mi k hk,mj k hk,z.d.tail.getVert_support_idxOf (inTail k)⟩

end LargeTransversals.Upper

end

section

/-! # The long complementary arc and the stability test for an ear -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {x y u v : V}

theorem middle_in_span {p : G.Walk x y} {a : G.Walk x u} {b : G.Walk u v}
    {c : G.Walk v y} (e : p = a.append (b.append c)) :
    b.support.toFinset ⊆ walkSpan p a.length (a.length+b.length) := by
  intro z hz
  obtain ⟨i,eq,up⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
  refine mem_walkSpan.mpr ⟨a.length+i,by omega,by omega,?_⟩
  rw [e,Walk.getVert_append,ite_eq_right (by omega),Nat.add_sub_cancel_left,Walk.getVert_append]
  split
  · exact eq
  · have ei : i = b.length := by omega
    rw [ei,Walk.getVert_length] at eq
    rw [ei,Nat.sub_self,Walk.getVert_zero,eq]

/-- A path through the complementary arc. The omitted vertices occur entirely
in the interval of the open cycle between the supplied coordinates. -/
theorem complementary_arc {d : G.Walk x x} (hc : d.IsCycle)
    {l r : ℕ} (ord : l ≤ r) (bound : r ≤ d.tail.length)
    (hl : d.tail.getVert l = u) (hr : d.tail.getVert r = v) (ne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support.toFinset ⊆ d.support.toFinset ∧
      d.support.toFinset ⊆ p.support.toFinset ∪ walkSpan d.tail l r ∧
      d.length = p.length + (r-l) := by
  obtain ⟨a,b,c,e,_,_,_,la,lb,_⟩ := cut_path hc.isPath_tail ord bound hl hr
  let a' := Walk.cons (d.adj_snd hc.not_nil) a
  have eq : d = a'.append (b.append c) := by
    unfold a'
    rw [Walk.cons_append,← e,d.cons_tail_eq hc.not_nil]
  have cycle : (a'.append (b.append c)).IsCycle := eq ▸ hc
  have rot := cycle_swap cycle
  rw [← Walk.append_assoc] at rot
  have path := rot.isPath_of_append_right (Walk.not_nil_of_ne ne)
  have sub := middle_in_span e
  rw [la,lb,Nat.add_sub_of_le ord] at sub
  have vertices : d.support.toFinset =
      (c.append a').reverse.support.toFinset ∪ b.support.toFinset := by
    rw [eq,vertices_append,vertices_append,vertices_reverse,vertices_append]
    ac_rfl
  refine ⟨_,path.reverse,?_,?_,?_⟩
  · exact subset_union_left.trans vertices.ge
  · exact vertices.le.trans (union_subset subset_union_left (sub.trans subset_union_right))
  · rw [eq,Walk.length_append,Walk.length_append,Walk.length_reverse,Walk.length_append,lb]
    omega

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {σ : ℕ}
    {a : ArmParams} {z : Anchored G F X a}

namespace ArmPiece

variable (d : ArmPiece z)

theorem long_arc (hu : u ∈ d.verts) (hv : v ∈ d.verts) (ne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support.toFinset ⊆ z.d.support.toFinset ∧
      z.d.support.toFinset ⊆ p.support.toFinset ∪ d.verts ∧
      z.d.length ≤ p.length + (d.hi-d.lo) := by
  obtain ⟨i,li,hi,eu⟩ := mem_walkSpan.mp hu
  obtain ⟨j,lj,hj,ev⟩ := mem_walkSpan.mp hv
  rcases le_total i j with h | h
  · obtain ⟨p,hp,sub,cov,len⟩ :=
      complementary_arc z.cycle h (hj.trans d.inRange) eu ev ne
    exact ⟨p,hp,sub,cov.trans (union_subset subset_union_left
      ((walkSpan_mono _ li hj).trans subset_union_right)),by omega⟩
  · obtain ⟨p,hp,sub,cov,len⟩ :=
      complementary_arc z.cycle h (hi.trans d.inRange) ev eu ne.symm
    refine ⟨p.reverse,hp.reverse,?_,?_,?_⟩
    · rwa [vertices_reverse]
    · rw [vertices_reverse]
      exact cov.trans (union_subset subset_union_left
        ((walkSpan_mono _ lj hi).trans subset_union_right))
    · rw [Walk.length_reverse]
      omega

omit [DecidableEq V] [Fintype V] in
theorem growth_arith {b width D C E : ℕ} (pos : 0 < b) (large : 40*b ≤ D)
    (short : 10*b*width ≤ D) (arc : D ≤ C+width) (ear : D/b ≤ E) :
    (3*b+1)*D ≤ 3*b*(E+C) := by
  have approx : D < (E+1)*b := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le ear)
  nlinarith only [large,short,approx,Nat.mul_le_mul_left b arc]

/-- A cheap exterior path through two distinct endpoints on the selected
piece would be a permitted improvement of the stable cycle. -/
theorem no_ear (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hu : u ∈ d.verts) (hv : v ∈ d.verts) (ne : u ≠ v)
    {q : G.Walk u v} (ext : Exterior z.d.support.toFinset q)
    (len : z.d.length/a.scale ≤ q.length)
    (cost : h F z.d.support.toFinset q.support.toFinset ≤ 4*a.w) :
    False := by
  obtain ⟨p,hp,sub,cov,arc⟩ := d.long_arc hu hv ne
  have scale := fit.scale
  have pos : 0 < a.scale := by omega
  have big := fit.large.trans z.length
  have room : 40 ≤ z.d.length / a.scale :=
    (Nat.le_div_iff_mul_le pos).mpr big
  have hc : (q.append p.reverse).IsCycle := by
    apply join_cycle ext.1 hp (by omega)
    intro w hq hp'
    exact ext.2 w hq (sub (List.mem_toFinset.mpr hp'))
  apply z.stable _ _ hc
  · rw [Walk.length_append,Walk.length_reverse]
    exact growth_arith pos big d.width arc len
  · rw [vertices_append,vertices_reverse]
    have left : z.marks \ (q.support.toFinset ∪ p.support.toFinset) ⊆ d.verts ∩ z.marks := by
      intro w hw
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hw
      have hd := (mem_union.mp (cov (z.marks_sub hm))).resolve_left (fun h => hn (mem_union_right _ h))
      exact mem_inter.mpr ⟨hd,hm⟩
    exact (card_le_card left).trans d.count
  · rw [vertices_append,vertices_reverse]
    have split := h_split F ∅ z.d.support.toFinset q.support.toFinset
    rw [empty_union] at split
    exact (h_mono F ∅ (union_subset subset_union_right (sub.trans subset_union_left))).trans
      (split.trans (Nat.add_le_add_left cost _))

end ArmPiece

end LargeTransversals.Upper

end

section

/-!
# Testing candidate starting intervals

A low-cost interval gives a long path starting at a specified point on
the short arc, with a tip just beyond it. A ball at that tip avoids each
other such path. Distinct balls are disjoint. The volume estimate needs
only one more reachable reference link.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {X R : Finset V} {a : ArmParams} {σ : ℕ} {z : Anchored G F X a}

namespace ArmPiece

/-- A path incident with the cycle at its start only. -/
structure Start (d : ArmPiece z) where
  x : V
  y : V
  p : G.Walk x y
  path : p.IsPath
  start : x ∈ d.verts
  unique : ∀ u ∈ p.support, u ∈ z.d.support.toFinset → u = x
  cost : h F z.d.support.toFinset p.support.toFinset ≤ a.f+a.s

/-- A start that already has the length needed for a profitable ear. -/
structure Probe (d : ArmPiece z) extends Start d where
  v : V
  edge : G.Adj y v
  long : z.d.length/a.scale ≤ p.length

variable {d : ArmPiece z}

namespace Start

variable (A : Start d)

def verts := A.p.support.toFinset

theorem x_mem : A.x ∈ A.verts := List.mem_toFinset.mpr A.p.start_mem_support

theorem y_mem : A.y ∈ A.verts := List.mem_toFinset.mpr A.p.end_mem_support

theorem connected : ConnectedOn G A.verts := walk_connectedOn _

theorem cheap : h F z.d.support.toFinset A.verts ≤ a.f+a.s := A.cost

end Start

namespace Probe

variable (A : Probe d)

def banned : Finset V := z.d.support.toFinset ∪ A.verts

noncomputable def ball : Finset V := costBall G F A.banned {A.v} a.w

/-- A cheap set joining the tip to a different start would close a long ear. -/
theorem no_bridge (fit : a.Fits (τ F) (Fintype.card V) σ)
    (B : Start d) (apart : Disjoint A.verts B.verts)
    (conn : ConnectedOn G (B.verts ∪ R)) (tip : A.v ∈ R)
    (avoid : Disjoint R A.banned)
    (cost : h F (A.banned ∪ B.verts) R ≤ 2*a.w) : False := by
  obtain ⟨q,hq,sq⟩ := conn.path (mem_union_right _ tip) (mem_union_left _ B.x_mem)
  have ds : Disjoint A.verts q.support.toFinset :=
    Disjoint.mono_right sq (disjoint_union_right.mpr
      ⟨apart,(disjoint_union_right.mp avoid).2.symm⟩)
  have path := split_path (e := A.edge) A.path hq ds
  have ne : A.x ≠ B.x := by
    intro h
    exact disjoint_left.mp apart A.x_mem (h.symm ▸ B.x_mem)
  apply d.no_ear fit A.start B.start ne (q := A.p.append (.cons A.edge q))
  · refine ⟨path,?_⟩
    intro u hu hd
    have h := List.mem_toFinset.mpr hu
    rw [split_vertices,mem_union] at h
    rcases h with h | h
    · exact Or.inl (A.unique _ (List.mem_toFinset.mp h) hd)
    rcases mem_union.mp (sq h) with h | h
    · exact Or.inr (B.unique _ (List.mem_toFinset.mp h) hd)
    · exact (disjoint_left.mp (disjoint_union_right.mp avoid).1 h hd).elim
  · rw [Walk.length_append]
    exact A.long.trans (Nat.le_add_right _ _)
  · rw [split_vertices]
    have sub : A.p.support.toFinset ∪ q.support.toFinset ⊆ (A.verts ∪ B.verts) ∪ R :=
      union_subset (subset_union_left.trans subset_union_left)
        (sq.trans (union_subset (subset_union_right.trans subset_union_left) subset_union_right))
    refine (h_mono F z.d.support.toFinset sub).trans ?_
    have split := h_split F z.d.support.toFinset (A.verts ∪ B.verts) R
    rw [← union_assoc] at split
    have lim := (h_union_le F z.d.support.toFinset A.verts B.verts).trans
      (Nat.add_le_add A.cheap B.cheap)
    have cheap := fit.cheap
    unfold banned at cost
    omega

theorem far (fit : a.Fits (τ F) (Fintype.card V) σ)
    (B : Start d) (apart : Disjoint A.verts B.verts) :
    Disjoint (costBall G F A.banned {A.v} (2*a.w)) B.verts := by
  apply Finset.disjoint_left.mpr
  intro u hu hb
  obtain ⟨R,cr,dr,touch,mem,cost⟩ := costBall_mem.mp hu
  obtain ⟨v,vr,hv⟩ := not_disjoint_iff.mp touch
  exact A.no_bridge fit B apart (B.connected.union cr (not_disjoint_iff.mpr ⟨u,hb,mem⟩))
    ((mem_singleton.mp hv) ▸ vr) dr ((h_anti F R subset_union_left).trans cost)

theorem volume (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (c : ∀ C ∈ F, ConnectedOn G C)
    (B : Start d) (apart : Disjoint A.verts B.verts)
    (joined : ¬ Separator G {A.v} B.verts A.banned) :
    a.w.choose 2 ≤ A.ball.card :=
  costBall_card int c joined (A.far fit B apart)

theorem disjoint (fit : a.Fits (τ F) (Fintype.card V) σ)
    (B : Probe d) (apart : Disjoint A.verts B.verts) : Disjoint A.ball B.ball := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨U,cu,du,hitU,mu,hu'⟩ := costBall_mem.mp hu
  obtain ⟨W,cw,dw,hitW,mw,hw'⟩ := costBall_mem.mp hv
  obtain ⟨x,hx,xv⟩ := not_disjoint_iff.mp hitU
  obtain ⟨y,hy,yv⟩ := not_disjoint_iff.mp hitW
  have overlap := cu.union cw (not_disjoint_iff.mpr ⟨u,mu,mw⟩)
  have wc : Disjoint W A.verts :=
    Disjoint.mono_left ((subset_costBall cw dw (not_disjoint_iff.mpr ⟨_,hy,yv⟩) hw').trans
      (costBall_mono (by omega))) (B.far fit A.toStart apart.symm)
  have avoid : Disjoint W A.banned :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mp dw).1,wc⟩
  apply A.no_bridge fit B.toStart apart (R := U ∪ W)
  · exact B.connected.adj overlap B.y_mem
      (mem_union_right _ ((mem_singleton.mp yv) ▸ hy)) B.edge
  · exact mem_union_left _ ((mem_singleton.mp xv) ▸ hx)
  · exact disjoint_union_left.mpr ⟨du,avoid⟩
  · have sub : B.banned ⊆ A.banned ∪ B.verts :=
      union_subset (subset_union_left.trans subset_union_left) subset_union_right
    rw [two_mul]
    exact (h_union_le _ _ _ _).trans (Nat.add_le_add
      ((h_anti F U subset_union_left).trans hu') ((h_anti F W sub).trans hw'))

end Probe
end ArmPiece

end LargeTransversals.Upper

end

section

/-! # Spacing and ordering the selected contacts on the opened member -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {X : Finset V} {a : ArmParams} {σ : ℕ} {z : Anchored G F X a}

/-- The cheap links, with a large subcollection in a common short piece. -/
structure ArmBatch (z : Anchored G F X a) (σ : ℕ) where
  P : Finset V
  mem : P ∈ F
  miss : Disjoint z.d.support.toFinset P
  t : Track G P σ
  L : Linkage G z.d.support.toFinset P a.p
  cheap : ∀ i, h F ∅ (L.link i).verts ≤ a.f
  arc : ArmPiece z
  B : Finset (Fin a.p)
  many : a.q+a.bad+2 ≤ B.card
  locate : ∀ i ∈ B, (L.link i).x ∈ arc.verts

namespace ArmBatch

variable (b : ArmBatch z σ) {i j : Fin a.p}

def pos (i : Fin a.p) := b.t.idx (b.L.link i).y

def width (_b : ArmBatch z σ) := z.d.length/a.scale

def row (i : Fin a.p) := b.t.span (b.pos i+1) (b.pos i+b.width)

def full (i : Fin a.p) := (b.L.link i).verts ∪ b.row i

def tip (i : Fin a.p) := b.t.p.getVert (b.pos i+b.width+1)

theorem pos_eq (i : Fin a.p) : b.t.p.getVert (b.pos i) = (b.L.link i).y :=
  b.t.getVert_idx (b.L.link i).hy

theorem pos_le (i : Fin a.p) : b.pos i ≤ b.t.p.length := b.t.idx_le (b.L.link i).hy

theorem pos_inj : Function.Injective b.pos := by
  intro i j e
  exact b.L.y_injective (b.t.idx_inj (b.L.link i).hy (b.L.link j).hy e)

theorem separated (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B) (lt : b.pos i < b.pos j) :
    z.d.length ≤ 2*(b.pos j-b.pos i) := by
  have ne : i ≠ j := fun eq => lt.ne (congrArg b.pos eq)
  have dis := b.L.disjoint ne
  obtain ⟨p,hp,sub,_,long⟩ := b.arc.long_arc (b.locate _ hi) (b.locate _ hj) (Link.x_ne dis)
  have ds : Disjoint (b.L.link i).reverse.verts (b.L.link j).reverse.verts := by
    rwa [Link.verts_reverse,Link.verts_reverse]
  have ext := Link.across_exterior ds b.miss.symm hp sub
  have len := Link.across_long (l := (b.L.link i).reverse) (r := (b.L.link j).reverse)
    b.miss.symm p
  obtain ⟨q,hq,eq⟩ := b.t.line.segment_of_lt lt (b.pos_le j) (b.pos_eq i) (b.pos_eq j)
  have tight := hq.2.2 _ ext len
  have bound := (Link.length_across (b.L.link i).reverse (b.L.link j).reverse p).symm.le.trans tight
  change (b.L.link i).p.reverse.length + p.length + (b.L.link j).p.reverse.length ≤ q.length + σ at bound
  rw [eq] at bound
  have defle := fit.deficit.trans z.length
  have short := b.arc.short fit
  omega

theorem spaced (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B) (ne : i ≠ j) :
    z.d.length ≤ 2 * Nat.dist (b.pos i) (b.pos j) := by
  rcases lt_or_gt_of_ne (b.pos_inj.ne ne) with lt | gt
  · rw [Nat.dist_eq_sub_of_le lt.le]
    exact b.separated fit hi hj lt
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le gt.le]
    exact b.separated fit hj hi gt

theorem width_low (fit : a.Fits (τ F) (Fintype.card V) σ) : 40 ≤ b.width :=
  (Nat.le_div_iff_mul_le (lt_of_lt_of_le (by decide) fit.scale)).mpr (fit.large.trans z.length)

theorem width_high (fit : a.Fits (τ F) (Fintype.card V) σ) : 8*b.width ≤ z.d.length :=
  (Nat.mul_le_mul_right b.width fit.scale).trans (Nat.mul_div_le _ _)

theorem gap (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B) (lt : b.pos i < b.pos j) :
    b.pos i+b.width+1 < b.pos j := by
  have sep := b.separated fit hi hj lt
  have w := b.width_high fit
  have hw := b.width_low fit
  omega

theorem row_subset (i : Fin a.p) : b.row i ⊆ b.P := b.t.span_subset _ _

theorem no_contact (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B) (room : b.pos j+b.width ≤ b.t.p.length) :
    Disjoint (b.L.link i).verts (b.row j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have eq := (b.L.link i).right v (b.row_subset j hv') (Link.mem_verts.mp hv)
  subst v
  obtain ⟨_,lo,up⟩ := (b.t.mem_span_iff room).mp hv'
  change b.pos j+1 ≤ b.pos i at lo
  change b.pos i ≤ b.pos j+b.width at up
  have := b.gap fit hj hi lo
  omega

theorem rows_apart (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B)
    (roomi : b.pos i+b.width ≤ b.t.p.length)
    (roomj : b.pos j+b.width ≤ b.t.p.length) (ne : i ≠ j) :
    Disjoint (b.row i) (b.row j) := by
  rcases lt_or_gt_of_ne (b.pos_inj.ne ne) with lt | gt
  · have := b.gap fit hi hj lt
    exact b.t.span_disjoint _ (by omega) roomj
  · have := b.gap fit hj hi gt
    exact (b.t.span_disjoint _ (by omega) roomi).symm

theorem full_apart (fit : a.Fits (τ F) (Fintype.card V) σ)
    (hi : i ∈ b.B) (hj : j ∈ b.B)
    (roomi : b.pos i+b.width ≤ b.t.p.length)
    (roomj : b.pos j+b.width ≤ b.t.p.length) (ne : i ≠ j) :
    Disjoint (b.full i) (b.full j) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨b.L.disjoint ne,b.no_contact fit hi hj roomj⟩,
    disjoint_union_right.mpr
      ⟨(b.no_contact fit hj hi roomi).symm,b.rows_apart fit hi hj roomi roomj ne⟩⟩

/-- A candidate start retains the link and the whole closed interval from
its endpoint up to the last vertex of the row. -/
theorem full_eq (i : Fin a.p) :
    b.full i = (b.L.link i).verts ∪ b.t.span (b.pos i) (b.pos i+b.width) := by
  rw [b.t.span_split le_rfl (Nat.le_add_right (b.pos i) b.width)]
  have start : b.t.span (b.pos i) (b.pos i) = {(b.L.link i).y} := by
    rw [Track.span,walkSpan_singleton,b.pos_eq]
  rw [start,← union_assoc,union_eq_left.mpr (singleton_subset_iff.mpr (b.L.link i).y_mem)]
  rfl

theorem full_cost (i : Fin a.p) (small : h F z.d.support.toFinset (b.row i) ≤ a.s) :
    h F z.d.support.toFinset (b.full i) ≤ a.f+a.s :=
  (h_union_le F _ _ _).trans (Nat.add_le_add
    ((h_anti F _ (empty_subset _)).trans (b.cheap i)) small)

end ArmBatch

end LargeTransversals.Upper

end

section

/-!
# Counting low-cost starting intervals

One extreme link is a reference for all the tests. The undeleted
remainder of the track joins every tested tip to that link. No estimate
on the cost of the whole intervening gap is needed.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {X : Finset V} {a : ArmParams} {σ : ℕ} {z : Anchored G F X a}

namespace ArmBatch

variable (b : ArmBatch z σ) {i j : Fin a.p}

def reference (hj : j ∈ b.B) : ArmPiece.Start b.arc where
  x := (b.L.link j).x
  y := (b.L.link j).y
  p := (b.L.link j).p
  path := (b.L.link j).isPath
  start := b.locate j hj
  unique u hu hd := (b.L.link j).left u hd hu
  cost := ((h_anti F (b.L.link j).verts (empty_subset _)).trans (b.cheap j)).trans
    (Nat.le_add_right _ _)

theorem make_probe (hi : i ∈ b.B) (room : b.pos i+b.width < b.t.p.length)
    (small : h F z.d.support.toFinset (b.row i) ≤ a.s) :
    ∃ A : ArmPiece.Probe b.arc, A.verts = b.full i ∧ A.v = b.tip i := by
  obtain ⟨q,hq,verts,len⟩ := b.t.slice (Nat.le_add_right _ b.width) room.le (b.pos_eq i) rfl
  have sub : q.support.toFinset ⊆ b.P := verts.le.trans (b.t.span_subset _ _)
  have path : ((b.L.link i).p.append q).IsPath := by
    apply join_path (b.L.link i).isPath hq
    intro v hv hv'
    exact (b.L.link i).right v (sub (List.mem_toFinset.mpr hv')) hv
  have eq : ((b.L.link i).p.append q).support.toFinset = b.full i := by
    rw [vertices_append,verts,b.full_eq]
    rfl
  have only : ∀ u ∈ ((b.L.link i).p.append q).support, u ∈ z.d.support.toFinset →
      u = (b.L.link i).x := by
    intro u hu hd
    rcases (Walk.mem_support_append_iff _ _).mp hu with h | h
    · exact (b.L.link i).left u hd h
    · exact (disjoint_left.mp b.miss hd (sub (List.mem_toFinset.mpr h))).elim
  have cheap : h F z.d.support.toFinset ((b.L.link i).p.append q).support.toFinset ≤
      a.f + a.s := by rw [eq]; exact b.full_cost i small
  have long : b.width ≤ ((b.L.link i).p.append q).length := by
    rw [Walk.length_append,len]
    omega
  exact ⟨⟨⟨_,_,_,path,b.locate _ hi,only,cheap⟩,b.tip i,b.t.p.adj_getVert_succ room,long⟩,eq,rfl⟩

/-- The part of the track from the tip through the reference contact
misses the entire tested path and the cycle. -/
theorem suffix_avoids (_lt : b.pos i+b.width+1 ≤ b.pos j) :
    Disjoint (b.t.span (b.pos i+b.width+1) (b.pos j))
      (z.d.support.toFinset ∪ b.full i) := by
  have sub := b.t.span_subset (b.pos i+b.width+1) (b.pos j)
  rw [b.full_eq]
  refine disjoint_union_right.mpr ⟨Disjoint.mono_left sub b.miss.symm,
    disjoint_union_right.mpr ⟨?_,(b.t.span_disjoint _ (Nat.lt_succ_self _) (b.pos_le j)).symm⟩⟩
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have eq := (b.L.link i).right v (sub hv) (Link.mem_verts.mp hv')
  subst v
  have lo := ((b.t.mem_span_iff (b.pos_le j)).mp hv).2.1
  change b.pos i+b.width+1 ≤ b.pos i at lo
  omega

theorem joined_reference (hj : j ∈ b.B) (lt : b.pos i+b.width+1 ≤ b.pos j)
    {A : ArmPiece.Probe b.arc} (verts : A.verts = b.full i) (tip : A.v = b.tip i) :
    ¬ Separator G {A.v} (b.reference hj).verts A.banned := by
  have left : b.t.p.getVert (b.pos i+b.width+1) = A.v := tip.symm
  obtain ⟨p,_,eq,_⟩ := b.t.slice lt (b.pos_le j) left (b.pos_eq j)
  refine not_separator_iff.mpr
    ⟨_,mem_singleton_self _,_,(b.reference hj).y_mem,p,?_⟩
  change Disjoint p.support.toFinset (z.d.support.toFinset ∪ A.verts)
  rw [eq,verts]
  exact b.suffix_avoids lt

theorem volume_low (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ C ∈ F, ConnectedOn G C)
    (hi : i ∈ b.B) (hj : j ∈ b.B) (lt : b.pos i < b.pos j)
    {A : ArmPiece.Probe b.arc} (verts : A.verts = b.full i) (tip : A.v = b.tip i) :
    a.w.choose 2 ≤ A.ball.card := by
  have gap := b.gap fit hi hj lt
  have ne : i ≠ j := fun e => lt.ne (congrArg b.pos e)
  have room := gap.le.trans (b.pos_le j)
  have apart : Disjoint A.verts (b.reference hj).verts := by
    rw [verts]
    exact disjoint_union_left.mpr ⟨b.L.disjoint ne,(b.no_contact fit hj hi (by omega)).symm⟩
  exact A.volume fit int conn (b.reference hj) apart (b.joined_reference hj gap.le verts tip)

/-- Too many low-cost rows would pack more disjoint balls than the graph
can contain. -/
theorem low_count (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ C ∈ F, ConnectedOn G C)
    (hj : j ∈ b.B) (W : Finset (Fin a.p)) (sub : W ⊆ b.B)
    (lt : ∀ i ∈ W, b.pos i < b.pos j)
    (low : ∀ i ∈ W, h F z.d.support.toFinset (b.row i) ≤ a.s) :
    W.card < a.bad := by
  have room (i : W) : b.pos i.val+b.width < b.t.p.length :=
    lt_of_lt_of_le (lt_trans (Nat.lt_succ_self _) (b.gap fit (sub i.property) hj
      (lt _ i.property))) (b.pos_le j)
  choose A verts tip using fun i : W => b.make_probe (sub i.property) (room i) (low _ i.property)
  have dis : (↑(univ : Finset W) : Set _).PairwiseDisjoint (fun i => (A i).ball) := by
    intro i _ k _ ne
    apply (A i).disjoint fit (A k)
    rw [verts,verts]
    exact b.full_apart fit (sub i.property) (sub k.property) (room i).le (room k).le
      (fun eq => ne (Subtype.ext eq))
  have count := card_le_univ (univ.biUnion fun i => (A i).ball)
  rw [card_biUnion dis] at count
  have sum := (sum_le_sum (s := (univ : Finset W)) fun i _ =>
    b.volume_low fit int conn (sub i.property) hj (lt _ i.property) (verts i) (tip i)).trans count
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at sum
  by_contra! big
  exact fit.balls.not_ge ((Nat.mul_le_mul_right _ big).trans sum)

end ArmBatch

end LargeTransversals.Upper

end

section

/-! # Selecting and trimming the high-cost intervals -/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {S X : Finset V} {a : ArmParams} {σ : ℕ} {z : Anchored G F X a}

/-- An interval of cost at least s has a prefix of cost exactly s. -/
theorem trim_span {x y : V} (p : G.Walk x y) {l r s : ℕ}
    (ord : l ≤ r) (pos : 1 ≤ s) (high : s ≤ h F S (walkSpan p l r)) :
    ∃ u, l ≤ u ∧ u ≤ r ∧ h F S (walkSpan p l u) = s := by
  induction r, ord using Nat.le_induction with
  | base =>
    have low := h_le_card F S (walkSpan p l l)
    rw [walkSpan_singleton,card_singleton] at low
    exact ⟨l,le_rfl,le_rfl,le_antisymm
      (by rw [walkSpan_singleton]; exact low.trans pos) high⟩
  | succ r hle ih =>
    by_cases prev : s ≤ h F S (walkSpan p l r)
    · obtain ⟨u,hl,hr,eq⟩ := ih prev
      exact ⟨u,hl,hr.trans (Nat.le_succ _),eq⟩
    · refine ⟨r+1,hle.trans (Nat.le_succ _),le_rfl,le_antisymm ?_ high⟩
      rw [walkSpan_step p hle]
      exact (h_insert_le _ _ _ _).trans (by omega)

namespace ArmBatch

variable (b : ArmBatch z σ) {i : Fin a.p}

structure Good (i : Fin a.p) : Prop where
  mem : i ∈ b.B
  left : z.d.length ≤ 2*b.pos i
  right : z.d.length ≤ 2*(b.t.p.length-b.pos i)
  room : b.pos i+b.width < b.t.p.length
  high : a.s < h F z.d.support.toFinset (b.row i)

/-- Discard the two extremes so the artificial closing edge is never
inside a chosen interval. The remaining low-cost rows form a small set. -/
theorem good_indices (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ C ∈ F, ConnectedOn G C) :
    ∃ f : Fin a.q ↪ Fin a.p, ∀ i, b.Good (f i) := by
  have many := b.many
  have nonempty : b.B.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,hu,lo⟩ := exists_min_image b.B b.pos nonempty
  obtain ⟨v,hv,up⟩ := exists_max_image b.B b.pos nonempty
  let C := (b.B.erase u).erase v
  have sub : C ⊆ b.B := (erase_subset _ _).trans (erase_subset _ _)
  have clo : ∀ i ∈ C, b.pos u < b.pos i := by
    intro i hi
    exact lt_of_le_of_ne (lo i (sub hi))
      (b.pos_inj.ne (mem_erase.mp (mem_erase.mp hi).2).1.symm)
  have cup : ∀ i ∈ C, b.pos i < b.pos v := fun i hi =>
    lt_of_le_of_ne (up i (sub hi)) (b.pos_inj.ne (mem_erase.mp hi).1)
  let W := C.filter fun i => h F z.d.support.toFinset (b.row i) ≤ a.s
  have cc : b.B.card - 2 ≤ C.card := by
    have h₁ : b.B.card - 1 ≤ (b.B.erase u).card := pred_card_le_card_erase
    have h₂ : (b.B.erase u).card - 1 ≤ C.card := pred_card_le_card_erase
    omega
  have low := b.low_count fit int conn hv W ((filter_subset _ _).trans sub)
    (fun i hi => cup i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have count : a.q ≤ (C \ W).card := by
    rw [card_sdiff_of_subset (filter_subset _ _ : W ⊆ C)]
    change a.q ≤ C.card - W.card
    omega
  obtain ⟨D,sd,eq⟩ := exists_subset_card_eq count
  refine ⟨(D.orderEmbOfFin eq).toEmbedding,fun i => ?_⟩
  let j := D.orderEmbOfFin eq i
  have hj : j ∈ C \ W := sd (D.orderEmbOfFin_mem eq i)
  obtain ⟨hc,hw⟩ := mem_sdiff.mp hj
  have hb := sub hc
  have first := b.separated fit hu hb (clo _ hc)
  have last := b.separated fit hb hv (cup _ hc)
  have room := b.gap fit hb hv (cup _ hc)
  have bound := b.pos_le v
  change b.Good j
  exact ⟨hb,by omega,by omega,by omega,
    lt_of_not_ge (fun h => hw (mem_filter.mpr ⟨hc,h⟩))⟩

theorem trim_good (fit : a.Fits (τ F) (Fintype.card V) σ) (good : b.Good i) :
    ∃ u, b.pos i < u ∧ u < b.t.p.length ∧ a.scale*(u-b.pos i) ≤ z.d.length ∧
      h F z.d.support.toFinset (b.t.span (b.pos i+1) u) = a.s := by
  have wide := b.width_low fit
  obtain ⟨u,lo,hi,eq⟩ := trim_span (l := b.pos i+1) (r := b.pos i+b.width)
    b.t.p (by omega) fit.positive good.high.le
  have small : u-b.pos i ≤ b.width := by omega
  exact ⟨u,lo,hi.trans_lt good.room,
    (Nat.mul_le_mul_left a.scale small).trans (Nat.mul_div_le _ _),eq⟩

include b in
theorem select (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (conn : ∀ C ∈ F, ConnectedOn G C) :
    Nonempty (Arms G F X σ a) := by
  obtain ⟨f,good⟩ := b.good_indices fit int conn
  choose last lo up small cost using fun i => b.trim_good fit (good i)
  let L : Linkage G z.d.support.toFinset b.P a.q :=
    ⟨fun i => b.L.link (f i),fun _ _ ne => b.L.disjoint (f.injective.ne ne)⟩
  exact ⟨{
    toAnchored := z
    P := b.P
    mem := b.mem
    miss := b.miss
    t := b.t
    links := L
    linkCost := fun i => b.cheap (f i)
    lo := b.arc.lo
    hi := b.arc.hi
    ordered := b.arc.ordered
    inRange := b.arc.inRange
    pieceWidth := b.arc.width
    pieceMarks := b.arc.count
    locate := fun i => b.locate _ (good i).mem
    rootPos := fun i => b.pos (f i)
    last := last
    root_eq := fun i => b.pos_eq (f i)
    left := fun i => (good i).left
    right := fun i => (good i).right
    spaced := fun i j ne => b.spaced fit (good i).mem (good j).mem (f.injective.ne ne)
    bounds := fun i => ⟨lo i,up i,small i⟩
    costs := cost }⟩

end ArmBatch

/-- Initial system of links with costly following intervals, using a
cheap-link theorem for the chosen marked cycle and missed member. -/
theorem arms_of_links (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (defi : ∀ A ∈ F, Deficit G A σ) (hit : Hits 1 F X)
    (flow : ∀ (x : V) (d : G.Walk x x), d.IsCycle → Marked G d.support.toFinset X a.r →
      ∀ P ∈ F, Disjoint d.support.toFinset P →
      ∃ L : Linkage G d.support.toFinset P a.p, ∀ i, h F ∅ (L.link i).verts ≤ a.f) :
    Nonempty (Arms G F X σ a) := by
  obtain ⟨z⟩ := anchored_exists fit int defi hit
  obtain ⟨P,mem,miss⟩ := z.missed fit
  obtain ⟨t⟩ := (defi P mem).track
  obtain ⟨L,cheap⟩ := flow _ _ z.cycle z.marked P mem miss
  obtain ⟨arc,B,many,locate⟩ := z.popular fit L
  let b : ArmBatch z σ := ⟨P,mem,miss,t,L,cheap,arc,B,many,locate⟩
  exact b.select fit int (fun _ h => (defi _ h).connectedOn)

end LargeTransversals.Upper

end

section

/-!
# A stable marked cycle with many short intervals of specified cost

This file connects the finite cheap-link bound to the interval construction.
The remaining numerical hypotheses are the displayed inequalities of
ArmParams.Fits and FlowFits.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {X : Finset V} {σ : ℕ} {a : ArmParams}

namespace Arms

variable (z : Arms G F X σ a) {i j : Fin a.q}

def fragment : ArmPiece z.toAnchored :=
  ⟨z.lo,z.hi,z.ordered,z.inRange,z.pieceWidth,z.pieceMarks⟩

theorem marked : Marked G z.d.support.toFinset X a.r := z.toAnchored.marked

theorem length : a.r ≤ z.d.length := z.toAnchored.length

theorem root_idx (i : Fin a.q) : z.t.idx (z.links.link i).y = z.rootPos i := by
  rw [← z.root_eq,z.t.idx_getVert (z.root_bound i).le]

theorem root_inj : Function.Injective z.rootPos := by
  intro i j e
  apply z.links.y_injective
  exact (z.root_eq i).symm.trans ((congrArg z.t.p.getVert e).trans (z.root_eq j))

/-- Separation across the protected closing edge. -/
theorem across_end (i j : Fin a.q) :
    z.d.length ≤ 2*(z.t.p.length+1-Nat.dist (z.rootPos i) (z.rootPos j)) := by
  have l := z.left i
  have r := z.left j
  have i' := z.root_bound i
  have j' := z.root_bound j
  unfold Nat.dist
  omega

theorem before (fit : a.Fits (τ F) (Fintype.card V) σ)
    (lt : z.rootPos i < z.rootPos j) : z.last i < z.rootPos j := by
  have ne : i ≠ j := fun eq => lt.ne (congrArg z.rootPos eq)
  have sep := z.spaced _ _ ne
  rw [Nat.dist_eq_sub_of_le lt.le] at sep
  have wide := (Nat.mul_le_mul_right _ fit.scale).trans (z.bounds i).2.2
  omega

theorem intervals_apart (fit : a.Fits (τ F) (Fintype.card V) σ) :
    Pairwise fun i j => Disjoint (z.interval i) (z.interval j) := by
  intro i j ne
  rcases lt_or_gt_of_ne (z.root_inj.ne ne) with lt | gt
  · exact z.t.span_disjoint _ (Nat.lt_succ_of_lt (z.before fit lt)) (z.bounds j).2.1.le
  · exact (z.t.span_disjoint _ (Nat.lt_succ_of_lt (z.before fit gt)) (z.bounds i).2.1.le).symm

theorem root_notMem (fit : a.Fits (τ F) (Fintype.card V) σ) (i j : Fin a.q) :
    (z.links.link i).y ∉ z.interval j := by
  intro h
  obtain ⟨_,lo,up⟩ := (z.t.mem_span_iff (z.bounds j).2.1.le).mp h
  rw [z.root_idx] at lo up
  exact (z.before fit lo).not_ge up

theorem links_off (fit : a.Fits (τ F) (Fintype.card V) σ) (i j : Fin a.q) :
    Disjoint (z.links.link i).verts (z.interval j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hj
  have eq := (z.links.link i).right v (z.interval_subset _ hj) (Link.mem_verts.mp hv)
  exact z.root_notMem fit i j (eq ▸ hj)

theorem interval_off (i : Fin a.q) : Disjoint (z.interval i) z.d.support.toFinset :=
  Disjoint.mono_left (z.interval_subset i) z.miss.symm

theorem first_mem (i : Fin a.q) : z.t.p.getVert (z.rootPos i+1) ∈ z.interval i :=
  walkSpan_getVert _ le_rfl (z.bounds i).1

theorem first_edge (i : Fin a.q) :
    G.Adj (z.links.link i).y (z.t.p.getVert (z.rootPos i+1)) := by
  rw [← z.root_eq]
  exact z.t.p.adj_getVert_succ (z.root_bound i)

theorem endpoints_off (i : Fin a.q) : z.t.x ∉ z.interval i ∧ z.t.y ∉ z.interval i := by
  have hx : z.t.idx z.t.x = 0 := by
    simpa only [Walk.getVert_zero] using z.t.idx_getVert (Nat.zero_le _)
  have hy : z.t.idx z.t.y = z.t.p.length := by
    simpa only [Walk.getVert_length] using z.t.idx_getVert le_rfl
  have endLt := (z.bounds i).2.1
  constructor
  · intro h
    have lo := ((z.t.mem_span_iff endLt.le).mp h).2.1
    omega
  · intro h
    have hi := ((z.t.mem_span_iff endLt.le).mp h).2.2
    omega

/-- Cost of the entire initial segment, including its root. -/
theorem row_cost (i : Fin a.q) :
    h F z.d.support.toFinset (z.t.span (z.rootPos i) (z.last i)) ≤ a.s + 1 := by
  rw [z.t.span_split le_rfl (z.bounds i).1.le]
  have start : z.t.span (z.rootPos i) (z.rootPos i) = {(z.links.link i).y} := by
    rw [Track.span,walkSpan_singleton,z.root_eq]
  rw [start,singleton_union]
  exact (h_insert_le _ _ _ _).trans (Nat.add_le_add_right (z.costs i).le _)

/-- The long complementary arc with the exact containment needed by a later
system of disjoint connections on the short piece. -/
theorem long_arc {u v : V} (hu : u ∈ z.piece) (hv : v ∈ z.piece) (ne : u ≠ v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.support.toFinset ⊆ z.d.support.toFinset ∧
      z.d.support.toFinset ⊆ p.support.toFinset ∪ z.piece ∧
      z.d.length ≤ p.length + (z.hi-z.lo) :=
  z.fragment.long_arc hu hv ne

theorem no_ear (fit : a.Fits (τ F) (Fintype.card V) σ)
    {u v : V} (hu : u ∈ z.piece) (hv : v ∈ z.piece) (ne : u ≠ v)
    {q : G.Walk u v} (ext : Exterior z.d.support.toFinset q)
    (len : z.d.length/a.scale ≤ q.length)
    (cost : h F z.d.support.toFinset q.support.toFinset ≤ 4*a.w) :
    False := z.fragment.no_ear fit hu hv ne ext len cost

theorem length_upper {ℓ : ℕ} (fit : a.Fits (τ F) (Fintype.card V) σ)
    (int : Intersecting F) (minX : Minimum 1 (τ F) F X)
    (defi : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (marks : τ F ≤ 6000*a.r) (small : 10^9*Fintype.card V < (τ F)^3) :
    τ F * z.d.length ≤ 4*ℓ :=
  (TwoOn.of_cycle z.cycle).marked_circumference ⟨_,z.mem,z.miss.symm⟩ z.marked
    int minX defi size marks small z.cycle (Subset.rfl) (fit.deficit.trans z.length)

end Arms

section Construction
variable {U : Type} [DecidableEq U] [Fintype U] {H : SimpleGraph U} {A : Set (Finset U)}
  {Y : Finset U} {t ℓ : ℕ} {ε c : ℝ}

/-- Finite initial-interval theorem. -/
theorem arms (rail : Rail.Three ε c)
    (fit : a.Fits (τ A) (Fintype.card U) σ)
    (flow : FlowFits (τ A) (Fintype.card U) ℓ σ a.r a.p a.f t ε c)
    (int : Intersecting A) (minY : Minimum 1 (τ A) A Y)
    (defi : ∀ P ∈ A, Deficit H P σ) (size : ∀ P ∈ A, P.card ≤ ℓ+1) :
    Nonempty (Arms H A Y σ a) :=
  arms_of_links fit int defi minY.1 (low_cost_links rail int minY defi size flow)

theorem arms_exact (rail : Rail.Three ε c)
    (fit : a.Fits (τ A) (Fintype.card U) 0)
    (flow : FlowFits (τ A) (Fintype.card U) (Fintype.card U) 0 a.r a.p a.f t ε c)
    (int : Intersecting A) (minY : Minimum 1 (τ A) A Y)
    (defi : ∀ P ∈ A, Deficit H P 0) :
    Nonempty (Arms H A Y 0 a) :=
  arms_of_links fit int defi minY.1 (low_cost_links_exact rail int minY defi flow)

end Construction

end LargeTransversals.Upper

end

section

/-! # Numerical reduction to the search theorem and the ordered detours theorem -/

namespace LargeTransversals.Upper

open SimpleGraph Finset Filter Pairs

namespace ArmNumbers

variable {k n L scale : ℕ} {ξ c : ℝ}

theorem standard (k scale : ℕ) :
    Search.Standard k scale (params k (Search.logK k) scale) :=
  ⟨rfl,rfl,rfl,le_rfl,rfl,rfl,rfl⟩

theorem Enough.flow (e : Enough k n L scale) (room : Room k n L)
    (coef : 1 ≤ (L:ℝ)*c) (kn : k ≤ n) :
    FlowFits k n n 0 (params k L scale).r (params k L scale).p (params k L scale).f
      (k/L^15) (1/8) c :=
  ⟨e.supply (m := 15) (by decide),e.narrow,e.half,e.budget,e.p_volume,e.k_r,
    e.small_volume,e.long room coef kn⟩

/-- A single threshold works for every graph order in the desired range. -/
theorem eventually_fits (pos : 0 < ξ) (depth : 8 ≤ scale) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → (n:ℝ) ≤ (k:ℝ)^(2+Search.a ξ) →
      ∃ (b : ArmParams) (t : ℕ), b.Fits k n 0 ∧ Search.Standard k scale b ∧
        FlowFits k n n 0 b.r b.p b.f t (1/8) c := by
  filter_upwards [eventually_enough pos depth hc] with k e n kn ord
  obtain ⟨ok,r,h⟩ := e n ord
  exact ⟨_,_,ok.fits,standard _ _,ok.flow r h kn⟩

end ArmNumbers

/-- Given the ordered detour theorem and the exclusion of a search instance,
there is no large transversal with order at most the stated power of k. -/
theorem no_small (rail : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ Rail.Three ε c)
    (no : Search.NoArms.{0}) (ξ : ℝ) (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)), τ F = k → Intersecting F →
      (∀ A ∈ F, Deficit G A 0) → (Fintype.card V : ℝ) ≤ (k:ℝ)^(2+Search.a ξ) → False := by
  obtain ⟨c,hc,three⟩ := rail (1/8) (by norm_num)
  obtain ⟨scale,depth,search⟩ := no ξ pos small
  filter_upwards [search,ArmNumbers.eventually_fits pos depth hc] with k search' num
  intro V _ _ G F eq int defi order
  subst k
  obtain ⟨X,minX⟩ := τ_minimum int.empty_notMem
  obtain ⟨b,t,fit,standard,flow⟩ := num (Fintype.card V) (τ_le_univ int.empty_notMem) order
  obtain ⟨z⟩ := arms_exact three fit flow int minX defi
  have len := z.length_upper (ℓ := Fintype.card V) fit int minX defi
    (fun A _ => (card_le_univ A).trans (Nat.le_succ _)) flow.marks flow.small
  exact search' G F X b rfl order int defi minX fit standard z
    (len.trans (Nat.mul_le_mul_right _ (by decide)))

end LargeTransversals.Upper

end
