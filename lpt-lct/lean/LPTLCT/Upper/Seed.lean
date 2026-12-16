module

public import LPTLCT.Upper.ArmEstimates
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

section

/-!
# Packing cost balls when there is no seed cycle

The ball of each arm is measured after deleting its own prefix and the
common base. An intersection supplies a second path to the prefix tip.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {m : ℕ} {R : Finset V}

namespace SeedFan

variable (s : SeedFan G F m) {i j : Fin m}

theorem dis_T (ne : i ≠ j) : Disjoint (s.arm i).T (s.arm j).T :=
  Disjoint.mono (s.arm i).Tsub (s.arm j).Tsub (s.apart ne)

theorem tail_disjoint (i j : Fin m) : Disjoint (s.arm j).tail (s.arm i).S := by
  by_cases e : i = j
  · subst j
    exact (s.arm i).tail_S
  exact disjoint_union_right.mpr ⟨(s.arm j).away,
    Disjoint.mono (s.arm j).tail_sub (s.arm i).Tsub (s.apart (Ne.symm e))⟩

theorem tail_high (i j : Fin m) : 2*m < h F (s.arm i).S (s.arm j).tail := by
  have high := (s.arm j).high
  have cost := h_delete F s.I (s.arm i).T (s.arm j).tail
  rw [(s.arm i).costT] at cost
  unfold SeedArm.S
  omega

/-- Each successor can reach all the others in its own deleted graph. -/
theorem join_successors (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (i j : Fin m) : ¬ Separator G {(s.arm i).v} {(s.arm j).v} (s.arm i).S := by
  obtain ⟨A,fa,sa,ta⟩ := exists_touching_of_pos (Nat.zero_le _ |>.trans_lt (s.tail_high i i))
  obtain ⟨B,fb,sb,tb⟩ := exists_touching_of_pos (Nat.zero_le _ |>.trans_lt (s.tail_high i j))
  have ca := (c A fa).union (s.arm i).tail_conn ta
  have cb := (c B fb).union (s.arm j).tail_conn tb
  have cc := ca.union cb (fun h => int _ fa _ fb
    (Disjoint.mono subset_union_left subset_union_left h))
  obtain ⟨p,hp⟩ := cc _ (mem_union_left _ (mem_union_right _ (s.arm i).next_mem))
    _ (mem_union_right _ (mem_union_right _ (s.arm j).next_mem))
  exact not_separator_iff.mpr ⟨_,mem_singleton_self _,_,mem_singleton_self _,p,
    Disjoint.mono_left hp (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨sa,s.tail_disjoint i i⟩,
       disjoint_union_left.mpr ⟨sb,s.tail_disjoint i j⟩⟩)⟩

/-- Close one prefix and its exit edge by a path through the base, a
different prefix, and a cheap connected set R. Only the first prefix has
to be avoided by R. -/
theorem close_contact (hm : 2 ≤ m) (ne : i ≠ j)
    (conn : ConnectedOn G R) (start : (s.arm i).v ∈ R)
    (dis : Disjoint R (s.arm i).T)
    (touch : ¬ Disjoint R (s.arm j).T ∨ (s.arm j).v ∈ R)
    (cheap : h F ((s.arm i).S ∪ (s.arm j).T) R ≤ 3*m) :
    HasSeed G F m := by
  let a := s.arm i
  let b := s.arm j
  have base : ConnectedOn G (s.I ∪ b.T) :=
    s.conn.union b.conn (not_disjoint_iff.mpr ⟨_,b.x_mem,b.x_T⟩)
  have back : ConnectedOn G ((s.I ∪ b.T) ∪ R) := by
    rcases touch with hit | next
    · exact base.union conn (fun hd => hit (Disjoint.mono_right subset_union_right hd.symm))
    · exact base.adj conn (mem_union_right _ b.u_T) next b.e
  obtain ⟨q,hq,sq⟩ := back.path (mem_union_left _ (mem_union_left _ a.x_mem))
    (mem_union_right _ start)
  have hc : ((a.p.concat a.e).append q.reverse).IsCycle := by
    apply join_cycle a.path hq (hm.trans a.path_length)
    intro z hz hz'
    have hz0 := List.mem_toFinset.mpr hz
    rw [a.path_verts] at hz0
    rcases mem_union.mp hz0 with ht | h
    · rcases mem_union.mp (sq (List.mem_toFinset.mpr hz')) with h | hr
      · rcases mem_union.mp h with hi | hb
        · exact Or.inl (a.first z (List.mem_toFinset.mp ht) hi)
        · exact (disjoint_left.mp (s.dis_T ne) ht hb).elim
      · exact (disjoint_left.mp dis hr ht).elim
    · exact Or.inr (mem_singleton.mp h)
  refine ⟨_,_,hc,?_,?_⟩
  · rw [vertices_append,a.path_verts]
    exact a.costT.ge.trans ((h_anti F a.T (empty_subset s.I)).trans
      (h_mono _ _ (subset_union_left.trans subset_union_left)))
  · rw [vertices_append,vertices_reverse,a.path_verts]
    have sub : (a.T ∪ {a.v}) ∪ q.support.toFinset ⊆ (a.S ∪ b.T) ∪ R := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_right _ ((mem_singleton.mp h).symm ▸ start)
      · rcases mem_union.mp (sq h) with h | h
        · rcases mem_union.mp h with h | h
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
          · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
    refine (h_mono _ _ sub).trans ?_
    have sum := h_split F ∅ (a.S ∪ b.T) R
    have sum' := h_split F ∅ a.S b.T
    rw [empty_union] at sum sum'
    have small : h F a.S b.T ≤ m := (h_anti F b.T subset_union_left).trans b.costT.le
    have low := a.costS s.cost
    change h F (a.S ∪ b.T) R ≤ 3*m at cheap
    omega

/-- A cheap witness cannot reach any different prefix or successor. -/
theorem far_prefix (hm : 2 ≤ m) (no : ¬ HasSeed G F m) (ne : i ≠ j) :
    Disjoint (costBall G F (s.arm i).S {(s.arm i).v} (3*m))
      (insert (s.arm j).v (s.arm j).T) := by
  apply Finset.disjoint_left.mpr
  intro z hz hj
  obtain ⟨R,conn,dis,hit,mem,cost⟩ := costBall_mem.mp hz
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hit
  have start : (s.arm i).v ∈ R := (mem_singleton.mp hv') ▸ hv
  apply no
  refine s.close_contact hm ne conn start (disjoint_union_right.mp dis).2 ?_
    ((h_anti F R subset_union_left).trans cost)
  rcases mem_insert.mp hj with e | h
  · exact Or.inr (e ▸ mem)
  · exact Or.inl (not_disjoint_iff.mpr ⟨z,mem,h⟩)

/-- Each arm uses its own deleted set. -/
noncomputable def ball (i : Fin m) : Finset V :=
  costBall G F (s.arm i).S {(s.arm i).v} (3*m/2)

theorem ball_card (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (hm : 2 ≤ m) (no : ¬ HasSeed G F m) (i : Fin m) :
    (3*m/2).choose 2 ≤ (s.ball i).card := by
  obtain ⟨j,_,ne⟩ := exists_mem_ne (s := (univ : Finset (Fin m)))
    (by simp only [card_univ,Fintype.card_fin]; omega) i
  apply costBall_card int c (s.join_successors int c i j)
  exact Disjoint.mono (costBall_mono (by omega))
    (singleton_subset_iff.mpr (mem_insert_self _ _)) (s.far_prefix hm no ne.symm)

/-- The pair of witnesses is charged only after both prefixes have been
removed. This allows their costs to use different deleted sets. -/
theorem disjoint_balls (hm : 2 ≤ m) (no : ¬ HasSeed G F m) :
    Pairwise fun i j => Disjoint (s.ball i) (s.ball j) := by
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro z zi zj
  obtain ⟨A,ca,sa,ha,za,la⟩ := costBall_mem.mp zi
  obtain ⟨B,cb,sb,hb,zb,lb⟩ := costBall_mem.mp zj
  obtain ⟨u,ua,hu⟩ := not_disjoint_iff.mp ha
  obtain ⟨v,vb,hv⟩ := not_disjoint_iff.mp hb
  have other : Disjoint B (s.arm i).T :=
    Disjoint.mono ((subset_costBall cb sb (not_disjoint_iff.mpr ⟨_,vb,hv⟩) lb).trans
      (costBall_mono (by omega))) (subset_insert _ _) (s.far_prefix hm no ne.symm)
  have conn := ca.union cb (not_disjoint_iff.mpr ⟨z,za,zb⟩)
  have dis : Disjoint (A ∪ B) (s.arm i).T :=
    disjoint_union_left.mpr ⟨(disjoint_union_right.mp sa).2,other⟩
  apply no
  refine s.close_contact hm ne conn (mem_union_left _ ((mem_singleton.mp hu) ▸ ua)) dis
    (Or.inr (mem_union_right _ ((mem_singleton.mp hv) ▸ vb))) ?_
  have sub : (s.arm j).S ⊆ (s.arm i).S ∪ (s.arm j).T :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  refine (h_union_le _ _ _ _).trans ?_
  have bound := Nat.add_le_add ((h_anti F A (subset_union_left :
    (s.arm i).S ⊆ (s.arm i).S ∪ (s.arm j).T)).trans la) ((h_anti F B sub).trans lb)
  exact bound.trans (by omega)

include s in
theorem many_vertices (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (hm : 2 ≤ m) (no : ¬ HasSeed G F m) :
    m * (3*m/2).choose 2 ≤ Fintype.card V := by
  have dis : (↑(univ : Finset (Fin m)) : Set _).PairwiseDisjoint s.ball :=
    fun _ _ _ _ ne => s.disjoint_balls hm no ne
  have bound := card_le_univ (univ.biUnion s.ball)
  rw [card_biUnion dis] at bound
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Fin m))) fun i _ =>
      s.ball_card int c hm no i).trans bound

end SeedFan

/-- Disjoint links through the frame provide either a seed or a fan. -/
theorem seed_or_fan (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hm : 1 ≤ m)
    (large : 5*m ≤ h F ∅ p.support.toFinset) :
    HasSeed G F m ∨ Nonempty (SeedFan G F m) := by
  obtain ⟨d⟩ := seed_frame hp hm large
  obtain ⟨L,avoid⟩ := int.links_avoiding c d.costL.ge d.costR.ge
  exact d.linked hm L avoid

theorem seed_fan_of_no_seed (int : Intersecting F) {σ : ℕ}
    (defi : ∀ A ∈ F, Deficit G A σ) (hm : 1 ≤ m) (large : 5*m ≤ τ F)
    (no : ¬ HasSeed G F m) : Nonempty (SeedFan G F m) := by
  obtain ⟨A,fa,_⟩ := exists_missed (F := F) (X := ∅) (by rw [card_empty]; omega)
  obtain ⟨x,y,p,hp,rfl⟩ := (defi A fa).openPath
  exact (seed_or_fan int (fun _ h => (defi _ h).connectedOn) hp hm
    (large.trans (int.h_eq fa).ge)).resolve_left no

/-- The cycle alternative of the initial-cycle lemma. -/
theorem seed_or_large (int : Intersecting F) {σ : ℕ}
    (defi : ∀ A ∈ F, Deficit G A σ) (hm : 2 ≤ m) (large : 5*m ≤ τ F) :
    HasSeed G F m ∨ m * (3*m/2).choose 2 ≤ Fintype.card V := by
  by_cases yes : HasSeed G F m
  · exact Or.inl yes
  obtain ⟨s⟩ := seed_fan_of_no_seed int defi (by omega) large yes
  exact Or.inr (s.many_vertices int (fun _ h => (defi _ h).connectedOn) hm yes)

end LargeTransversals.Upper

end

section

/-!
# A local length estimate at a sparsely visited ball

If a member P has fewer than t vertices in the radius 3t ball, delete those
vertices from the family used to measure cost, keeping the original graph
for distance witnesses. A connected set of residual cost t+1 can then be
found in the radius 2t ball, avoiding P. Every link back to P is long.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {x y z : V}
  {F : Set (Finset V)} {P Q S T U : Finset V} {t σ : ℕ}

/-- A vertex belonging to some member left after deleting S. -/
def Active (F : Set (Finset V)) (S : Finset V) (v : V) : Prop :=
  ∃ A ∈ F, Disjoint A S ∧ v ∈ A

/-- Stop a walk at its first vertex in a surviving member. -/
theorem first_active (p : G.Walk x y) (hy : Active F S y) :
    ∃ (z : V) (q : G.Walk x z), q.support.toFinset ⊆ p.support.toFinset ∧
      Active F S z ∧ ∀ v ∈ q.support, Active F S v → v = z := by
  induction p with
  | @nil x => exact ⟨x,.nil,Subset.rfl,hy,by simp⟩
  | @cons x u y e p ih =>
    by_cases ha : Active F S x
    · exact ⟨x,.nil,by simp,ha,by simp⟩
    obtain ⟨z,q,sq,hz,hq⟩ := ih hy
    refine ⟨z,.cons e q,?_,hz,?_⟩
    · rw [Walk.support_cons,Walk.support_cons,List.toFinset_cons,List.toFinset_cons]
      exact insert_subset_insert _ sq
    · intro v hv av
      rcases List.mem_cons.mp hv with eq | h
      · exact (ha (eq ▸ av)).elim
      · exact hq v h av

variable [Fintype V]

/-- A connector with no active vertex before its end costs nothing extra
when that end is already paid for. -/
theorem quiet_connector {p : G.Walk x z} (quiet : ∀ v ∈ p.support, Active F U v → v = z)
    (hz : z ∈ Q) : h F U (p.support.toFinset ∪ Q) ≤ h F U Q := by
  apply τ_mono
  intro A ha
  refine ⟨ha.1,?_⟩
  obtain ⟨v,hv,h⟩ := not_disjoint_iff.mp ha.2
  refine not_disjoint_iff.mpr ⟨v,hv,?_⟩
  rcases mem_union.mp h with h | h
  · exact (quiet v (List.mem_toFinset.mp h) ⟨A,ha.1.1,ha.1.2,hv⟩).symm ▸ hz
  · exact h

/-- Charge the extra deletion by its cardinality. -/
theorem costBall_inner {p : G.Walk x z} {W : Finset V}
    (few : W.card < t) (avoid : Disjoint p.support.toFinset S)
    (quiet : ∀ v ∈ p.support, Active F (S ∪ W) v → v = z)
    (conn : ConnectedOn G Q) (hz : z ∈ Q) (ds : Disjoint Q S)
    (cost : h F (S ∪ W) Q ≤ t+1) :
    Q ⊆ costBall G F S {x} (2*t) := by
  have cc := (walk_connectedOn p).union conn
    (not_disjoint_iff.mpr ⟨z,List.mem_toFinset.mpr p.end_mem_support,hz⟩)
  have dis := disjoint_union_left.mpr ⟨avoid,ds⟩
  have hit : ¬ Disjoint (p.support.toFinset ∪ Q) {x} :=
    not_disjoint_iff.mpr ⟨x,mem_union_left _ (List.mem_toFinset.mpr p.start_mem_support),
      mem_singleton_self _⟩
  have bound := h_delete F S W (p.support.toFinset ∪ Q)
  have low := (quiet_connector quiet hz).trans cost
  have card := h_le_card F S W
  exact subset_union_right.trans (subset_costBall cc dis hit (by omega))

theorem sparse_ball_core (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (fa : P ∈ F) (ct : ConnectedOn G T) (hx : x ∈ T) (dt : Disjoint T S)
    (high : 2*t < h F S T) (few : (P ∩ costBall G F S {x} (3*t)).card < t) :
    ∃ Q, ConnectedOn G Q ∧ Disjoint P Q ∧ Q ⊆ costBall G F S {x} (2*t) ∧
      t+1 ≤ h F (S ∪ (P ∩ costBall G F S {x} (3*t))) Q := by
  let W := P ∩ costBall G F S {x} (3*t)
  change W.card < t at few
  have paid := h_delete F S W T
  have small := h_le_card F S W
  obtain ⟨A,ha,da,atT⟩ := exists_touching_of_pos
    (show 0 < h F (S ∪ W) T by omega)
  obtain ⟨y,ya,yt⟩ := not_disjoint_iff.mp atT
  obtain ⟨p,hp⟩ := ct x hx y yt
  obtain ⟨z,q,sq,⟨B,hb,db,zb⟩,quiet⟩ := first_active (F := F) (S := S ∪ W) p ⟨A,ha,da,ya⟩
  have dq : Disjoint q.support.toFinset S := Disjoint.mono_left (sq.trans hp) dt
  have ds := (disjoint_union_right.mp db).1
  have dw := (disjoint_union_right.mp db).2
  obtain ⟨u,ub,up⟩ := not_disjoint_iff.mp (int B hb P fa)
  obtain ⟨r,sr⟩ := c B hb z zb u ub
  have mono : costBall G F S {x} (2*t) ⊆ costBall G F S {x} (3*t) := costBall_mono (by omega)
  have large : t+1 ≤ h F (S ∪ W) r.support.toFinset := by
    by_contra! lt
    have sub := costBall_inner few dq quiet (walk_connectedOn r)
      (List.mem_toFinset.mpr r.start_mem_support) (Disjoint.mono_left sr ds) lt.le
    have hu := mono (sub (List.mem_toFinset.mpr r.end_mem_support))
    exact disjoint_left.mp dw ub (mem_inter.mpr ⟨up,hu⟩)
  obtain ⟨Q,sub,zq,cq,eq⟩ := trim_at_start r (by omega) large
  have qb := sub.trans sr
  have qball := costBall_inner few dq quiet cq zq (Disjoint.mono_left qb ds) eq.le
  refine ⟨Q,cq,Finset.disjoint_left.mpr ?_,qball,eq.ge⟩
  intro v vp vq
  exact disjoint_left.mp dw (qb vq) (mem_inter.mpr ⟨vp,mono (qball vq)⟩)

/-- Any link from the member to the inner core avoiding the extra deletion
must cross the space between the two radii. -/
theorem sparse_ball_link_length (sub : Q ⊆ costBall G F S {x} (2*t))
    (l : Link G P Q) (avoid : Disjoint l.verts (S ∪ (P ∩ costBall G F S {x} (3*t)))) :
    t ≤ l.p.length := by
  by_contra! short
  obtain ⟨A,ca,da,ha,ya,cost⟩ := costBall_mem.mp (sub l.hy)
  have cb := walk_connectedOn l.p
  have cc := ca.union cb (not_disjoint_iff.mpr ⟨_,ya,l.y_mem⟩)
  have ds := (disjoint_union_right.mp avoid).1
  have bound : h F S l.verts ≤ t := by
    apply (h_le_card F S l.verts).trans
    rwa [l.card_verts]
  have low : h F S (A ∪ l.verts) ≤ 3*t := by
    have := h_union_le F S A l.verts
    omega
  have cov := subset_costBall cc (disjoint_union_left.mpr ⟨da,ds⟩)
    (X := {x}) (fun h => ha (disjoint_union_left.mp h).1) low
  have mem := cov (mem_union_right _ l.x_mem)
  exact disjoint_left.mp (disjoint_union_right.mp avoid).2 l.x_mem (mem_inter.mpr ⟨l.hx,mem⟩)

/-- A single member sparsely visiting a ball is long. -/
theorem sparse_ball_length (int : Intersecting F) (c : ∀ A ∈ F, ConnectedOn G A)
    (fa : P ∈ F) (dp : Deficit G P σ)
    (ct : ConnectedOn G T) (hx : x ∈ T) (dt : Disjoint T S)
    (high : 2*t < h F S T) (few : (P ∩ costBall G F S {x} (3*t)).card < t) :
    (2*t)*(2*t) ≤ 2*P.card + 2*(2*t)*σ := by
  obtain ⟨Q,cq,dis,sub,highQ⟩ := sparse_ball_core int c fa ct hx dt high few
  let U := S ∪ (P ∩ costBall G F S {x} (3*t))
  have highP : t+1 ≤ h F U P := by
    rw [h_of_hits (int.hits fa)]
    exact highQ.trans (h_le_τ_avoiding _ _ _)
  obtain ⟨L,avoid⟩ := int.links_avoiding c highP highQ
  have spaced := dp.spacing (t := t) (b := 0) L dis
    (fun i => sparse_ball_link_length sub _ (avoid i)) (by
      intro u hu v hv _
      obtain ⟨p,hp,s⟩ := cq.path hu hv
      exact ⟨p,hp,s,Nat.zero_le _⟩)
  rw [Nat.add_sub_cancel] at spaced
  nlinarith

end LargeTransversals.Upper

end

section

/-!
# Initial-cycle and elementary length theorems

With m even, the lower bound on the member order is written without
truncated subtraction as m² ≤ 2(ℓ + 1) + 2mσ. The square-root bound uses
the integer square root, so no rounding is required.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {m σ ℓ : ℕ} {P : Finset V}

/-- Each large intersection with a disjoint ball is counted separately. -/
theorem SeedFan.count_hits (s : SeedFan G F m) (hm : 2 ≤ m)
    (no : ¬ HasSeed G F m) (many : ∀ i, m/2 ≤ (P ∩ s.ball i).card) :
    m*(m/2) ≤ P.card := by
  have dis : (↑(univ : Finset (Fin m)) : Set _).PairwiseDisjoint
      (fun i => P ∩ s.ball i) :=
    fun _ _ _ _ ne => Disjoint.mono inter_subset_right inter_subset_right
      (s.disjoint_balls hm no ne)
  have bound : (univ.biUnion fun i => P ∩ s.ball i).card ≤ P.card :=
    card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)
  rw [card_biUnion dis] at bound
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s := (univ : Finset (Fin m))) fun i _ => many i).trans bound

theorem SeedFan.member_length (s : SeedFan G F m) (int : Intersecting F)
    (c : ∀ A ∈ F, ConnectedOn G A) (hm : 2 ≤ m) (even : m % 2 = 0)
    (no : ¬ HasSeed G F m) (fp : P ∈ F) (dp : Deficit G P σ) :
    m*m ≤ 2*P.card + 2*m*σ := by
  have e : 2*(m/2) = m := by omega
  by_cases many : ∀ i, m/2 ≤ (P ∩ s.ball i).card
  · have bound := s.count_hits hm no many
    nlinarith only [bound,congrArg (fun t => m*t) e,Nat.zero_le (2*m*σ)]
  push Not at many
  obtain ⟨i,few⟩ := many
  unfold ball at few
  rw [show 3*m/2 = 3*(m/2) by omega] at few
  have high : 2*(m/2) < h F (s.arm i).S (s.arm i).tail :=
    lt_of_le_of_lt (by omega) (s.tail_high i i)
  have bound := sparse_ball_length int c fp dp (s.arm i).tail_conn (s.arm i).next_mem
    (s.tail_disjoint i i) high few
  rw [e] at bound
  exact bound

theorem HasSeed.length (seed : HasSeed G F m) (int : Intersecting F)
    (defi : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (hm : 2 ≤ m) (small : 7*m < τ F) :
    m*m ≤ 2*(ℓ+1) + 2*m*σ := by
  obtain ⟨x,c,hc,low,_,P,fp,dis⟩ := seed.missed small
  have high : m ≤ h F ∅ P := by rw [int.h_eq fp]; omega
  have len := low.trans (h_le_card _ _ _)
  rw [cycle_card hc] at len
  obtain ⟨L⟩ := int.links (fun A ha => (defi A ha).connectedOn) high low
  have spaced := (defi P fp).spacing_cycle hc L dis
  have sm := size P fp
  have add : m = (m-1)+1 := by omega
  have q := Nat.mul_le_mul_left (m-1) len
  nlinarith only [spaced,sm,q,congrArg (fun t => t*m) add,congrArg (fun t => t*σ) add,
    hm,add,Nat.zero_le σ]

theorem seed_length (int : Intersecting F) (defi : ∀ A ∈ F, Deficit G A σ)
    (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (hm : 2 ≤ m) (even : m % 2 = 0) (small : 7*m < τ F) :
    m*m ≤ 2*(ℓ+1) + 2*m*σ := by
  by_cases yes : HasSeed G F m
  · exact yes.length int defi size hm small
  obtain ⟨s⟩ := seed_fan_of_no_seed (m := m) int defi (by omega) (by omega) yes
  obtain ⟨P,fp,_⟩ := exists_missed (F := F) (X := ∅) (by rw [card_empty]; omega)
  have bound := s.member_length int (fun _ h => (defi _ h).connectedOn)
    hm even yes fp (defi _ fp)
  have := size _ fp
  omega

/-- Both conclusions of the initial-cycle lemma. -/
theorem seed (int : Intersecting F) (defi : ∀ A ∈ F, Deficit G A σ)
    (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (hm : 2 ≤ m) (even : m % 2 = 0) (small : 7*m < τ F) :
    (HasSeed G F m ∨ m * (3*m/2).choose 2 ≤ Fintype.card V) ∧
      m*m ≤ 2*(ℓ+1) + 2*m*σ :=
  ⟨seed_or_large int defi hm (by omega),seed_length int defi size hm even small⟩

omit [DecidableEq V] [Fintype V] in
theorem length_sqrt (bound : m*m ≤ 2*(ℓ+1) + 2*m*σ) :
    m ≤ σ + Nat.sqrt (σ^2 + 2*(ℓ+1)) := by
  by_cases sm : m ≤ σ
  · omega
  have eq : m = m-σ+σ := by omega
  have q : m-σ ≤ Nat.sqrt (σ^2 + 2*(ℓ+1)) := by
    apply Nat.le_sqrt.mpr
    rw [eq] at bound
    nlinarith only [bound]
  omega

/-- Explicit bound for arbitrary intersecting families of paths and cycles. -/
theorem elementary_bound (int : Intersecting F) (defi : ∀ A ∈ F, Deficit G A σ)
    (size : ∀ A ∈ F, A.card ≤ ℓ+1) :
    τ F ≤ 7 * (2 + σ + Nat.sqrt (σ^2 + 2*(ℓ+1))) := by
  by_cases low : τ F ≤ 14
  · omega
  let m := 2*((τ F - 1)/14)
  have bound := seed_length (m := m) int defi size (by unfold m; omega)
    (by unfold m; omega) (by unfold m; omega)
  have h := length_sqrt bound
  unfold m at h
  omega

end LargeTransversals.Upper

end
