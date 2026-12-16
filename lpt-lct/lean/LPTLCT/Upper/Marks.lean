module

public import LPTLCT.Upper.Basic
public import LPTLCT.Upper.Search.Clock

@[expose] public section

section

/-! # Two-connected induced subgraphs and ears -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B H S : Finset V} {x y u v : V}

/-- Vertex two-connectivity on a specified set, in the ambient graph. -/
def TwoOn (G : SimpleGraph V) (H : Finset V) : Prop :=
  3 ≤ H.card ∧ ∀ S : Finset V, S.card < 2 → ConnectedOn G (H \ S)

theorem TwoOn.connected (h : TwoOn G H) : ConnectedOn G H := by
  simpa only [sdiff_empty] using h.2 ∅ (by simp)

theorem connectedOn_induce_iff (H : Finset V) :
    ConnectedOn G H ↔ (G.induce (H : Set V)).Preconnected := by
  constructor
  · intro c x y
    obtain ⟨p,hp⟩ := c x x.property y y.property
    exact ⟨p.induce (H : Set V) (fun _ hv => hp (List.mem_toFinset.mpr hv))⟩
  · intro c x hx y hy
    obtain ⟨p⟩ := c ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨p.map (Embedding.induce (H : Set V)).toHom,?_⟩
    intro v hv
    have hv' : v ∈ (p.map (Embedding.induce (H : Set V)).toHom).support :=
      List.mem_toFinset.mp hv
    rw [Walk.support_map,List.mem_map] at hv'
    obtain ⟨w,_,rfl⟩ := hv'
    exact w.property

theorem twoOn_univ_iff [Fintype V] : TwoOn G univ ↔
    G.Connected ∧ 3 ≤ Fintype.card V ∧
      ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected := by
  have eq : ∀ S : Finset V, (↑(univ \ S) : Set V) = {v | v ∉ S} := by
    intro S
    ext v
    simp
  constructor
  · intro h
    have h₁ := h.1
    rw [card_univ] at h₁
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have pc : G.Preconnected := by
      intro x y
      obtain ⟨p,_⟩ := h.connected _ (mem_univ x) _ (mem_univ y)
      exact ⟨p⟩
    refine ⟨⟨pc⟩,h₁,?_⟩
    intro S hs
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset V).card by rw [card_univ]; omega)
    have := (connectedOn_induce_iff _).mp (h.2 S hs)
    rw [eq] at this
    exact @Connected.mk _ _ this ⟨⟨x,hx⟩⟩
  · rintro ⟨_,hc,h⟩
    refine ⟨by rwa [card_univ],fun S hs => (connectedOn_induce_iff _).mpr ?_⟩
    rw [eq]
    exact (h S hs).preconnected

omit [DecidableEq V] in
/-- A vertex common to complementary arcs of a cycle is an end of both. -/
theorem arc_meet {p : G.Walk x y} {q : G.Walk y x} (h : (p.append q).IsCycle)
    (hp : u ∈ p.support) (hq : u ∈ q.support) : u = x ∨ u = y := by
  have t := h.support_nodup
  rw [Walk.tail_support_append,List.nodup_append'] at t
  rcases p.mem_support_iff.mp hp with hx | hp
  · exact Or.inl hx
  rcases q.mem_support_iff.mp hq with hy | hq
  · exact Or.inr hy
  exact (t.2.2 hp hq).elim

/-- Deleting fewer than two vertices cannot disconnect the vertices of a cycle. -/
theorem TwoOn.of_cycle {p : G.Walk x x} (hp : p.IsCycle) :
    TwoOn G p.support.toFinset := by
  refine ⟨by rw [cycle_card hp]; exact hp.three_le_length,?_⟩
  intro S hs u hu v hv
  by_cases ne : u = v
  · subst v
    exact ⟨.nil,by simpa using hu⟩
  obtain ⟨hu,us⟩ := mem_sdiff.mp hu
  obtain ⟨hv,vs⟩ := mem_sdiff.mp hv
  obtain ⟨a,b,_,_,hc,_,cov⟩ := cycle_arcs hp hu hv ne
  have clean : Disjoint a.support.toFinset S ∨ Disjoint b.support.toFinset S := by
    by_contra! bad
    obtain ⟨i,hi,his⟩ := not_disjoint_iff.mp bad.1
    obtain ⟨j,hj,hjs⟩ := not_disjoint_iff.mp bad.2
    have eq := card_le_one_iff.mp (show S.card ≤ 1 by omega) his hjs
    subst j
    rcases arc_meet hc (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) with e | e
    · exact us (e ▸ his)
    · exact vs (e ▸ his)
  rw [← cov]
  rcases clean with ha | hb
  · exact ⟨a,subset_sdiff.mpr ⟨subset_union_left,ha⟩⟩
  · exact ⟨b.reverse,by rw [vertices_reverse]; exact subset_sdiff.mpr ⟨subset_union_right,hb⟩⟩

/-- From every surviving vertex on a path, at least one end can be reached
without encountering the single deleted vertex. -/
theorem path_escape {p : G.Walk x y} (hp : p.IsPath) (hu : u ∈ p.support.toFinset)
    (hs : S.card < 2) (us : u ∉ S) :
    ∃ (v : V) (q : G.Walk u v), (v = x ∨ v = y) ∧
      q.IsPath ∧ q.support.toFinset ⊆ p.support.toFinset \ S := by
  obtain ⟨a,b,ha,hb,e⟩ := hp.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hu)
  subst p
  rw [vertices_append]
  by_cases da : Disjoint a.support.toFinset S
  · refine ⟨x,a.reverse,Or.inl rfl,ha.reverse,?_⟩
    rw [vertices_reverse]
    exact subset_sdiff.mpr ⟨subset_union_left,da⟩
  refine ⟨y,b,Or.inr rfl,hb,subset_sdiff.mpr ⟨subset_union_right,?_⟩⟩
  by_contra db
  obtain ⟨i,hi,his⟩ := not_disjoint_iff.mp da
  obtain ⟨j,hj,hjs⟩ := not_disjoint_iff.mp db
  have eq := card_le_one_iff.mp (show S.card ≤ 1 by omega) his hjs
  subst j
  have e := join_unique hp (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  exact us (e ▸ his)

/-- Adding an ear preserves two-connectivity. The path may even meet
the old set at other vertices. -/
theorem TwoOn.add_path (h : TwoOn G H) (hx : x ∈ H) (hy : y ∈ H)
    {p : G.Walk x y} (hp : p.IsPath) : TwoOn G (H ∪ p.support.toFinset) := by
  refine ⟨h.1.trans (card_le_card subset_union_left),?_⟩
  intro S hs
  have sub : H \ S ⊆ (H ∪ p.support.toFinset) \ S :=
    sdiff_subset_sdiff (subset_union_left) (Subset.refl _)
  have hcard := h.1
  obtain ⟨v,hv,vs⟩ := exists_mem_notMem_of_card_lt_card (show S.card < H.card by omega)
  have c := h.2 S hs
  apply ConnectedOn.of_root v
  intro u hu
  obtain ⟨hu,us⟩ := mem_sdiff.mp hu
  rcases mem_union.mp hu with hu | hu
  · obtain ⟨q,hq⟩ := c _ (mem_sdiff.mpr ⟨hv,vs⟩) _ (mem_sdiff.mpr ⟨hu,us⟩)
    exact ⟨q,hq.trans sub⟩
  · obtain ⟨z,q,hz,_,hq⟩ := path_escape hp hu hs us
    have zh : z ∈ H := hz.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
    have zs := (mem_sdiff.mp (hq (List.mem_toFinset.mpr q.end_mem_support))).2
    obtain ⟨r,hr⟩ := c _ (mem_sdiff.mpr ⟨hv,vs⟩) _ (mem_sdiff.mpr ⟨zh,zs⟩)
    refine ⟨r.append q.reverse,?_⟩
    rw [vertices_append,vertices_reverse]
    exact union_subset (hr.trans sub)
      (hq.trans (sdiff_subset_sdiff subset_union_right (Subset.refl _)))

/-- Menger's separator condition within a two-connected set. -/
theorem TwoOn.sep_inside (h : TwoOn G H) (ah : A ⊆ H) (bh : B ⊆ H)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (T : Finset V)
    (sep : Separator G A B (S ∪ T)) (s : Disjoint H S) : 2 ≤ T.card := by
  by_contra! lt
  obtain ⟨u,hu,ut⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_le ha)
  obtain ⟨v,hv,vt⟩ := exists_mem_notMem_of_card_lt_card (lt.trans_le hb)
  obtain ⟨p,hp⟩ := h.2 T lt _ (mem_sdiff.mpr ⟨ah hu,ut⟩) _ (mem_sdiff.mpr ⟨bh hv,vt⟩)
  obtain ⟨w,hw,hwp⟩ := sep hu hv p
  obtain ⟨wh,wt⟩ := mem_sdiff.mp (hp (List.mem_toFinset.mpr hwp))
  exact (mem_union.mp hw).elim (disjoint_left.mp s wh) wt

theorem TwoOn.sep (h : TwoOn G H) (ah : A ⊆ H) (bh : B ⊆ H)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (T : Finset V)
    (sep : Separator G A B T) : 2 ≤ T.card :=
  h.sep_inside ah bh ha hb T (S := ∅) (by simpa only [empty_union]) (by simp)

end LargeTransversals.Upper

end

section

/-! # Pairwise intersection of longest paths and cycles -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {A B H : Finset V} {P Q : Route V} {x y z : V} {σ σ' k t : ℕ}

theorem TwoOn.two_links (g : TwoOn G H) (ah : A ⊆ H) (bh : B ⊆ H)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ∃ L : Linkage G A B 2, ∀ i, (L.link i).verts ⊆ H := by
  have away : Disjoint H (univ \ H) := Finset.disjoint_left.mpr
    (fun _ hv hv' => (mem_sdiff.mp hv').2 hv)
  obtain ⟨L,avoid⟩ := linkage_avoiding (G := G) (A := A) (B := B) (k := 2) (S := univ \ H)
    (fun T sep => g.sep_inside ah bh ha hb T sep away)
  refine ⟨L,fun i => ?_⟩
  intro v hv
  by_contra h
  exact disjoint_left.mp (avoid i) hv (mem_sdiff.mpr ⟨mem_univ _,h⟩)

/-- A path between arbitrary distinct vertices of a two-connected graph can
contain at least half the edges of a prescribed cycle, using its longer arc. -/
theorem TwoOn.cycle_path (g : TwoOn G H) {c : G.Walk z z} (hc : c.IsCycle)
    (ch : c.support.toFinset ⊆ H) (hx : x ∈ H) (hy : y ∈ H) (ne : x ≠ y) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.support.toFinset ⊆ H ∧ c.length ≤ 2*q.length := by
  have pair : ({x,y} : Finset V) ⊆ H := insert_subset hx (singleton_subset_iff.mpr hy)
  have many : 2 ≤ c.support.toFinset.card := by
    rw [cycle_card hc]
    exact le_trans (by decide) hc.three_le_length
  obtain ⟨L,inside⟩ := g.two_links pair ch (by simp [ne]) many
  have ne01 : (0 : Fin 2) ≠ 1 := by decide
  have ne' := Link.x_ne (L.disjoint ne01)
  have l := (L.link 0).hx
  have r := (L.link 1).hx
  simp only [mem_insert,mem_singleton] at l r
  have through : ∀ i j : Fin 2, i ≠ j → (L.link i).x = x → (L.link j).x = y →
      ∃ q : G.Walk x y, q.IsPath ∧ q.support.toFinset ⊆ H ∧ c.length ≤ 2*q.length := by
    intro i j ne ex ey
    have d := L.disjoint ne
    obtain ⟨q,hq,sub,lq⟩ := cycle_longArc hc (L.link i).hy (L.link j).hy (Link.y_ne d)
    refine ⟨((L.link i).across (L.link j) q).copy ex ey,?_,?_,?_⟩
    · rw [Walk.isPath_copy]
      exact Link.across_path d hq sub
    · rw [Walk.support_copy, Link.vertices_across]
      exact union_subset (union_subset (inside i) (sub.trans ch)) (inside j)
    · rw [Walk.length_copy,Link.length_across]
      omega
  rcases l with l | l
  · exact through 0 1 ne01 l (r.resolve_left fun e => ne' (l.trans e.symm))
  · exact through 1 0 ne01.symm (r.resolve_right fun e => ne' (l.trans e.symm)) l

theorem TwoOn.spacing (g : TwoOn G H) {c : G.Walk z z} (hc : c.IsCycle)
    (ch : c.support.toFinset ⊆ H) (d : Deficit G A σ) (da : Disjoint A H)
    (L : Linkage G A H k) (ht : ∀ i, t ≤ (L.link i).p.length) :
    (k-1)*(4*t + c.length) + 2 ≤ 2*A.card + 2*(k-1)*σ :=
  d.spacing L da ht (fun _ hu _ hv => g.cycle_path hc ch hu hv)

/-- Combined deficit below four cannot pay for two independent links in
both directions. Singleton sets must be excluded, as Menger requires. -/
theorem TwoOn.meet_of_small_deficit (g : TwoOn G H)
    (a : Deficit G A σ) (b : Deficit G B σ') (ah : A ⊆ H) (bh : B ⊆ H)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (small : σ + σ' < 4) :
    (A ∩ B).Nonempty := by
  apply not_disjoint_iff_nonempty_inter.mp
  intro d
  obtain ⟨L,_⟩ := g.two_links ah bh ha hb
  have bound := a.link_pair_bound b d (L.disjoint (by decide : (0 : Fin 2) ≠ 1))
  have l := (L.link 0).length_pos d
  have r := (L.link 1).length_pos d
  omega

theorem longestCycles_meet
    (h : G.Connected ∧ 3 ≤ Fintype.card V ∧
      ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected)
    (hp : Route.Best (Route.Cycle G) P) (hq : Route.Best (Route.Cycle G) Q) :
    (P.verts ∩ Q.verts).Nonempty :=
  (twoOn_univ_iff.mpr h).meet_of_small_deficit (cycle_deficit hp) (cycle_deficit hq)
    (subset_univ _) (subset_univ _) (le_trans (by decide) (cycle_order_ge_three hp.1))
    (le_trans (by decide) (cycle_order_ge_three hq.1)) (by decide)

theorem longestPathCycle_meet
    (h : G.Connected ∧ 3 ≤ Fintype.card V ∧
      ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected)
    (hp : Route.Best (Route.Path G) P) (hq : Route.Best (Route.Cycle G) Q) :
    (P.verts ∩ Q.verts).Nonempty := by
  have cq : 2 ≤ Q.order := le_trans (by decide) (cycle_order_ge_three hq.1)
  have cp := cq.trans (cycle_order_le_longestPath hp hq.1)
  exact (twoOn_univ_iff.mpr h).meet_of_small_deficit (path_deficit hp) (cycle_deficit hq)
    (subset_univ _) (subset_univ _) cp cq (by decide)

omit [Fintype V] in
theorem longestPaths_intersecting (h : G.Connected) :
    Intersecting (Route.family Route.verts (Route.Path G)) := by
  rintro A ⟨P,hp,rfl⟩ B ⟨Q,hq,rfl⟩
  exact not_disjoint_iff_nonempty_inter.mpr (longestPaths_meet h hp hq)

theorem longestBoth_intersecting
    (h : G.Connected ∧ 3 ≤ Fintype.card V ∧
      ∀ S : Finset V, S.card < 2 → (Connectivity.rest G S).Connected) :
    Intersecting (Route.family Route.verts (Route.Path G) ∪
      Route.family Route.verts (Route.Cycle G)) := by
  rintro A (⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩) B (⟨Q,hq,rfl⟩ | ⟨Q,hq,rfl⟩)
  · exact not_disjoint_iff_nonempty_inter.mpr (longestPaths_meet h.1 hp hq)
  · exact not_disjoint_iff_nonempty_inter.mpr (longestPathCycle_meet h hp hq)
  · exact fun d => not_disjoint_iff_nonempty_inter.mpr (longestPathCycle_meet h hq hp) d.symm
  · exact not_disjoint_iff_nonempty_inter.mpr (longestCycles_meet h hp hq)

omit [Fintype V] in
theorem longestBoth_deficit
    (ha : A ∈ Route.family Route.verts (Route.Path G) ∪
      Route.family Route.verts (Route.Cycle G)) : Deficit G A 0 := by
  rcases ha with ⟨P,hp,rfl⟩ | ⟨P,hp,rfl⟩
  · exact path_deficit hp
  · exact cycle_deficit hp

omit [Fintype V] in
theorem longestBoth_order (hp : Route.Best (Route.Path G) P)
    (ha : A ∈ Route.family Route.verts (Route.Path G) ∪
      Route.family Route.verts (Route.Cycle G)) : A.card ≤ P.order := by
  rcases ha with ⟨Q,hq,rfl⟩ | ⟨Q,hq,rfl⟩
  · exact hp.2 Q hq.1
  · exact cycle_order_le_longestPath hp hq.1

end LargeTransversals.Upper

end

section

/-! # Maximal missed blocks and the cost of their exterior connections -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {A B H J : Finset V} {x y u v : V} {k w : ℕ}

/-- Vertex-maximal two-connected set avoiding one fixed member. -/
structure BlockOff (G : SimpleGraph V) (H A : Finset V) : Prop where
  two : TwoOn G H
  dis : Disjoint A H
  maximal : ∀ J, H ⊆ J → TwoOn G J → Disjoint A J → J ⊆ H

/-- Vertex-maximal two-connected set avoided by some member. -/
structure MaxMissed (G : SimpleGraph V) (F : Set (Finset V)) (H : Finset V) : Prop where
  two : TwoOn G H
  missed : ∃ A ∈ F, Disjoint A H
  maximal : ∀ J, H ⊆ J → TwoOn G J → (∃ A ∈ F, Disjoint A J) → J ⊆ H

theorem MaxMissed.off (h : MaxMissed G F H) (fa : A ∈ F) (da : Disjoint A H) :
    BlockOff G H A :=
  ⟨h.two,da,fun J sub two dis => h.maximal J sub two ⟨A,fa,dis⟩⟩

theorem TwoOn.max_missed [Fintype V] (h : TwoOn G H) (miss : ∃ A ∈ F, Disjoint A H) :
    ∃ J, H ⊆ J ∧ MaxMissed G F J := by
  classical
  let P := fun J => H ⊆ J ∧ TwoOn G J ∧ ∃ A ∈ F, Disjoint A J
  let pool := univ.filter P
  have ok : ∀ J, J ∈ pool ↔ P J := fun J => by simp only [pool,mem_filter,mem_univ,true_and]
  obtain ⟨J,hJ,best⟩ := exists_max_image pool Finset.card
    ⟨H,(ok H).mpr ⟨Subset.refl _,h,miss⟩⟩
  obtain ⟨sub,two,miss⟩ := (ok J).mp hJ
  refine ⟨J,sub,two,miss,fun K jk k2 km => ?_⟩
  have le := best K ((ok K).mpr ⟨sub.trans jk,k2,km⟩)
  exact (eq_of_subset_of_card_le jk le).ge

theorem TwoOn.max_off [Fintype V] (h : TwoOn G H) (da : Disjoint A H) :
    ∃ J, H ⊆ J ∧ BlockOff G J A := by
  obtain ⟨J,hj,hmax⟩ := h.max_missed (F := {A}) ⟨A,rfl,da⟩
  obtain ⟨B,hb,d⟩ := hmax.missed
  obtain rfl : B = A := hb
  exact ⟨J,hj,hmax.off rfl d⟩

theorem BlockOff.contains_path (h : BlockOff G H A) (hx : x ∈ H) (hy : y ∈ H)
    {p : G.Walk x y} (hp : p.IsPath) (da : Disjoint p.support.toFinset A) :
    p.support.toFinset ⊆ H :=
  subset_union_right.trans (h.maximal _ subset_union_left (h.two.add_path hx hy hp)
    (disjoint_union_right.mpr ⟨h.dis,da.symm⟩))

/-- Every path in the complement of H between two outer neighbour sets
must hit the entire subfamily avoiding H. -/
theorem MaxMissed.outer_hits (m : MaxMissed G F H) (hx : x ∈ H) (hy : y ∈ H)
    (ne : x ≠ y) (ex : G.Adj x u) (ey : G.Adj y v)
    {p : G.Walk u v} (hp : p.IsPath) (dh : Disjoint p.support.toFinset H) :
    Pairs.Hits 1 (avoiding F H) p.support.toFinset := by
  apply hits_iff.mpr
  rintro A ⟨fa,da⟩ dp
  let q := Walk.cons ex (p.concat ey.symm)
  have xn : x ∉ p.support := fun h =>
    disjoint_left.mp dh (List.mem_toFinset.mpr h) hx
  have yn : y ∉ p.support := fun h =>
    disjoint_left.mp dh (List.mem_toFinset.mpr h) hy
  have hq : q.IsPath := (hp.concat yn ey.symm).cons (by
    simp only [Walk.support_concat,List.mem_append,List.mem_singleton]
    exact fun h => h.elim xn ne)
  have avoid : Disjoint q.support.toFinset A := by
    apply Finset.disjoint_left.mpr
    intro t ht ta
    simp only [q,List.mem_toFinset,Walk.support_cons,Walk.support_concat,
      List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | h | rfl
    · exact disjoint_left.mp da ta hx
    · exact disjoint_left.mp dp ta (List.mem_toFinset.mpr h)
    · exact disjoint_left.mp da ta hy
  have hu : u ∈ q.support.toFinset := List.mem_toFinset.mpr (by
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ (p.concat ey.symm).start_mem_support)
  exact disjoint_left.mp dh (List.mem_toFinset.mpr p.start_mem_support)
    ((m.off fa da).contains_path hx hy hq avoid hu)

variable [Fintype V]

open scoped Classical in
/-- All neighbours of x outside H. -/
noncomputable def outer (G : SimpleGraph V) (H : Finset V) (x : V) : Finset V :=
  univ.filter fun v => G.Adj x v ∧ v ∉ H

theorem outer_mem : v ∈ outer G H x ↔ G.Adj x v ∧ v ∉ H := by
  classical
  simp only [outer,mem_filter,mem_univ,true_and]

theorem Link.leave (l : Link G H A) (d : Disjoint A H) :
    ∃ u ∈ outer G H l.x, ∃ p : G.Walk u l.y, Disjoint p.support.toFinset H := by
  have nn := Walk.not_nil_of_ne (p := l.p) (show l.x ≠ l.y from fun e =>
    disjoint_left.mp d l.hy (e ▸ l.hx))
  have clean : Disjoint l.p.tail.support.toFinset H := by
    apply Finset.disjoint_left.mpr
    intro v hv vh
    rw [List.mem_toFinset,l.p.support_tail_of_not_nil nn] at hv
    have := l.left _ vh (List.mem_of_mem_tail hv)
    exact start_notMem_tail l.isPath (this ▸ hv)
  exact ⟨_,outer_mem.mpr ⟨l.p.adj_snd nn,disjoint_left.mp clean
    (List.mem_toFinset.mpr l.p.tail.start_mem_support)⟩,l.p.tail,clean⟩

theorem Link.outer_joined (l r : Link G H A) (ca : ConnectedOn G A) (d : Disjoint A H) :
    ¬ Separator G (outer G H l.x) (outer G H r.x) H := by
  obtain ⟨u,hu,p,hp⟩ := l.leave d
  obtain ⟨v,hv,q,hq⟩ := r.leave d
  obtain ⟨b,hb⟩ := ca _ l.hy _ r.hy
  refine not_separator_iff.mpr ⟨u,hu,v,hv,(p.append b).append q.reverse,?_⟩
  rw [vertices_append,vertices_append,vertices_reverse,disjoint_union_left,disjoint_union_left]
  exact ⟨⟨hp,Disjoint.mono_left hb d⟩,hq⟩

theorem MaxMissed.outer_far (m : MaxMissed G F H) (hx : x ∈ H) (hy : y ∈ H)
    (ne : x ≠ y) (small : w < τ (avoiding F H)) :
    Disjoint (costBall G F H (outer G H x) w) (outer G H y) := by
  apply Finset.disjoint_left.mpr
  intro v hv hy'
  obtain ⟨u,hu,p,hp,_,dh,cp⟩ := costBall_path hv
  have hit := m.outer_hits hx hy ne (outer_mem.mp hu).1 (outer_mem.mp hy').1 hp dh
  rw [LargeTransversals.Upper.h,touching_eq_of_hits hit] at cp
  exact small.not_ge cp

/-- Disjoint link ends give pairwise disjoint cost balls in the complement
of a maximal missed set. No component-selection hypothesis is necessary:
the remaining ends of the links lie together on one connected member. -/
theorem MaxMissed.volume (m : MaxMissed G F H)
    (i : Intersecting F) (c : ∀ B ∈ F, ConnectedOn G B)
    (fa : A ∈ F) (da : Disjoint A H) (L : Linkage G H A k)
    (many : 2 ≤ k) (small : 2*w < τ (avoiding F H)) :
    k * w.choose 2 ≤ Fintype.card V := by
  let X := fun a : Fin k => outer G H (L.link a).x
  let B := fun a : Fin k => costBall G F H (X a) w
  have far : ∀ a b, a ≠ b → Disjoint (costBall G F H (X a) (2*w)) (X b) :=
    fun a b ne => m.outer_far (L.link a).hx (L.link b).hx
      (fun e => ne (L.x_injective e)) small
  have bd : ∀ a : Fin k, w.choose 2 ≤ (B a).card := by
    intro a
    obtain ⟨b,_,ne⟩ := exists_mem_ne (s := (univ : Finset (Fin k)))
      (by rw [card_univ,Fintype.card_fin]; omega) a
    exact costBall_card i c ((L.link a).outer_joined (L.link b) (c _ fa) da) (far _ _ ne.symm)
  have pd : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint B := by
    intro a _ b _ ne
    exact costBall_disjoint (far a b ne) (show w + w ≤ 2*w by omega)
  calc
    _ = ∑ _a : Fin k, w.choose 2 := by simp
    _ ≤ ∑ a : Fin k, (B a).card := sum_le_sum (fun a _ => bd a)
    _ = (univ.biUnion B).card := (card_biUnion pd).symm
    _ ≤ _ := card_le_univ _

end LargeTransversals.Upper

end

section

/-! # Finite circumference bounds from a marked missed two-connected subgraph -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

open Pairs

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {A H X : Finset V} {w r σ ℓ : ℕ} {z : V}

/-- The size of the exceptional family outside a maximal missed set
is bounded in terms of the available volume. -/
theorem MaxMissed.residual (m : MaxMissed G F H) (a : Marked G H X r)
    (i : Intersecting F) (c : ∀ B ∈ F, ConnectedOn G B)
    (mX : Minimum 1 (τ F) F X) (marks : 3 ≤ r)
    (small : Fintype.card V < ((r+1)/2) * w.choose 2) :
    τ (avoiding F H) ≤ 2*w := by
  by_contra! lt
  obtain ⟨A,fa,da⟩ := m.missed
  obtain ⟨L⟩ := a.member_links i c mX fa
  exact small.not_ge (m.volume i c fa da L (by omega) lt)

/-- A maximal missed block with enough marks has nearly full connectivity
to each member of the family. -/
theorem MaxMissed.many_links (m : MaxMissed G F H) (a : Marked G H X r)
    (i : Intersecting F) (c : ∀ B ∈ F, ConnectedOn G B)
    (mX : Minimum 1 (τ F) F X) (marks : 3 ≤ r)
    (small : Fintype.card V < ((r+1)/2) * w.choose 2) (fa : A ∈ F) :
    Nonempty (Linkage G A H (τ F - 2*w)) := by
  have residual := m.residual a i c mX marks small
  have hh := τ_le_h_add F H
  exact i.links c (by rw [i.h_eq fa]; omega) (by omega)

/-- The exact spacing inequality, before selecting the radius. The original
block need not have been maximal. -/
theorem TwoOn.marked_spacing (g : TwoOn G H) (miss : ∃ A ∈ F, Disjoint A H)
    (a : Marked G H X r) (i : Intersecting F) (mX : Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (marks : 3 ≤ r) (small : Fintype.card V < ((r+1)/2) * w.choose 2)
    {p : G.Walk z z} (hp : p.IsCycle) (ph : p.support.toFinset ⊆ H) :
    (τ F-2*w-1)*(4 + p.length) ≤ 2*ℓ + 2*(τ F-2*w-1)*σ := by
  obtain ⟨J,hj,m⟩ := g.max_missed miss
  obtain ⟨A,fa,da⟩ := m.missed
  have c : ∀ B ∈ F, ConnectedOn G B := fun _ h => (deficit _ h).connectedOn
  obtain ⟨L⟩ := m.many_links (a.mono hj) i c mX marks small fa
  have sp := m.two.spacing hp (ph.trans hj) (deficit _ fa) da L
    (t := 1) (fun j => (L.link j).length_pos da)
  rw [Nat.mul_one] at sp
  have := size _ fa
  omega

omit [Fintype V] [DecidableEq V] in
theorem spacing_arithmetic {k d : ℕ} (big : 16 ≤ k)
    (sp : (k-2*(k/8)-1)*(4+d) ≤ 2*ℓ + 2*(k-2*(k/8)-1)*σ) :
    k*d ≤ 4*ℓ + 2*k*σ ∧ (8*σ ≤ d → k*d ≤ 4*ℓ) := by
  let t := k-2*(k/8)-1
  change t*(4+d) ≤ 2*ℓ + 2*t*σ at sp
  have kt : 2*k ≤ 3*t := by unfold t; omega
  have kd := Nat.mul_le_mul_right d kt
  constructor
  · by_cases s : d ≤ 2*σ
    · nlinarith only [Nat.mul_le_mul_left k s, Nat.zero_le ℓ]
    · have s' : 2*σ ≤ d := by omega
      have q := Nat.mul_le_mul (show k ≤ 2*t by omega) (show d-2*σ ≤ d-2*σ from le_rfl)
      have h₁ := (Nat.mul_sub_left_distrib k d (2*σ)).symm
      have h₂ := (Nat.mul_sub_left_distrib (2*t) d (2*σ)).symm
      rw [Nat.sub_eq_iff_eq_add (Nat.mul_le_mul_left k s')] at h₁
      rw [Nat.sub_eq_iff_eq_add (Nat.mul_le_mul_left (2*t) s')] at h₂
      nlinarith only [h₁,h₂,q,sp,Nat.zero_le t]
  · intro h
    nlinarith only [sp,kd,Nat.mul_le_mul_left t h,Nat.zero_le t]

/-- Uniform bound valid even for cycles shorter than the additive error. -/
theorem TwoOn.marked_bound (g : TwoOn G H) (miss : ∃ A ∈ F, Disjoint A H)
    (a : Marked G H X r) (i : Intersecting F) (mX : Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (marks : 3 ≤ r) (big : 16 ≤ τ F)
    (small : Fintype.card V < ((r+1)/2) * ((τ F/8).choose 2))
    {p : G.Walk z z} (hp : p.IsCycle) (ph : p.support.toFinset ⊆ H) :
    τ F*p.length ≤ 4*ℓ + 2*τ F*σ ∧ (8*σ ≤ p.length → τ F*p.length ≤ 4*ℓ) :=
  spacing_arithmetic big (g.marked_spacing miss a i mX deficit size marks small hp ph)

/-- A single cubic size hypothesis guarantees enough room for the marked
block estimate, including the effects of integer rounding. -/
theorem marked_size (i : Intersecting F) (marks : τ F ≤ 6000*r)
    (small : 10^9 * Fintype.card V < (τ F)^3) :
    3 ≤ r ∧ 16 ≤ τ F ∧ Fintype.card V < ((r+1)/2) * ((τ F/8).choose 2) := by
  have upper := τ_le_univ i.empty_notMem
  have big : 18000 ≤ τ F := by
    by_contra! h
    have q := Nat.mul_le_mul upper (Nat.pow_le_pow_left h.le 2)
    rw [pow_succ' (τ F) 2] at small
    rw [show (18000 : ℕ)^2 = 324000000 by norm_num] at q
    omega
  refine ⟨by omega, by omega, ?_⟩
  let k := τ F
  let s := k/8
  have kb : 18000 ≤ k := big
  have q : k^2 ≤ 512 * s.choose 2 := by
    have prod := Nat.mul_le_mul (show k ≤ 16*s by unfold s; omega)
      (show k ≤ 16*(s-1) by unfold s; omega)
    have ev := Nat.choose_two_right s
    have pair : s*(s-1) = 2*s.choose 2 := by
      rw [ev, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
    nlinarith only [prod,pair]
  have p : k ≤ 12000 * ((r+1)/2) := by unfold k; omega
  have total := Nat.mul_le_mul p q
  change 10^9 * Fintype.card V < k^3 at small
  change Fintype.card V < ((r+1)/2) * s.choose 2
  rw [pow_succ'] at small
  nlinarith only [total,small,Nat.zero_le (Fintype.card V)]

/-- Circumference form for the small-deficit range. Every eligible cycle
inside the missed block satisfies the asserted upper bound. -/
theorem TwoOn.marked_circumference (g : TwoOn G H) (miss : ∃ A ∈ F, Disjoint A H)
    (a : Marked G H X r) (i : Intersecting F) (mX : Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (marks : τ F ≤ 6000*r) (small : 10^9 * Fintype.card V < (τ F)^3)
    {p : G.Walk z z} (hp : p.IsCycle) (ph : p.support.toFinset ⊆ H)
    (large : 8*σ ≤ p.length) : τ F*p.length ≤ 4*ℓ := by
  obtain ⟨m,b,s⟩ := marked_size i marks small
  exact (g.marked_bound miss a i mX deficit size m b s hp ph).2 large

omit [Fintype V] in
theorem TwoOn.union {B : Finset V} (a : TwoOn G A) (b : TwoOn G B)
    (n : 2 ≤ (A ∩ B).card) : TwoOn G (A ∪ B) := by
  refine ⟨a.1.trans (card_le_card subset_union_left),?_⟩
  intro S hs
  obtain ⟨v,hv,vs⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_le n)
  obtain ⟨va,vb⟩ := mem_inter.mp hv
  have eq : (A ∪ B) \ S = (A \ S) ∪ (B \ S) := by
    ext
    simp only [mem_union,mem_sdiff]
    tauto
  rw [eq]
  exact (a.2 S hs).union (b.2 S hs) (not_disjoint_iff.mpr
    ⟨v,mem_sdiff.mpr ⟨va,vs⟩,mem_sdiff.mpr ⟨vb,vs⟩⟩)

/-- A replacement cycle meeting the old marked block in at least two
vertices is subject to the same bound as long as it misses the same member. -/
theorem TwoOn.marked_extension (g : TwoOn G H) (fa : A ∈ F) (da : Disjoint A H)
    (a : Marked G H X r) (i : Intersecting F) (mX : Minimum 1 (τ F) F X)
    (deficit : ∀ B ∈ F, Deficit G B σ) (size : ∀ B ∈ F, B.card ≤ ℓ+1)
    (marks : τ F ≤ 6000*r) (small : 10^9 * Fintype.card V < (τ F)^3)
    {q : G.Walk z z} (hq : q.IsCycle) (dq : Disjoint A q.support.toFinset)
    (common : 2 ≤ (H ∩ q.support.toFinset).card)
    (large : 8*σ ≤ q.length) : τ F*q.length ≤ 4*ℓ :=
  (g.union (.of_cycle hq) common).marked_circumference
    ⟨A,fa,disjoint_union_right.mpr ⟨da,dq⟩⟩ (a.mono subset_union_left)
    i mX deficit size marks small hq subset_union_right large

end LargeTransversals.Upper

end

section

/-! # Circumference and ears in a fixed missed block -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {H J A X : Finset V} {x y z : V} {d : ℕ}

/-- The bound ranges over all cycles of the graph induced on H. -/
def CircBound (G : SimpleGraph V) (H : Finset V) (d : ℕ) : Prop :=
  ∀ x (p : G.Walk x x), p.IsCycle → p.support.toFinset ⊆ H → p.length ≤ d

theorem circBound_card (G : SimpleGraph V) (H : Finset V) : CircBound G H H.card := by
  intro x p hp sub
  rw [← cycle_card hp]
  exact card_le_card sub

theorem circBound_exists (G : SimpleGraph V) (H : Finset V) : ∃ d, CircBound G H d :=
  ⟨_,circBound_card G H⟩

open scoped Classical in
/-- Number of edges in a longest cycle inside H, with value zero for a forest. -/
noncomputable def circumference (G : SimpleGraph V) (H : Finset V) : ℕ :=
  Nat.find (circBound_exists G H)

theorem circumference_spec (G : SimpleGraph V) (H : Finset V) :
    CircBound G H (circumference G H) := by
  classical
  exact Nat.find_spec (circBound_exists G H)

theorem circumference_le (h : CircBound G H d) : circumference G H ≤ d := by
  classical
  exact Nat.find_min' (circBound_exists G H) h

theorem circumference_le_card (G : SimpleGraph V) (H : Finset V) :
    circumference G H ≤ H.card := circumference_le (circBound_card G H)

theorem le_circumference {p : G.Walk x x} (hp : p.IsCycle) (sub : p.support.toFinset ⊆ H) :
    p.length ≤ circumference G H := circumference_spec G H x p hp sub

theorem circumference_mono (G : SimpleGraph V) (sub : H ⊆ J) :
    circumference G H ≤ circumference G J :=
  circumference_le (fun _ _ hp ph => le_circumference hp (ph.trans sub))

theorem circumference_attained (pos : 0 < circumference G H) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.support.toFinset ⊆ H ∧
      p.length = circumference G H := by
  by_contra! bad
  have h : CircBound G H (circumference G H - 1) := by
    intro x p hp ph
    have := le_circumference hp ph
    have := bad x p hp ph
    omega
  have := circumference_le h
  omega

/-- Closing an exterior ear against a long arc of a prescribed cycle. -/
theorem close_long_ear {p : G.Walk z z} (hp : p.IsCycle)
    (hx : x ∈ p.support.toFinset) (hy : y ∈ p.support.toFinset) (ne : x ≠ y)
    {q : G.Walk x y} (hq : Exterior p.support.toFinset q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.support.toFinset ⊆ q.support.toFinset ∪ p.support.toFinset ∧
      2*q.length + p.length ≤ 2*c.length := by
  obtain ⟨b,hb,sub,len⟩ := cycle_longArc hp hy hx ne.symm
  have long : 2 ≤ b.length := by have := hp.three_le_length; omega
  have hc := close_cycle hq.1 hb (Or.inr long)
    (fun v hv hv' => hq.2 v hv (sub (List.mem_toFinset.mpr hv')))
  refine ⟨_,hc,?_,?_⟩
  · rw [vertices_append]
    exact union_subset_union (Subset.refl _) sub
  · rw [Walk.length_append]
    omega

/-- In particular, any new ear of the original cycle missing a fixed member
lies in its maximal block and has bounded length. -/
theorem BlockOff.ear_bound (j : BlockOff G J A) {p : G.Walk z z} (hp : p.IsCycle)
    (pj : p.support.toFinset ⊆ J)
    (hx : x ∈ p.support.toFinset) (hy : y ∈ p.support.toFinset) (ne : x ≠ y)
    {q : G.Walk x y} (hq : Exterior p.support.toFinset q) (da : Disjoint q.support.toFinset A) :
    2*q.length + p.length ≤ 2*circumference G J := by
  have qj := j.contains_path (pj hx) (pj hy) hq.1 da
  obtain ⟨c,hc,sub,bound⟩ := close_long_ear hp hx hy ne hq
  exact bound.trans (Nat.mul_le_mul_left _ (le_circumference hc (sub.trans (union_subset qj pj))))

theorem BlockOff.contains_two (j : BlockOff G J A) (h : TwoOn G H) (da : Disjoint A H)
    (n : 2 ≤ (J ∩ H).card) : H ⊆ J :=
  subset_union_right.trans (j.maximal _ subset_union_left (j.two.union h n)
    (disjoint_union_right.mpr ⟨j.dis,da⟩))

variable [Fintype V] {F : Set (Finset V)} {σ ℓ r : ℕ}

/-- In a two-connected set, every pair admits a path of at least half
the circumference, including when one or both vertices lie on the cycle. -/
theorem TwoOn.long_path (j : TwoOn G J) (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.support.toFinset ⊆ J ∧
      circumference G J ≤ 2*q.length := by
  rcases Nat.eq_zero_or_pos (circumference G J) with e | pos
  · obtain ⟨q,hq,sub⟩ := j.connected.path hx hy
    exact ⟨q,hq,sub,by rw [e]; omega⟩
  · obtain ⟨z,p,hp,pj,e⟩ := circumference_attained pos
    rw [← e]
    exact j.cycle_path hp pj hx hy ne

theorem TwoOn.circumference_bound (j : TwoOn G J) (miss : ∃ A ∈ F, Disjoint A J)
    (a : Marked G J X r) (i : Intersecting F) (mX : Pairs.Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A σ) (size : ∀ A ∈ F, A.card ≤ ℓ+1)
    (marks : τ F ≤ 6000*r) (small : 10^9 * Fintype.card V < (τ F)^3)
    (large : 8*σ ≤ circumference G J) : τ F*circumference G J ≤ 4*ℓ := by
  rcases Nat.eq_zero_or_pos (circumference G J) with e | pos
  · rw [e,Nat.mul_zero]
    exact Nat.zero_le _
  · obtain ⟨z,p,hp,pj,e⟩ := circumference_attained pos
    rw [← e] at large ⊢
    exact j.marked_circumference miss a i mX deficit size marks small hp pj large

theorem BlockOff.circumference_bound (j : BlockOff G J A) (fa : A ∈ F)
    (a : Marked G H X r) (i : Intersecting F) (mX : Pairs.Minimum 1 (τ F) F X)
    (deficit : ∀ B ∈ F, Deficit G B σ) (size : ∀ B ∈ F, B.card ≤ ℓ+1)
    (marks : τ F ≤ 6000*r) (small : 10^9 * Fintype.card V < (τ F)^3)
    (hj : H ⊆ J) (large : 8*σ ≤ circumference G H) : τ F*circumference G J ≤ 4*ℓ :=
  j.two.circumference_bound ⟨A,fa,j.dis⟩ (a.mono hj) i mX deficit size marks small
    (large.trans (circumference_mono G hj))

end LargeTransversals.Upper

end

section

/-! # Turning a path end using either side of an intact interval -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
    {u v w x y z a b : V}

/-- A path starting at the first vertex of another path and following
only its edges is a prefix. -/
theorem prefix_of_edges {p : G.Walk x y} {q : G.Walk x z}
    (hp : p.IsPath) (hq : q.IsPath) (sub : p.edges ⊆ q.edges) :
    ∃ r : G.Walk y z, q = p.append r := by
  induction p with
  | nil => exact ⟨q,rfl⟩
  | @cons x y u e p ih =>
    have first : s(x,y) ∈ q.edges := sub (by rw [Walk.edges_cons]; exact List.mem_cons_self)
    cases q with
    | nil => simp at first
    | @cons _ w z f q =>
      have eq : y = w := by
        simpa only [Walk.snd,Walk.getVert_cons_succ,Walk.getVert_zero] using
          hq.eq_snd_of_mem_edges first
      subst w
      have rest : p.edges ⊆ q.edges := by
        intro t ht
        have h := sub (List.mem_cons_of_mem _ ht)
        rw [Walk.edges_cons,List.mem_cons] at h
        rcases h with eq | h
        · subst t
          exact ((Walk.cons_isPath_iff e p).mp hp).2 (p.fst_mem_support_of_mem_edges ht) |>.elim
        · exact h
      obtain ⟨r,hr⟩ := ih hp.of_cons hq.of_cons rest
      exact ⟨r,by rw [Walk.cons_append,hr]⟩

/-- A walk using retained path edges cannot pass from the second piece
to the first while avoiding their joint. -/
theorem on_second {p : G.Walk w x} {q : G.Walk x v}
    (hpq : (p.append q).IsPath) {r : G.Walk y z}
    (sub : r.edges ⊆ (p.append q).edges)
    (hy : y ∈ q.support) (off : x ∉ r.support) : r.edges ⊆ q.edges := by
  induction r with
  | nil => simp
  | @cons y u z f r ih =>
    have edge : s(y,u) ∈ (p.append q).edges := sub (by
      rw [Walk.edges_cons]
      exact List.mem_cons_self)
    rw [Walk.edges_append,List.mem_append] at edge
    have right := edge.resolve_left fun left =>
      off (by
        rw [Walk.support_cons]
        exact List.mem_cons.mpr (Or.inl (join_unique hpq (p.fst_mem_support_of_mem_edges left) hy).symm))
    have inside := ih (fun _ ht => sub (List.mem_cons_of_mem _ ht))
      (q.snd_mem_support_of_mem_edges right) (fun hx => off (List.mem_cons_of_mem _ hx))
    intro t ht
    rw [Walk.edges_cons,List.mem_cons] at ht
    exact ht.elim (fun e => e.symm ▸ right) (fun h => inside h)

/-- If the first edge belongs to the forward piece, the whole segment
runs in that direction. -/
theorem joint_segment {p : G.Walk w x} {q : G.Walk x v}
    (hpq : (p.append q).IsPath) {r : G.Walk x z} (hr : r.IsPath)
    (sub : r.edges ⊆ (p.append q).edges) (first : s(x,r.snd) ∈ q.edges) :
    ∃ s : G.Walk z v, q = r.append s := by
  apply prefix_of_edges hr hpq.of_append_right
  cases r with
  | nil => simp
  | @cons _ y z f r =>
    simp only [Walk.snd,Walk.getVert_cons_succ,Walk.getVert_zero] at first
    have tail := on_second hpq (r := r) (fun _ h => sub (List.mem_cons_of_mem _ h))
      (q.snd_mem_support_of_mem_edges first) ((Walk.cons_isPath_iff f r).mp hr).2
    intro t ht
    rw [Walk.edges_cons,List.mem_cons] at ht
    exact ht.elim (fun e => e.symm ▸ first) (fun h => tail h)

/-- At least one of two intact segments leaving a common pivot with different
first edges goes towards the moving end. -/
theorem toward_end {p : G.Walk w v} (hp : p.IsPath)
    {l : G.Walk x a} {r : G.Walk x b}
    (hl : l.IsPath) (hr : r.IsPath) (nl : x ≠ a) (nr : x ≠ b)
    (diff : l.snd ≠ r.snd) (sl : l.edges ⊆ p.edges) (sr : r.edges ⊆ p.edges) :
    l.IsSubwalk p ∨ r.IsSubwalk p := by
  have fl := sl (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne nl))
  have fr := sr (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne nr))
  obtain ⟨s,t,eq⟩ := p.mem_support_iff_exists_append.mp (p.fst_mem_support_of_mem_edges fl)
  subst p
  rw [Walk.edges_append,List.mem_append] at fl fr
  by_cases f : s(x,l.snd) ∈ t.edges
  · obtain ⟨q,he⟩ := joint_segment hp hl sl f
    exact Or.inl ⟨s,q,by rw [he,Walk.append_assoc]⟩
  · have el := hp.of_append_left.eq_penultimate_of_mem_edges (fl.resolve_right f)
    have tr := fr.resolve_left fun a => diff (el.trans
      (hp.of_append_left.eq_penultimate_of_mem_edges a).symm)
    obtain ⟨q,he⟩ := joint_segment hp hr sr tr
    exact Or.inr ⟨s,q,by rw [he,Walk.append_assoc]⟩

theorem sides_disjoint {p : G.Walk u x} {b : G.Walk x y} {q : G.Walk y v}
    (simple : ((p.append b).append q).IsPath) (ne : x ≠ y) :
    p.support.Disjoint q.support := by
  apply List.disjoint_left.mpr
  intro z hz hz'
  have eq := join_unique simple (Walk.support_subset_support_append_left p b hz) hz'
  have eq' : (p.append (b.append q)).IsPath := by rwa [Walk.append_assoc]
  exact ne ((join_unique eq' hz (Walk.support_subset_support_append_right b q hz')).symm.trans eq)

variable [DecidableEq V]

/-- The certificate returned by a rotation. It specifies the surviving old
edges, the source of every vertex and the precise loss in length. -/
structure Turn (p : G.Walk w v) (c : G.Walk x v) (gap : G.Walk x z)
    (p' : G.Walk w z) : Prop where
  simple : p'.IsPath
  keep : ∀ e ∈ p.edges, e ∉ gap.edges → e ∈ p'.edges
  vertices : p'.support.toFinset ⊆ p.support.toFinset ∪ c.support.toFinset
  length : p'.length + gap.length = p.length + c.length

/-- Remove the gap, join its pivot to the moving end by the new cable,
and reverse the remainder. -/
theorem turn_subwalk {p : G.Walk w v} (hp : p.IsPath)
    {c : G.Walk x v} (hc : Exterior p.support.toFinset c)
    {gap : G.Walk x z} (ne : x ≠ z) (sub : gap.IsSubwalk p) :
    ∃ p' : G.Walk w z, Turn p c gap p' := by
  obtain ⟨a,b,eq⟩ := sub
  subst p
  have dis := sides_disjoint hp ne
  have ac : (a.append c).IsPath := by
    apply join_path hp.of_append_left.of_append_left hc.1
    intro t ht ht'
    have mem := Walk.support_subset_support_append_left (a.append gap) b
      (Walk.support_subset_support_append_left a gap ht)
    exact (hc.2 t ht' (List.mem_toFinset.mpr mem)).resolve_right
      (fun eq => dis ht (eq.symm ▸ b.end_mem_support))
  refine ⟨(a.append c).append b.reverse,?_,?_,?_,?_⟩
  · apply join_path ac hp.of_append_right.reverse
    intro t ht ht'
    rw [Walk.support_reverse,List.mem_reverse] at ht'
    rcases (Walk.mem_support_append_iff _ _).mp ht with h | h
    · exact (dis h ht').elim
    · have mem := Walk.support_subset_support_append_right (a.append gap) b ht'
      exact (hc.2 t h (List.mem_toFinset.mpr mem)).resolve_left
        (fun eq => dis (eq.symm ▸ a.end_mem_support) ht')
  · intro e he out
    simp only [Walk.edges_append,List.mem_append,Walk.edges_reverse,List.mem_reverse] at he ⊢
    exact he.imp (fun h => Or.inl (h.resolve_right out)) id
  · intro t ht
    simp only [vertices_append,vertices_reverse,mem_union] at ht ⊢
    tauto
  · simp only [Walk.length_append,Walk.length_reverse]
    omega

theorem turn_endpoint {p : G.Walk w v} (hp : p.IsPath)
    {c : G.Walk x v} (hc : Exterior p.support.toFinset c)
    {l : G.Walk x a} {r : G.Walk x b}
    (hl : l.IsPath) (hr : r.IsPath) (nl : x ≠ a) (nr : x ≠ b)
    (diff : l.snd ≠ r.snd) (sl : l.edges ⊆ p.edges) (sr : r.edges ⊆ p.edges) :
    (∃ p' : G.Walk w a, Turn p c l p') ∨ (∃ p' : G.Walk w b, Turn p c r p') :=
  (toward_end hp hl hr nl nr diff sl sr).imp (turn_subwalk hp hc nl) (turn_subwalk hp hc nr)

end LargeTransversals.Upper

end

section

/-! # Coordinate intervals on an intact path -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b u v : V}
    {i j x y l r : ℕ}

/-- The ith edge, with the zero-based indexing of the original path. -/
def railEdge (p : G.Walk a b) (i : ℕ) : Sym2 V :=
  s(p.getVert i,p.getVert (i+1))

theorem railEdge_mem (p : G.Walk a b) (hi : i < p.length) : railEdge p i ∈ p.edges :=
  (p.mk_mem_edges_iff_exists).mpr ⟨i,hi,rfl⟩

theorem railEdge_inj {p : G.Walk a b} (hp : p.IsPath)
    (hi : i < p.length) (hj : j < p.length) (h : railEdge p i = railEdge p j) : i = j := by
  rcases Sym2.eq_iff.mp h with ⟨e,_⟩ | ⟨e,f⟩
  · exact hp.getVert_injOn hi.le hj.le e
  · have := hp.getVert_injOn hi.le hj e
    have := hp.getVert_injOn hi hj.le f
    omega

/-- Undirected gap, specified by endpoints on the original line. -/
def RailGap (p : G.Walk a b) (x y : ℕ) (e : Sym2 V) : Prop :=
  ∃ i, min x y ≤ i ∧ i < max x y ∧ e = railEdge p i

namespace RailGap

theorem symm {p : G.Walk a b} {e : Sym2 V} (h : RailGap p x y e) : RailGap p y x e := by
  rwa [RailGap,min_comm,max_comm]

theorem mem_edges {p : G.Walk a b} {e : Sym2 V} (h : RailGap p x y e)
    (hx : x ≤ p.length) (hy : y ≤ p.length) : e ∈ p.edges := by
  obtain ⟨i,_,hi,rfl⟩ := h
  exact railEdge_mem p (hi.trans_le (max_le hx hy))

theorem separate {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ≤ p.length) (hy : y ≤ p.length)
    (hl : l ≤ p.length) (hr : r ≤ p.length)
    (apart : max x y ≤ min l r ∨ max l r ≤ min x y)
    {e : Sym2 V} (h : RailGap p x y e) : ¬ RailGap p l r e := by
  obtain ⟨i,il,iu,rfl⟩ := h
  rintro ⟨j,jl,ju,e⟩
  have := railEdge_inj hp (iu.trans_le (max_le hx hy)) (ju.trans_le (max_le hl hr)) e
  omega

theorem of_slice {p : G.Walk a b} (h : x ≤ y) (hy : y ≤ p.length)
    {e : Sym2 V} (he : e ∈ (walkSlice p h).edges) : RailGap p x y e := by
  induction e using Sym2.inductionOn with
  | _ z w =>
    obtain ⟨i,hi,eq⟩ := ((walkSlice p h).mk_mem_edges_iff_exists).mp he
    rw [walkSlice_length _ h hy] at hi
    rw [walkSlice_getVert _ h hi.le,walkSlice_getVert _ h hi] at eq
    exact ⟨x+i,by omega,by omega,eq.symm⟩

end RailGap

/-- The edges required for a given gap are still available on the current path. -/
def Intact (p : G.Walk a b) (q : G.Walk u v) (i j : ℕ) : Prop :=
  ∀ e, RailGap p i j e → e ∈ q.edges

theorem Intact.reverse {p : G.Walk a b} {q : G.Walk u v}
    (h : Intact p q i j) : Intact p q.reverse i j := by
  intro e he
  rw [Walk.edges_reverse,List.mem_reverse]
  exact h _ he

theorem railEdge_not_seam {p : G.Walk a b} (hp : p.IsPath) (big : 2 ≤ p.length)
    (hx : x ≤ p.length) (hy : y ≤ p.length) : ¬ RailGap p x y s(a,b) := by
  intro e
  exact (show 2 ≤ 1 from (hp.length_eq_one_of_mem_edges (e.mem_edges hx hy)) ▸ big).not_gt
    (by decide)

variable [DecidableEq V]

/-- A coordinate form of an endpoint turn. The moving end changes to z
while all edges outside the chosen original gap are retained. -/
structure RailTurn (p : G.Walk a b) (q : G.Walk u v) (x z : ℕ)
    (c : G.Walk (p.getVert x) v) (q' : G.Walk u (p.getVert z)) : Prop where
  simple : q'.IsPath
  keep : ∀ e ∈ q.edges, ¬ RailGap p x z e → e ∈ q'.edges
  vertices : q'.support.toFinset ⊆ q.support.toFinset ∪ c.support.toFinset
  length : q'.length + Nat.dist x z = q.length + c.length

theorem rail_turn {p : G.Walk a b} (hp : p.IsPath)
    {q : G.Walk u v} (hq : q.IsPath)
    {c : G.Walk (p.getVert x) v} (hc : Exterior q.support.toFinset c)
    (hl : l < x) (hr : x < r) (bound : r ≤ p.length)
    (il : Intact p q x l) (ir : Intact p q x r) :
    (∃ q' : G.Walk u (p.getVert l), RailTurn p q x l c q') ∨
    (∃ q' : G.Walk u (p.getVert r), RailTurn p q x r c q') := by
  have xb := hr.le.trans bound
  have lb := hl.le.trans xb
  let L := (walkSlice p hl.le).reverse
  let R := walkSlice p hr.le
  have sl : ∀ e ∈ L.edges, RailGap p x l e := by
    intro e he
    unfold L at he
    rw [Walk.edges_reverse,List.mem_reverse] at he
    exact (RailGap.of_slice hl.le xb he).symm
  have sr : ∀ e ∈ R.edges, RailGap p x r e := fun _ h => RailGap.of_slice hr.le bound h
  have nl : p.getVert x ≠ p.getVert l := fun e => hl.ne (hp.getVert_injOn lb xb e.symm)
  have nr : p.getVert x ≠ p.getVert r := fun e => hr.ne (hp.getVert_injOn xb bound e)
  have ll : L.length = x-l := by unfold L; rw [Walk.length_reverse,walkSlice_length _ _ xb]
  have lr : R.length = r-x := walkSlice_length _ _ bound
  have diff : L.snd ≠ R.snd := by
    intro e
    have a := sl _ (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne nl))
    have b := sr _ (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne nr))
    rw [e] at a
    exact RailGap.separate hp xb lb xb bound (by omega) a b
  rcases turn_endpoint hq hc (walkSlice_path hp hl.le).reverse (walkSlice_path hp hr.le)
    nl nr diff (fun _ h => il _ (sl _ h)) (fun _ h => ir _ (sr _ h)) with ⟨q',h⟩ | ⟨q',h⟩
  · refine Or.inl ⟨q',h.simple,fun e he out => h.keep e he (fun he' => out (sl e he')),
      h.vertices,?_⟩
    have hlen : q'.length + L.length = q.length + c.length := h.length
    rw [ll] at hlen
    unfold Nat.dist
    omega
  · refine Or.inr ⟨q',h.simple,fun e he out => h.keep e he (fun he' => out (sr e he')),
      h.vertices,?_⟩
    have hlen : q'.length + R.length = q.length + c.length := h.length
    rw [lr] at hlen
    unfold Nat.dist
    omega

end LargeTransversals.Upper

end

section

/-! # Preserving a closing edge under path rotations -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
    {a b x y z : V} {i j σ : ℕ}

private theorem open_forward {p : G.Walk z z} (hp : p.IsCycle) {h : G.Adj x y}
    (sub : h.toWalk.IsSubwalk p) :
    ∃ q : G.Walk y x, q.IsPath ∧ s(x,y) ∉ q.edges ∧ q.length + 1 = p.length := by
  obtain ⟨l,r,e⟩ := sub
  subst p
  rw [← Walk.append_assoc] at hp
  have hc := cycle_swap hp
  rw [← Walk.append_assoc] at hc
  have hn : ¬ h.toWalk.Nil := Walk.not_nil_of_ne h.ne
  have ht := (Walk.isTrail_append _ _).mp hc.isTrail
  refine ⟨r.append l,hc.isPath_of_append_right hn,
    ht.2.2 (by rw [h.edges_toWalk]; exact List.mem_singleton_self _),?_⟩
  simp only [Walk.length_append,h.length_toWalk]
  omega

/-- Open a cycle at a specified unoriented edge, with the desired orientation
of the resulting path. The edge is not traversed anywhere else. -/
theorem open_at_edge {p : G.Walk z z} (hp : p.IsCycle) (he : s(x,y) ∈ p.edges) :
    ∃ q : G.Walk x y, q.IsPath ∧ s(x,y) ∉ q.edges ∧ q.length + 1 = p.length := by
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges (p.adj_of_mem_edges he)).mpr he with h | h
  · obtain ⟨q,hq,out,len⟩ := open_forward hp h
    exact ⟨q.reverse,hq.reverse,by rwa [Walk.edges_reverse,List.mem_reverse],
      by rwa [Walk.length_reverse]⟩
  · obtain ⟨q,hq,out,len⟩ := open_forward hp h
    exact ⟨q,hq,by rwa [Sym2.eq_swap],len⟩

theorem RailGap.middle {p : G.Walk a b} {l : G.Walk a x} {q : G.Walk x y} {r : G.Walk y b}
    (e : p = l.append (q.append r)) (h : i ≤ j)
    (hl : l.length = i) (hq : q.length = j-i) {edge : Sym2 V} (mem : edge ∈ q.edges) :
    RailGap p i j edge := by
  subst p
  induction edge using Sym2.inductionOn with
  | _ z w =>
    obtain ⟨n,hn,eq⟩ := (q.mk_mem_edges_iff_exists).mp mem
    refine ⟨i+n,by omega,by omega,?_⟩
    have point : ∀ m ≤ q.length, (l.append (q.append r)).getVert (i+m) = q.getVert m := by
      intro m hm
      rw [Walk.getVert_append,hl,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        Walk.getVert_append',ite_eq_left hm]
    rw [railEdge,point _ hn.le,Nat.add_assoc,point _ hn,eq]

variable [DecidableEq V] {P : Finset V}

/-- A cycle may carry a protected edge. It may have been added to the
graph temporarily to close a fixed-end path. -/
structure ProtectedLoop (G : SimpleGraph V) (P : Finset V) (σ : ℕ) where
  x : V
  y : V
  p : G.Walk x y
  hp : p.IsPath
  verts : p.support.toFinset = P
  big : 2 ≤ p.length
  seam : G.Adj x y
  best : ∀ z (q : G.Walk z z), q.IsCycle → s(x,y) ∈ q.edges → q.length ≤ p.length + 1 + σ

/-- Close the track in a supergraph. Any competing cycle retaining the
seam opens to an honest path of the original graph. -/
theorem Track.close (t : Track G P σ) (big : 2 ≤ t.p.length) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Nonempty (ProtectedLoop H P σ) := by
  let H : SimpleGraph V := G ⊔ fromEdgeSet {s(t.x,t.y)}
  have le : G ≤ H := le_sup_left
  have ne : t.x ≠ t.y := fun e => (show 0 < t.p.length by omega).ne'
    (Walk.length_eq_zero_iff.mpr (t.hp.nil_iff_eq.mpr e))
  have seam : H.Adj t.x t.y := Or.inr ⟨rfl,ne⟩
  refine ⟨H,le,⟨⟨t.x,t.y,t.p.mapLe le,t.hp.mapLe le,?_,?_,seam,?_⟩⟩⟩
  · rw [Walk.support_mapLe_eq_support]; exact t.verts
  · rwa [Walk.length_mapLe]
  · intro z q hq he
    obtain ⟨r,hr,fresh,len⟩ := open_at_edge hq he
    have present : ∀ f ∈ r.edges, f ∈ G.edgeSet := by
      intro f hf
      have edge := r.edges_subset_edgeSet hf
      rw [show H = G ⊔ fromEdgeSet {s(t.x,t.y)} from rfl,
        edgeSet_sup,edgeSet_fromEdgeSet,Set.mem_union] at edge
      exact edge.resolve_right fun h => fresh ((show f = s(t.x,t.y) from h.1) ▸ hf)
    have b := t.best (r.transfer G present) (hr.transfer present)
    rw [Walk.length_transfer] at b
    rw [Walk.length_mapLe]
    omega

namespace ProtectedLoop

variable (t : ProtectedLoop G P σ)

theorem card : P.card = t.p.length + 1 := (congrArg Finset.card t.verts).symm.trans (path_card t.hp)

theorem mem (i : ℕ) : t.p.getVert i ∈ P := by
  exact (congrArg (fun S : Finset V => t.p.getVert i ∈ S) t.verts).mp
    (List.mem_toFinset.mpr (t.p.getVert_mem_support i))

def idx (v : V) : ℕ := t.p.support.idxOf v

theorem getVert_idx {v : V} (h : v ∈ P) : t.p.getVert (t.idx v) = v := by
  apply t.p.getVert_support_idxOf
  rwa [← List.mem_toFinset,t.verts]

theorem idx_le {v : V} (h : v ∈ P) : t.idx v ≤ t.p.length := by
  have lt := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (t.verts.symm ▸ h))
  rw [Walk.length_support] at lt
  exact Nat.le_of_lt_succ lt

theorem idx_inj {u v : V} (hu : u ∈ P) (hv : v ∈ P) (e : t.idx u = t.idx v) :
    u = v := by rw [← t.getVert_idx hu,← t.getVert_idx hv,e]

/-- After deleting the gap from i to j, the remaining path contains the seam. -/
structure Opening (t : ProtectedLoop G P σ) (i j : ℕ)
    (q : G.Walk (t.p.getVert i) (t.p.getVert j)) : Prop where
  simple : q.IsPath
  vertices : q.support.toFinset ⊆ P
  keep : ∀ e ∈ t.p.edges, ¬ RailGap t.p i j e → e ∈ q.edges
  seam : s(t.x,t.y) ∈ q.edges
  length : q.length + Nat.dist i j = t.p.length + 1

theorem open_lt (lt : i < j) (le : j ≤ t.p.length) :
    ∃ q : G.Walk (t.p.getVert i) (t.p.getVert j), t.Opening i j q := by
  obtain ⟨l,b,r,e,ll,lb,_⟩ := cut_walk (p := t.p) lt.le le rfl rfl
  have hp : (l.append (b.append r)).IsPath := e ▸ t.hp
  rw [Walk.append_assoc] at hp
  have dis := sides_disjoint hp (fun h => lt.ne (t.hp.getVert_injOn (lt.le.trans le) le h))
  refine ⟨l.reverse.append (.cons t.seam r.reverse),?_,?_,?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,
      List.nodup_append',Walk.support_reverse,Walk.support_reverse]
    exact ⟨by simpa using hp.of_append_left.of_append_left.support_nodup,
      by simpa using hp.of_append_right.support_nodup, List.disjoint_left.mpr fun _ ha hb =>
        dis (List.mem_reverse.mp ha) (List.mem_reverse.mp hb)⟩
  · intro v hv
    rw [List.mem_toFinset,Walk.support_append,Walk.support_cons,List.tail_cons,List.mem_append,
      Walk.support_reverse,Walk.support_reverse,List.mem_reverse,List.mem_reverse] at hv
    rw [← t.verts,List.mem_toFinset,congrArg Walk.support e,
      Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact hv.imp id Or.inr
  · intro f hf out
    rw [congrArg Walk.edges e,Walk.edges_append,Walk.edges_append,
      List.mem_append,List.mem_append] at hf
    rw [Walk.edges_append,List.mem_append,Walk.edges_cons,List.mem_cons,
      Walk.edges_reverse,Walk.edges_reverse,List.mem_reverse,List.mem_reverse]
    rcases hf with h | h | h
    · exact Or.inl h
    · exact (out (RailGap.middle e lt.le ll lb h)).elim
    · exact Or.inr (Or.inr h)
  · rw [Walk.edges_append,List.mem_append,Walk.edges_cons]
    exact Or.inr List.mem_cons_self
  · have l := congrArg Walk.length e
    simp only [Walk.length_append,Walk.length_cons,Walk.length_reverse,Nat.dist] at l ⊢
    omega

theorem open_gap (hi : i ≤ t.p.length) (hj : j ≤ t.p.length) (ne : i ≠ j) :
    ∃ q : G.Walk (t.p.getVert i) (t.p.getVert j), t.Opening i j q := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact t.open_lt h hj
  obtain ⟨q,hq⟩ := t.open_lt h hi
  refine ⟨q.reverse,hq.simple.reverse,?_,?_,?_,?_⟩
  · rw [vertices_reverse]
    exact hq.vertices
  · intro e he out
    rw [Walk.edges_reverse,List.mem_reverse]
    exact hq.keep e he fun h => out h.symm
  · rw [Walk.edges_reverse,List.mem_reverse]
    exact hq.seam
  · rw [Walk.length_reverse,Nat.dist_comm]
    exact hq.length

end ProtectedLoop

end LargeTransversals.Upper

end
