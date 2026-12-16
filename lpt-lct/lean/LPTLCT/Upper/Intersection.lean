module

public import LPTLCT.Upper.Menger

@[expose] public section

section

/-! # Splicing paths, cutting cycles and measuring deficit -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V}

section Splicing

theorem start_notMem_tail {p : G.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h : (x :: p.support.tail).Nodup := by
    rw [p.cons_tail_support]
    exact hp.support_nodup
  exact (List.nodup_cons.mp h).1

/-- Two simple paths can be concatenated if they meet only at the joint. -/
theorem join_path {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : ∀ v ∈ p.support, v ∈ q.support → v = y) : (p.append q).IsPath := by
  refine (Walk.isPath_append _ _).mpr ⟨hp,hq.tail,List.disjoint_left.mpr ?_⟩
  intro v hv hv'
  exact start_notMem_tail hq (hd v hv (List.mem_of_mem_tail hv') ▸ hv')

/-- A vertex common to two consecutive pieces of a path is their joint. -/
theorem join_unique {p : G.Walk x y} {q : G.Walk y z}
    (hpq : (p.append q).IsPath) {v : V} (hv : v ∈ p.support) (hv' : v ∈ q.support) :
    v = y :=
  by_contradiction fun h => hpq.ne_of_mem_support_of_append h hv hv' rfl

/-- Close two internally disjoint paths. The length condition rules out traversing
a single edge twice. -/
theorem close_cycle {p : G.Walk x y} {q : G.Walk y x}
    (hp : p.IsPath) (hq : q.IsPath) (hl : 2 ≤ p.length ∨ 2 ≤ q.length)
    (hd : ∀ v ∈ p.support, v ∈ q.support → v = x ∨ v = y) :
    (p.append q).IsCycle := by
  refine hp.isCycle_append hq (List.disjoint_left.mpr ?_) hl
  intro v hv hv'
  rcases hd v (List.mem_of_mem_tail hv) (List.mem_of_mem_tail hv') with h | h
  · exact start_notMem_tail hp (h ▸ hv)
  · exact start_notMem_tail hq (h ▸ hv')

theorem join_cycle {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hl : 2 ≤ p.length) (hd : ∀ v ∈ p.support, v ∈ q.support → v = x ∨ v = y) :
    (p.append q.reverse).IsCycle := by
  apply close_cycle hp hq.reverse (Or.inl hl)
  intro v hv hv'
  exact hd v hv (by simpa only [Walk.support_reverse,List.mem_reverse] using hv')

/-- A nontrivial path has at least one edge. -/
theorem path_length_pos {p : G.Walk x y} (h : x ≠ y) : 0 < p.length :=
  Nat.pos_of_ne_zero fun h0 => Walk.not_nil_of_ne h (Walk.length_eq_zero_iff.mp h0)

end Splicing

variable [DecidableEq V] {A B : Finset V} {σ : ℕ}

theorem vertices_append (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
  ext
  simp only [List.mem_toFinset, Walk.mem_support_append_iff, mem_union]

theorem vertices_reverse (p : G.Walk x y) :
    p.reverse.support.toFinset = p.support.toFinset := by
  ext
  simp only [List.mem_toFinset, Walk.support_reverse, List.mem_reverse]

theorem vertices_rotate (p : G.Walk x x) (h : y ∈ p.support) :
    (p.rotate _ h).support.toFinset = p.support.toFinset := by
  ext
  simp only [List.mem_toFinset,Walk.mem_support_rotate_iff]

theorem path_card {p : G.Walk x y} (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]

theorem cycle_open {p : G.Walk x x} (hp : p.IsCycle) :
    p.tail.support.toFinset = p.support.toFinset := by
  ext v
  rw [List.mem_toFinset,List.mem_toFinset,p.support_tail_of_not_nil hp.not_nil]
  refine ⟨List.mem_of_mem_tail, fun hv => ?_⟩
  rcases p.mem_support_iff.mp hv with rfl | h
  · exact Walk.end_mem_tail_support hp.not_nil
  · exact h

theorem cycle_card {p : G.Walk x x} (hp : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  rw [← cycle_open hp,path_card hp.isPath_tail,Walk.length_tail]
  exact Nat.sub_add_cancel (le_trans (by decide) hp.three_le_length)

theorem path_read_order {p : G.Walk x y} (hp : p.IsPath) :
    (Route.read p).order = p.length + 1 := path_card hp

theorem cycle_read_order {p : G.Walk x x} (hp : p.IsCycle) :
    (Route.read p).order = p.length := cycle_card hp

/-- Two arcs of the same simple cycle with prescribed, distinct ends. -/
theorem cycle_arcs {p : G.Walk x x} (hc : p.IsCycle)
    (hu : u ∈ p.support.toFinset) (hv : v ∈ p.support.toFinset) (hne : u ≠ v) :
    ∃ (a : G.Walk u v) (b : G.Walk v u), a.IsPath ∧ b.IsPath ∧
      (a.append b).IsCycle ∧ a.length + b.length = p.length ∧
      a.support.toFinset ∪ b.support.toFinset = p.support.toFinset := by
  have hu' := List.mem_toFinset.mp hu
  let q := p.rotate _ hu'
  have hv' : v ∈ q.support :=
    (p.mem_support_rotate_iff _ hu').mpr (List.mem_toFinset.mp hv)
  obtain ⟨a,b,hab⟩ := q.mem_support_iff_exists_append.mp hv'
  have hc' : (a.append b).IsCycle := by
    rw [← hab]
    exact (Walk.isCycle_rotate hu').mpr hc
  refine ⟨a,b,hc'.isPath_of_append_left (Walk.not_nil_of_ne hne.symm),
    hc'.isPath_of_append_right (Walk.not_nil_of_ne hne), hc', ?_, ?_⟩
  · rw [← Walk.length_append,← hab]
    exact p.length_rotate _ _
  · rw [← vertices_append,← hab]
    exact vertices_rotate p hu'

theorem cycle_longArc {p : G.Walk x x} (hc : p.IsCycle)
    (hu : u ∈ p.support.toFinset) (hv : v ∈ p.support.toFinset) (hne : u ≠ v) :
    ∃ q : G.Walk u v, q.IsPath ∧ q.support.toFinset ⊆ p.support.toFinset ∧
      p.length ≤ 2*q.length := by
  obtain ⟨a,b,ha,hb,_,hlen,hvert⟩ := cycle_arcs hc hu hv hne
  rcases le_total a.length b.length with h | h
  · refine ⟨b.reverse,hb.reverse,?_,?_⟩
    · rw [vertices_reverse,← hvert]
      exact subset_union_right
    · rw [Walk.length_reverse]
      omega
  · refine ⟨a,ha,?_,by omega⟩
    rw [← hvert]
    exact subset_union_left

/-- A member is either a path within σ of optimum for its own ends, or a
cycle within σ of the global circumference. All lengths here count edges. -/
def Deficit (G : SimpleGraph V) (A : Finset V) (σ : ℕ) : Prop :=
  (∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.toFinset = A ∧
    ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length + σ) ∨
  (∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.support.toFinset = A ∧
    ∀ y (q : G.Walk y y), q.IsCycle → q.length ≤ p.length + σ)

/-- Opening a cycle at one edge retains all of its vertices. -/
theorem Deficit.openPath (h : Deficit G A σ) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.toFinset = A := by
  rcases h with ⟨x,y,p,hp,heq,_⟩ | ⟨x,p,hp,heq,_⟩
  · exact ⟨x,y,p,hp,heq⟩
  · exact ⟨_,x,p.tail,hp.isPath_tail,(cycle_open hp).trans heq⟩

theorem Deficit.nonempty (h : Deficit G A σ) : A.Nonempty := by
  obtain ⟨x,_,p,_,rfl⟩ := h.openPath
  exact ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩

theorem path_deficit {P : Route V} (hp : Route.Best (Route.Path G) P) :
    Deficit G P.verts 0 := by
  obtain ⟨⟨x,y,p,hp,rfl⟩,best⟩ := hp
  refine Or.inl ⟨x,y,p,hp,rfl,fun q hq => ?_⟩
  have h := best (Route.read q) ⟨x,y,q,hq,rfl⟩
  rw [path_read_order hq,path_read_order hp] at h
  omega

theorem cycle_deficit {P : Route V} (hp : Route.Best (Route.Cycle G) P) :
    Deficit G P.verts 0 := by
  obtain ⟨⟨x,p,hp,rfl⟩,best⟩ := hp
  refine Or.inr ⟨x,p,hp,rfl,fun y q hq => ?_⟩
  have h := best (Route.read q) ⟨y,q,hq,rfl⟩
  rwa [cycle_read_order hq,cycle_read_order hp] at h

end LargeTransversals.Upper

end

section

/-! # Reversing links and joining them through an auxiliary set -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V}
    {A B : Finset V} {k : ℕ}

/-- A path meeting the specified set only, if at all, at its ends. -/
def Exterior (A : Finset V) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ ∀ v ∈ p.support, v ∈ A → v = x ∨ v = y

theorem Exterior.reverse {p : G.Walk x y} (h : Exterior A p) :
    Exterior A p.reverse := by
  refine ⟨h.1.reverse,fun v hv ha => ?_⟩
  exact (h.2 v (by simpa only [Walk.support_reverse,List.mem_reverse] using hv) ha).symm

namespace Link

def reverse (l : Link G A B) : Link G B A where
  x := l.y
  y := l.x
  hx := l.hy
  hy := l.hx
  p := l.p.reverse
  isPath := l.isPath.reverse
  left := fun v hv hs => l.right v hv (by simpa only [Walk.support_reverse,List.mem_reverse] using hs)
  right := fun v hv hs => l.left v hv (by simpa only [Walk.support_reverse,List.mem_reverse] using hs)

@[simp] theorem reverse_x (l : Link G A B) : l.reverse.x = l.y := rfl
@[simp] theorem reverse_y (l : Link G A B) : l.reverse.y = l.x := rfl
@[simp] theorem reverse_p (l : Link G A B) : l.reverse.p = l.p.reverse := rfl

theorem length_pos (l : Link G A B) (hd : Disjoint A B) :
    0 < l.p.length := by
  apply path_length_pos
  intro e
  exact disjoint_left.mp hd l.hx (e.symm ▸ l.hy)

/-- The walk assembled from two links and a path joining their ends. -/
def across (l r : Link G A B) (q : G.Walk l.y r.y) : G.Walk l.x r.x :=
  (l.p.append q).append r.p.reverse

@[simp] theorem length_across (l r : Link G A B) (q : G.Walk l.y r.y) :
    (l.across r q).length = l.p.length + q.length + r.p.length := by
  rw [across,Walk.length_append,Walk.length_append,Walk.length_reverse]

variable [DecidableEq V]

@[simp] theorem verts_reverse (l : Link G A B) : l.reverse.verts = l.verts :=
  vertices_reverse _

theorem vertices_across (l r : Link G A B) (q : G.Walk l.y r.y) :
    (l.across r q).support.toFinset = l.verts ∪ q.support.toFinset ∪ r.verts := by
  rw [across,vertices_append,vertices_append,vertices_reverse]
  rfl

theorem x_ne {l r : Link G A B} (d : Disjoint l.verts r.verts) : l.x ≠ r.x := by
  intro e
  exact disjoint_left.mp d l.x_mem (e.symm ▸ r.x_mem)

theorem y_ne {l r : Link G A B} (d : Disjoint l.verts r.verts) : l.y ≠ r.y := by
  intro e
  exact disjoint_left.mp d l.y_mem (e.symm ▸ r.y_mem)

/-- The terminal sets may meet. A trivial link can still be used at either end. -/
theorem across_path {l r : Link G A B} (d : Disjoint l.verts r.verts)
    {q : G.Walk l.y r.y} (hq : q.IsPath) (sub : q.support.toFinset ⊆ B) :
    (l.across r q).IsPath := by
  have hl : (l.p.append q).IsPath := join_path l.isPath hq
    (fun v hv hv' => l.right v (sub (List.mem_toFinset.mpr hv')) hv)
  apply join_path hl r.isPath.reverse
  intro v hv hv'
  rw [Walk.support_reverse,List.mem_reverse] at hv'
  rcases (Walk.mem_support_append_iff _ _).mp hv with h | h
  · exact (disjoint_left.mp d (mem_verts.mpr h) (mem_verts.mpr hv')).elim
  · exact r.right _ (sub (List.mem_toFinset.mpr h)) hv'

theorem across_exterior {l r : Link G A B} (d : Disjoint l.verts r.verts)
    (dab : Disjoint A B) {q : G.Walk l.y r.y} (hq : q.IsPath)
    (sub : q.support.toFinset ⊆ B) : Exterior A (l.across r q) := by
  refine ⟨across_path d hq sub, fun v hv ha => ?_⟩
  have h := List.mem_toFinset.mpr hv
  rw [vertices_across,mem_union,mem_union] at h
  rcases h with (h | h) | h
  · exact Or.inl (l.left _ ha (mem_verts.mp h))
  · exact (disjoint_left.mp dab ha (sub h)).elim
  · exact Or.inr (r.left _ ha (mem_verts.mp h))

omit [DecidableEq V] in
theorem across_long {l r : Link G A B} (dab : Disjoint A B) (q : G.Walk l.y r.y) :
    2 ≤ (l.across r q).length := by
  rw [length_across]
  have := l.length_pos dab
  have := r.length_pos dab
  omega

end Link

namespace Linkage

variable [DecidableEq V]

def reverse (L : Linkage G A B k) : Linkage G B A k where
  link := fun i => (L.link i).reverse
  disjoint := fun i j ne => by
    simpa only [Link.verts_reverse] using L.disjoint ne

@[simp] theorem reverse_link (L : Linkage G A B k) (i : Fin k) :
    L.reverse.link i = (L.link i).reverse := rfl

@[simp] theorem verts_reverse (L : Linkage G A B k) : L.reverse.verts = L.verts := by
  simp only [verts,reverse_link,Link.verts_reverse]

@[simp] theorem length_reverse (L : Linkage G A B k) (i : Fin k) :
    (L.reverse.link i).p.length = (L.link i).p.length := Walk.length_reverse _

end Linkage

end LargeTransversals.Upper

end

section

/-! # Length comparisons for exterior detours along a segment -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y z u v : V}

/-- Consecutive portions between two given coordinates. This statement avoids
casts in subsequent splicing arguments. -/
theorem cut_walk {p : G.Walk x y} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length)
    (hiu : p.getVert i = u) (hjv : p.getVert j = v) :
    ∃ (a : G.Walk x u) (b : G.Walk u v) (c : G.Walk v y),
      p = a.append (b.append c) ∧ a.length = i ∧ b.length = j-i ∧ c.length = p.length-j := by
  subst u
  have heq : (p.drop i).getVert (j-i) = v := by
    rw [Walk.drop_getVert,Nat.add_sub_of_le hij,hjv]
  clear hjv
  subst v
  refine ⟨p.take i,(p.drop i).take (j-i),(p.drop i).drop (j-i),?_,?_,?_,?_⟩
  · rw [Walk.append_take_drop_eq,Walk.append_take_drop_eq]
  · rw [Walk.take_length, min_eq_left (hij.trans hj)]
  · rw [Walk.take_length,Walk.drop_length,min_eq_left (Nat.sub_le_sub_right hj _)]
  · rw [Walk.drop_length,Walk.drop_length]
    omega

theorem cut_path {p : G.Walk x y} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) (hiu : p.getVert i = u) (hjv : p.getVert j = v) :
    ∃ (a : G.Walk x u) (b : G.Walk u v) (c : G.Walk v y),
      p = a.append (b.append c) ∧ a.IsPath ∧ b.IsPath ∧ c.IsPath ∧
      a.length = i ∧ b.length = j-i ∧ c.length = p.length-j := by
  obtain ⟨a,b,c,eq,la,lb,lc⟩ := cut_walk hij hj hiu hjv
  have ha : (a.append (b.append c)).IsPath := eq ▸ hp
  exact ⟨a,b,c,eq,ha.of_append_left,ha.of_append_right.of_append_left,
    ha.of_append_right.of_append_right,la,lb,lc⟩

/-- Changing the basepoint of a cycle at an exhibited cut. -/
theorem cycle_swap {p : G.Walk x y} {q : G.Walk y x}
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  obtain ⟨hp,hq,d⟩ := (Walk.isTrail_append _ _).mp h.isTrail
  refine (Walk.isCycle_def _).mpr ⟨(Walk.isTrail_append _ _).mpr ⟨hq,hp,d.symm⟩,?_,?_⟩
  · intro e
    have l := h.three_le_length
    have k := congrArg Walk.length e
    rw [Walk.length_append] at l
    rw [Walk.length_append,Walk.length_nil] at k
    omega
  · have t := h.support_nodup
    rw [Walk.tail_support_append,List.nodup_append'] at t ⊢
    exact ⟨t.2.1,t.1,t.2.2.symm⟩

variable [DecidableEq V] {A : Finset V} {σ : ℕ}

/-- Replace a segment of a path, preserving its two original ends. -/
theorem replace_path {p : G.Walk x y} {a : G.Walk x u} {b : G.Walk u v} {c : G.Walk v y}
    {q : G.Walk u v} (hp : p.IsPath) (e : p = a.append (b.append c))
    (hq : Exterior p.support.toFinset q) : (a.append (q.append c)).IsPath := by
  subst p
  have hp' : ((a.append b).append c).IsPath := by rwa [← Walk.append_assoc]
  have hqc : (q.append c).IsPath := by
    apply join_path hq.1 hp'.of_append_right
    intro w hw hc
    have ha := List.mem_toFinset.mpr
      (Walk.support_subset_support_append_right a _ (Walk.support_subset_support_append_right b c hc))
    rcases hq.2 w hw ha with h | h
    · subst w
      exact join_unique hp' (Walk.support_subset_support_append_right a b
          b.start_mem_support) hc
    · exact h
  apply join_path hp.of_append_left hqc
  intro w hw hw'
  rcases (Walk.mem_support_append_iff _ _).mp hw' with h | h
  · have ha := List.mem_toFinset.mpr (Walk.support_subset_support_append_left a (b.append c) hw)
    rcases hq.2 w h ha with h' | h'
    · exact h'
    · subst w
      exact join_unique hp hw (Walk.support_subset_support_append_left b c b.end_mem_support)
  · exact join_unique hp hw (Walk.support_subset_support_append_right b c h)

/-- Replace a proper arc of a cycle by an exterior path and keep the complementary arc. -/
theorem replace_cycle {p : G.Walk x x} {a : G.Walk x u} {b : G.Walk u v} {c : G.Walk v x}
    {q : G.Walk u v} (hp : p.IsCycle) (e : p = a.append (b.append c))
    (hne : u ≠ v) (hq : Exterior p.support.toFinset q) (hl : 2 ≤ q.length) :
    (q.append (c.append a)).IsCycle := by
  subst p
  have hc := cycle_swap hp
  rw [← Walk.append_assoc] at hc
  have hca := hc.isPath_of_append_right (Walk.not_nil_of_ne hne)
  apply close_cycle hq.1 hca (Or.inl hl)
  intro w hw hw'
  apply hq.2 w hw
  rw [vertices_append,vertices_append,mem_union,mem_union]
  rcases (Walk.mem_support_append_iff _ _).mp hw' with h | h
  · exact Or.inr (Or.inr (List.mem_toFinset.mpr h))
  · exact Or.inl (List.mem_toFinset.mpr h)

/-- A path in a prescribed vertex set against which every exterior path
can be compared. The bound applies to both orientations. -/
def TightSegment (A : Finset V) (σ : ℕ) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ p.support.toFinset ⊆ A ∧
  ∀ q : G.Walk x y, Exterior A q → 2 ≤ q.length → q.length ≤ p.length + σ

theorem TightSegment.reverse {p : G.Walk x y} (h : TightSegment A σ p) :
    TightSegment A σ p.reverse := by
  refine ⟨h.1.reverse,(vertices_reverse p).symm ▸ h.2.1,fun q hq hl => ?_⟩
  simpa only [Walk.length_reverse] using
    h.2.2 q.reverse hq.reverse (by rwa [Walk.length_reverse])

/-- One can measure every pair of attachments on a single line, even when
the original member is a cycle. The deleted edge in that case never has
to be used by a detour. -/
def DetourLine (G : SimpleGraph V) (A : Finset V) (σ : ℕ) {x y : V}
    (p : G.Walk x y) : Prop :=
  p.IsPath ∧ p.support.toFinset = A ∧
  ∀ i j : ℕ, i < j → j ≤ p.length →
    ∀ q : G.Walk (p.getVert i) (p.getVert j), Exterior A q →
      2 ≤ q.length → q.length ≤ j-i+σ

theorem Deficit.line (h : Deficit G A σ) :
    ∃ (x y : V) (p : G.Walk x y), DetourLine G A σ p := by
  rcases h with ⟨x,y,p,hp,rfl,best⟩ | ⟨x,p,hp,rfl,best⟩
  · refine ⟨x,y,p,hp,rfl,?_⟩
    intro i j hij hj q hq _
    obtain ⟨a,b,c,e,_,lb,_⟩ := cut_walk hij.le hj rfl rfl
    have h := best _ (replace_path hp e hq)
    have l := congrArg Walk.length e
    simp only [Walk.length_append] at h l
    omega
  · refine ⟨_,x,p.tail,hp.isPath_tail,cycle_open hp,?_⟩
    intro i j hij hj q hq hl
    obtain ⟨a,b,c,e,_,lb,_⟩ := cut_walk hij.le hj rfl rfl
    have e' : p = (Walk.cons (p.adj_snd hp.not_nil) a).append (b.append c) := by
      rw [Walk.cons_append,← e,p.cons_tail_eq hp.not_nil]
    have ne : p.tail.getVert i ≠ p.tail.getVert j := fun eq =>
      hij.ne (hp.isPath_tail.getVert_injOn (hij.le.trans hj) hj eq)
    have h := best _ _ (replace_cycle hp e' ne hq hl)
    have l := congrArg Walk.length e'
    simp only [Walk.length_append] at h l
    omega

theorem DetourLine.segment_of_lt {p : G.Walk x y} (h : DetourLine G A σ p)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hiu : p.getVert i = u) (hjv : p.getVert j = v) :
    ∃ b : G.Walk u v, TightSegment A σ b ∧ b.length = j-i := by
  subst u v
  obtain ⟨a,b,c,e,_,hb,_,_,lb,_⟩ := cut_path h.1 hij.le hj rfl rfl
  refine ⟨b,⟨hb,?_,?_⟩,lb⟩
  · rw [← h.2.1,congrArg (fun q : G.Walk x y => q.support.toFinset) e,vertices_append,vertices_append]
    exact subset_trans subset_union_left subset_union_right
  · intro q hq hl
    rw [lb]
    exact h.2.2 i j hij hj q hq hl

theorem Deficit.segment (h : Deficit G A σ) (hu : u ∈ A) (hv : v ∈ A) (ne : u ≠ v) :
    ∃ q : G.Walk u v, TightSegment A σ q := by
  obtain ⟨x,y,p,hp⟩ := h.line
  rw [← hp.2.1,List.mem_toFinset,Walk.mem_support_iff_exists_getVert] at hu hv
  obtain ⟨i,hiu,hi⟩ := hu
  obtain ⟨j,hjv,hj⟩ := hv
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨b,hb,_⟩ := hp.segment_of_lt h hj hiu hjv
    exact ⟨b,hb⟩
  · subst j
    exact (ne (hiu.symm.trans hjv)).elim
  · obtain ⟨b,hb,_⟩ := hp.segment_of_lt h hi hjv hiu
    exact ⟨b.reverse,hb.reverse⟩

end LargeTransversals.Upper

end

section

/-! # Packing and separation along a path or a cycle -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

/-- Summing a uniform lower bound on successive gaps. The doubled form
allows a half-integral contribution from a long arc without rounding. -/
theorem sum_gaps {ι : Type*} (s : Finset ι) (f : ι → ℕ) {d σ m : ℕ}
    (bd : ∀ i ∈ s, f i ≤ m)
    (gap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≤ f j → d ≤ 2 * (f j - f i) + 2 * σ) :
    (s.card-1)*d ≤ 2*m + 2*(s.card-1)*σ := by
  classical
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases h : s.card ≤ 1
    · simp only [Nat.sub_eq_zero_of_le h,Nat.zero_mul,Nat.mul_zero,zero_le]
    obtain ⟨j,hj,mj⟩ := exists_max_image s f (card_pos.mp (by omega))
    have nonempty : (s.erase j).Nonempty := by
      rw [← Finset.card_pos,card_erase_of_mem hj]
      omega
    obtain ⟨i,hi,mi⟩ := exists_max_image (s.erase j) f nonempty
    have recBd := ih (s.erase j) (erase_ssubset hj) mi
      (fun a ha b hb => gap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    obtain ⟨ne,hi'⟩ := mem_erase.mp hi
    have hle := mj i hi'
    have hg := gap i hi' j hj ne hle
    have hmax := bd j hj
    have eq : s.card-1 = ((s.erase j).card - 1) + 1 := by
      rw [card_erase_of_mem hj]
      omega
    rw [eq,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {k t b σ σ' : ℕ}

/-- Two disjoint members with bounded deficit cannot have two long independent
connections. Reroute each member using the other's middle segment and add the
two inequalities, cancelling the lengths of both middle segments. -/
theorem Deficit.link_pair_bound (ha : Deficit G A σ) (hb : Deficit G B σ')
    (d : Disjoint A B) {l r : Link G A B} (lr : Disjoint l.verts r.verts) :
    2 * (l.p.length + r.p.length) ≤ σ + σ' := by
  obtain ⟨p,hp⟩ := ha.segment l.hx r.hx (Link.x_ne lr)
  obtain ⟨q,hq⟩ := hb.segment l.hy r.hy (Link.y_ne lr)
  have rlr : Disjoint l.reverse.verts r.reverse.verts := by
    rwa [Link.verts_reverse,Link.verts_reverse]
  have pa := hp.2.2 _ (Link.across_exterior lr d hq.1 hq.2.1) (Link.across_long d _)
  have qb := hq.2.2 _ (Link.across_exterior rlr d.symm hp.1 hp.2.1)
    (Link.across_long d.symm _)
  rw [Link.length_across] at pa
  have qb' := (Link.length_across l.reverse r.reverse p).symm.le.trans qb
  change l.p.reverse.length + p.length + r.p.reverse.length ≤ q.length + σ' at qb'
  rw [Walk.length_reverse,Walk.length_reverse] at qb'
  omega

/-- A family of distinct terminals admitting detours of length at least b/2
between each two terminals must be widely spaced along the member. -/
theorem Deficit.detour_spacing (h : Deficit G A σ) (f : Fin k → V)
    (hf : ∀ i, f i ∈ A) (inj : Function.Injective f)
    (detour : ∀ i j, i ≠ j →
      ∃ q : G.Walk (f i) (f j), Exterior A q ∧ 2 ≤ q.length ∧ b ≤ 2*q.length) :
    (k-1)*b + 2 ≤ 2*A.card + 2*(k-1)*σ := by
  obtain ⟨x,y,p,hp⟩ := h.line
  have idx : ∀ i, ∃ n, p.getVert n = f i ∧ n ≤ p.length := by
    intro i
    rw [← Walk.mem_support_iff_exists_getVert,← List.mem_toFinset,hp.2.1]
    exact hf i
  choose pos eq bound using idx
  have gaps : ∀ i ∈ (univ : Finset (Fin k)), ∀ j ∈ (univ : Finset (Fin k)), i ≠ j →
      pos i ≤ pos j → b ≤ 2 * (pos j - pos i) + 2 * σ := by
    intro i _ j _ ne le
    have lt : pos i < pos j := lt_of_le_of_ne le fun heq =>
      ne (inj ((eq i).symm.trans ((congrArg p.getVert heq).trans (eq j))))
    obtain ⟨r,hr,lr⟩ := hp.segment_of_lt lt (bound j) (eq i) (eq j)
    obtain ⟨q,hq,lq,bq⟩ := detour i j ne
    have := hr.2.2 q hq lq
    omega
  have block := sum_gaps univ pos (fun i _ => bound i) gaps
  rw [card_univ,Fintype.card_fin] at block
  have len : A.card = p.length + 1 := hp.2.1 ▸ path_card hp.1
  omega

/-- Long links or a long internal path between each two opposite ends give
an explicit upper bound on the number of independent contacts. -/
theorem Deficit.spacing (h : Deficit G A σ) (L : Linkage G A B k)
    (dis : Disjoint A B) (ht : ∀ i, t ≤ (L.link i).p.length)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      ∃ p : G.Walk u v, p.IsPath ∧ p.support.toFinset ⊆ B ∧ b ≤ 2*p.length) :
    (k-1)*(4*t + b) + 2 ≤ 2*A.card + 2*(k-1)*σ := by
  apply h.detour_spacing (fun i => (L.link i).x) (fun i => (L.link i).hx) L.x_injective
  intro i j ne
  have dij := L.disjoint ne
  obtain ⟨q,hq,sub,bq⟩ := hb _ (L.link i).hy _ (L.link j).hy (Link.y_ne dij)
  refine ⟨_, Link.across_exterior dij dis hq sub, Link.across_long dis _, ?_⟩
  rw [Link.length_across]
  have := ht i
  have := ht j
  omega

theorem Deficit.spacing_cycle (h : Deficit G A σ) {x : V} {p : G.Walk x x}
    (hp : p.IsCycle) (L : Linkage G A p.support.toFinset k)
    (dis : Disjoint A p.support.toFinset) :
    (k-1)*(4 + p.length) + 2 ≤ 2*A.card + 2*(k-1)*σ := by
  exact h.spacing (t := 1) L dis (fun i => (L.link i).length_pos dis)
    (fun _ hu _ hv => cycle_longArc hp hu hv)

end LargeTransversals.Upper

end

section

/-! # Connecting disjoint paths and opening cycles -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A B H : Finset V}
    {x y u : V} {P Q : Route V}

/-- Trim a connecting walk to first and last contact. This form keeps
the whole resulting path in an arbitrary specified set. -/
theorem inner_link (ha : x ∈ A) (hb : y ∈ B) (p : G.Walk x y)
    (sub : p.support.toFinset ⊆ H) :
    ∃ l : Link G A B, l.verts ⊆ H := by
  classical
  let R := fun n : ℕ => ∃ (x y : V) (p : G.Walk x y),
    x ∈ A ∧ y ∈ B ∧ p.IsPath ∧ p.support.toFinset ⊆ H ∧ p.length = n
  have hex : ∃ n, R n :=
    ⟨_,x,y,p.bypass,ha,hb,p.bypass_isPath,fun _ hv =>
      sub (List.mem_toFinset.mpr (p.support_bypass_subset_support (List.mem_toFinset.mp hv))),rfl⟩
  obtain ⟨a,b,q,h₁,h₂,hq,h₃,h₄⟩ := Nat.find_spec hex
  refine ⟨⟨a,b,h₁,h₂,q,hq,?_,?_⟩,h₃⟩
  · intro v hv h
    by_contra ne
    have hlt := q.length_dropUntil_lt_length h ne
    rw [h₄] at hlt
    exact Nat.find_min hex hlt ⟨v,b,_,hv,h₂,hq.dropUntil h,
      fun _ hw => h₃ (List.mem_toFinset.mpr
        (q.support_dropUntil_subset_support h (List.mem_toFinset.mp hw))),rfl⟩
  · intro v hv h
    by_contra ne
    have hlt := q.length_takeUntil_lt_length h ne
    rw [h₄] at hlt
    exact Nat.find_min hex hlt ⟨a,v,_,h₁,hv,hq.takeUntil h,
      fun _ hw => h₃ (List.mem_toFinset.mpr
        (q.support_takeUntil_subset_support h (List.mem_toFinset.mp hw))),rfl⟩

/-- One of the two parts of a path at any vertex is at least half as long
as the original, measured in edges. -/
theorem path_longHalf {p : G.Walk x y} (hp : p.IsPath) (hu : u ∈ p.support.toFinset) :
    ∃ (v : V) (q : G.Walk u v),
      q.IsPath ∧ q.support.toFinset ⊆ p.support.toFinset ∧ p.length ≤ 2*q.length := by
  obtain ⟨a,b,ha,hb,e⟩ := hp.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hu)
  subst p
  rw [vertices_append,Walk.length_append]
  rcases le_total a.length b.length with l | l
  · exact ⟨y,b,hb,subset_union_right,by omega⟩
  · refine ⟨x,a.reverse,ha.reverse,?_,?_⟩
    · rw [vertices_reverse]
      exact subset_union_left
    · rw [Walk.length_reverse]
      omega

theorem Link.join_arms (l : Link G A B) (dis : Disjoint A B)
    {p : G.Walk l.x x} {q : G.Walk l.y y} (hp : p.IsPath) (hq : q.IsPath)
    (pa : p.support.toFinset ⊆ A) (qb : q.support.toFinset ⊆ B) :
    ((p.reverse.append l.p).append q).IsPath := by
  have sub : p.reverse.support.toFinset ⊆ A := by rwa [vertices_reverse]
  have left : (p.reverse.append l.p).IsPath := join_path hp.reverse l.isPath
    (fun w hw hw' => l.left _ (sub (List.mem_toFinset.mpr hw)) hw')
  apply join_path left hq
  intro v hv hv'
  have vb := qb (List.mem_toFinset.mpr hv')
  rcases (Walk.mem_support_append_iff _ _).mp hv with h | h
  · exact (disjoint_left.mp dis (sub (List.mem_toFinset.mpr h)) vb).elim
  · exact l.right _ vb h

/-- A quantitative version of the two-longest-paths argument. -/
theorem Link.join_paths (l : Link G A B) (dis : Disjoint A B)
    {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : p.IsPath) (hq : q.IsPath) (pa : p.support.toFinset = A)
    (qb : q.support.toFinset = B) :
    ∃ (x y : V) (r : G.Walk x y), r.IsPath ∧
      p.length + q.length + 2*l.p.length ≤ 2*r.length := by
  obtain ⟨x,s,hs,sub,ls⟩ := path_longHalf hp (show l.x ∈ p.support.toFinset by rw [pa]; exact l.hx)
  obtain ⟨y,t,ht,sub',lt⟩ := path_longHalf hq (show l.y ∈ q.support.toFinset by rw [qb]; exact l.hy)
  rw [pa] at sub
  rw [qb] at sub'
  refine ⟨x,y,_,l.join_arms dis hs ht sub sub',?_⟩
  rw [Walk.length_append,Walk.length_append,Walk.length_reverse]
  omega

theorem longestPaths_meet (h : G.Connected) (hp : Route.Best (Route.Path G) P)
    (hq : Route.Best (Route.Path G) Q) : (P.verts ∩ Q.verts).Nonempty := by
  obtain ⟨⟨a,b,p,hp,rfl⟩,bp⟩ := hp
  obtain ⟨⟨c,d,q,hq,rfl⟩,bq⟩ := hq
  apply not_disjoint_iff_nonempty_inter.mp
  intro dis
  obtain ⟨w⟩ := h.preconnected a c
  obtain ⟨l,_⟩ := inner_link (List.mem_toFinset.mpr p.start_mem_support)
    (List.mem_toFinset.mpr q.start_mem_support) w (Subset.refl _)
  obtain ⟨x,y,r,hr,lr⟩ := l.join_paths dis hp hq rfl rfl
  have le₁ := bp (Route.read r) ⟨x,y,r,hr,rfl⟩
  have le₂ := bq (Route.read r) ⟨x,y,r,hr,rfl⟩
  rw [path_read_order hr,path_read_order hp] at le₁
  rw [path_read_order hr,path_read_order hq] at le₂
  have ll := l.length_pos dis
  omega

theorem cycle_order_ge_three (hq : Route.Cycle G Q) : 3 ≤ Q.order := by
  obtain ⟨x,q,hq,rfl⟩ := hq
  rw [cycle_read_order hq]
  exact hq.three_le_length

theorem cycle_order_le_longestPath (hp : Route.Best (Route.Path G) P)
    (hq : Route.Cycle G Q) : Q.order ≤ P.order := by
  obtain ⟨x,q,hq,rfl⟩ := hq
  have h := hp.2 (Route.read q.tail) ⟨_,x,q.tail,hq.isPath_tail,rfl⟩
  rw [path_read_order hq.isPath_tail,Walk.length_tail_add_one hq.not_nil] at h
  rwa [cycle_read_order hq]

end LargeTransversals.Upper

end
