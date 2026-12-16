module

public import LPTLCT.Upper.Search.IntactWork

@[expose] public section

section

/-! # Opening the protected closure and returning to the physical graph -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V} {u v : V ⊕ ℕ}

/-- A marker-free walk is the image of a physical walk, including the
degenerate case of a single vertex. -/
theorem unmark_walk (q : (Over G).Walk u v)
    (hx : u = .inl x) (hy : v = .inl y)
    (free : ∀ i : ℕ, .inr i ∉ q.support) :
    ∃ p : G.Walk x y, p.length = q.length ∧ p.support.map Sum.inl = q.support := by
  induction q generalizing x with
  | nil =>
    obtain rfl := Sum.inl.inj (hx.symm.trans hy)
    subst_vars
    exact ⟨.nil, rfl, rfl⟩
  | @cons u w v e q ih =>
    subst u
    have free' : ∀ i : ℕ, .inr i ∉ q.support := fun i h => free i (List.mem_cons_of_mem _ h)
    cases w with
    | inr n => exact (free' n q.start_mem_support).elim
    | inl z =>
      obtain ⟨p,len,vert⟩ := ih rfl hy free'
      refine ⟨.cons (show G.Adj x z from e) p, ?_, ?_⟩
      · rw [Walk.length_cons,Walk.length_cons,len]
      · rw [Walk.support_cons,Walk.support_cons,List.map_cons,vert]

theorem unmark_path {q : (Over G).Walk (.inl x) (.inl y)}
    (hq : q.IsPath) (free : ∀ i : ℕ, .inr i ∉ q.support) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = q.length := by
  obtain ⟨p,len,vert⟩ := unmark_walk q rfl rfl free
  exact ⟨p, (Walk.isPath_def _).mpr (List.Nodup.of_map _ (vert.symm ▸ hq.support_nodup)), len⟩

variable [DecidableEq V] {P : Finset V} {σ : ℕ} {t : Track G P σ}

/-- Once only the protected edge remains formal, optimality applies with
the two old ends, even if the new circuit was oriented in reverse. -/
theorem track_bound {c : (Over G).Walk u u} (ne : t.x ≠ t.y)
    (hc : c.IsCycle) (ha : s(.inl t.x, .inr 0) ∈ c.edges)
    (hb : s(.inl t.y, .inr 0) ∈ c.edges)
    (free : ∀ i : ℕ, .inr i ∈ c.support → i = 0) :
    c.length ≤ t.p.length + σ + 2 := by
  obtain ⟨q,hq,len,away,sub,_⟩ := Restore.cut_marker hc
    (show Sum.inl t.x ≠ (Sum.inl t.y : V ⊕ ℕ) from fun h => ne (Sum.inl.inj h)) ha hb
  have freed : ∀ i : ℕ, .inr i ∉ q.support := by
    intro i hi
    obtain rfl := free i (sub hi)
    exact away hi
  obtain ⟨p,hp,plen⟩ := unmark_path hq freed
  have := t.best p hp
  omega

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Gluing path pieces by their endpoints

This file keeps the topology independent of the way the endpoints were
specified. Pieces need not be consistently oriented. A partial traversal
is kept simple until it closes.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {W : Type*} {H : SimpleGraph W}

structure Piece (H : SimpleGraph W) where
  x : W
  y : W
  path : H.Walk x y

namespace Piece

def Good (a : Piece H) := a.x ≠ a.y ∧ a.path.IsPath

def tips (a : Piece H) := [a.x,a.y]

def ends (A : List (Piece H)) := A.flatMap tips

def size (A : List (Piece H)) := (A.map fun a => a.path.length).sum

def Apart (a b : Piece H) : Prop :=
  ∀ v ∈ a.path.support, v ∈ b.path.support → v ∈ a.tips ∧ v ∈ b.tips

def Single (A : List (Piece H)) : Prop :=
  ∀ f : W → Bool, (∀ a ∈ A, f a.x = f a.y) →
    ∀ x ∈ ends A, ∀ y ∈ ends A, f x = f y

variable {a b : Piece H} {v x y z : W} {A B : List (Piece H)}

@[simp] theorem mem_tips : v ∈ a.tips ↔ v = a.x ∨ v = a.y := by simp [tips]

theorem tip_support (hv : v ∈ a.tips) : v ∈ a.path.support := by
  rcases mem_tips.mp hv with rfl | rfl
  · exact a.path.start_mem_support
  · exact a.path.end_mem_support

theorem mem_ends : v ∈ ends A ↔ ∃ a ∈ A, v ∈ a.tips := List.mem_flatMap

theorem ends_perm (h : A.Perm B) : (ends A).Perm (ends B) :=
  h.flatMap (fun _ _ => List.Perm.refl _)

theorem Apart.symm (h : Apart a b) : Apart b a :=
  fun w hw hu => (h w hu hw).symm

theorem apart_if_disjoint (h : a.path.support.Disjoint b.path.support) : Apart a b :=
  fun _ hu hv => (h hu hv).elim

/-- A traversal of all pieces in A in some orientation and order. -/
structure Uses (A : List (Piece H)) (p : H.Walk x y) : Prop where
  vertices : ∀ v, v ∈ p.support ↔ ∃ a ∈ A, v ∈ a.path.support
  edges : ∀ a ∈ A, a.path.edges ⊆ p.edges
  length : p.length = size A

theorem uses_one (a : Piece H) : Uses [a] a.path := by
  constructor <;> simp [size]

theorem Uses.reverse {p : H.Walk x y} (u : Uses A p) : Uses A p.reverse := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Walk.support_reverse,List.mem_reverse] using u.vertices
  · intro a ha e he
    rw [Walk.edges_reverse,List.mem_reverse]
    exact u.edges a ha he
  · rw [Walk.length_reverse,u.length]

theorem Uses.perm {p : H.Walk x y} (u : Uses A p) (h : A.Perm B) : Uses B p := by
  refine ⟨?_,?_,?_⟩
  · intro w
    simp only [u.vertices,h.mem_iff]
  · exact fun a ha => u.edges a (h.mem_iff.mpr ha)
  · exact u.length.trans (h.map _).sum_eq

theorem Uses.append {p : H.Walk x y} {q : H.Walk y z} (u : Uses A p) (v : Uses B q) :
    Uses (A ++ B) (p.append q) := by
  refine ⟨?_,?_,?_⟩
  · intro w
    simp only [Walk.mem_support_append_iff,u.vertices,v.vertices,List.mem_append]
    grind
  · intro a ha e he
    rw [Walk.edges_append,List.mem_append]
    exact (List.mem_append.mp ha).imp (fun h => u.edges a h he) (fun h => v.edges a h he)
  · rw [Walk.length_append,u.length,v.length]
    simp only [size,List.map_append,List.sum_append]

theorem orient (ha : a.Good) (h : y ∈ a.tips) :
    ∃ (z : W) (q : H.Walk y z), y ≠ z ∧ q.IsPath ∧ Uses [a] q ∧
      ∀ v, v ∈ a.tips ↔ v = y ∨ v = z := by
  rcases mem_tips.mp h with rfl | rfl
  · exact ⟨_,_,ha.1,ha.2,uses_one a,fun _ => mem_tips⟩
  · exact ⟨_,_,ha.1.symm,ha.2.reverse,(uses_one a).reverse,fun _ => mem_tips.trans or_comm⟩

variable [DecidableEq W]

/-- Conditions on a family of path pieces that make up just one circuit. -/
structure System (A : List (Piece H)) : Prop where
  good : ∀ a ∈ A, a.Good
  apart : A.Pairwise Apart
  degree : PairCount (ends A)
  one : Single A

theorem System.perm (s : System A) (h : A.Perm B) : System B := by
  have e := ends_perm h
  refine ⟨fun a ha => s.good _ (h.mem_iff.mpr ha), h.pairwise s.apart Apart.symm,?_,?_⟩
  · intro v hv
    rw [← e.count_eq,s.degree v (e.mem_iff.mpr hv)]
  · exact fun f hf x hx y hy => s.one f (fun a ha => hf a (h.mem_iff.mp ha))
      x (e.mem_iff.mpr hx) y (e.mem_iff.mpr hy)

def Boundary (A : List (Piece H)) (x y : W) : Prop :=
  ∀ v, (ends A).count v = 1 ↔ x ≠ y ∧ (v = x ∨ v = y)

theorem Good.count (h : a.Good) (v : W) :
    a.tips.count v = if v ∈ a.tips then 1 else 0 := by
  by_cases hv : v ∈ a.tips
  · have pos := List.count_pos_iff.mpr hv
    have nd : a.tips.Nodup := by simp [tips,h.1]
    have le := List.nodup_iff_count_le_one.mp nd v
    rw [ite_eq_left hv]
    omega
  · rw [ite_eq_right hv,List.count_eq_zero.mpr hv]

theorem Good.boundary (h : a.Good) : Boundary [a] a.x a.y := by
  intro v
  simp only [ends,List.flatMap_cons,List.flatMap_nil,List.append_nil,h.count]
  simp [h.1]
  tauto

theorem System.le_two (s : System A) (v : W) : (ends A).count v ≤ 2 := by
  by_cases hv : v ∈ ends A
  · exact (s.degree _ hv).le
  · rw [List.count_eq_zero.mpr hv]
    exact Nat.zero_le _

theorem boundary_step (hn : x ≠ y) (hn' : y ≠ z)
    (h : Boundary A x y) (ha : a.Good)
    (hor : ∀ v, v ∈ a.tips ↔ v = y ∨ v = z)
    (le : (ends (a::A)).count z ≤ 2) : Boundary (a::A) x z := by
  intro v
  have count (w : W) : (ends (a::A)).count w =
      (if w = y ∨ w = z then 1 else 0) + (ends A).count w := by
    simp only [ends,List.flatMap_cons,List.count_append,ha.count,hor]
  rw [count]
  by_cases vy : v = y
  · subst v
    simp [hn.symm, hn', (h y).mpr ⟨hn,Or.inr rfl⟩]
  by_cases vz : v = z
  · subst v
    rw [count,ite_eq_left (Or.inr rfl)] at le
    have old := h z
    by_cases xz : x = z
    · have one := old.mpr ⟨hn, Or.inl xz.symm⟩
      simp [one,xz]
    · have ne : (ends A).count z ≠ 1 := fun he =>
        xz ((old.mp he).2.resolve_right vy).symm
      have zero : (ends A).count z = 0 := by omega
      simp [zero,xz]
  rw [ite_eq_right (not_or.mpr ⟨vy,vz⟩),zero_add,h]
  grind

end Piece

end LargeTransversals.Upper.Search.Splice

end

section

/-! # The two kinds of rail in a provisional exchange -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {i j l r : ℕ}

def point (t : Track G P σ) (i : ℕ) : V ⊕ ℕ := .inl (t.p.getVert i)

theorem point_inj (hi : i ≤ t.p.length) (hj : j ≤ t.p.length)
    (e : point t i = point t j) : i = j :=
  t.hp.getVert_injOn hi hj (Sum.inl.inj e)

@[simp] theorem point_zero (t : Track G P σ) : point t 0 = .inl t.x := by
  rw [point,Walk.getVert_zero]

@[simp] theorem point_end (t : Track G P σ) : point t t.p.length = .inl t.y := by
  rw [point,Walk.getVert_length]

structure Straight (t : Track G P σ) (l r : ℕ)
    (p : (Over G).Walk (point t l) (point t r)) : Prop where
  path : p.IsPath
  length : p.length = r-l
  vertices : ∀ v, v ∈ p.support ↔ ∃ i, l ≤ i ∧ i ≤ r ∧ v = point t i
  edges : ∀ i, l ≤ i → i < r → Splice.railEdge t i ∈ p.edges

theorem straight (t : Track G P σ) (hl : l ≤ r) (hr : r ≤ t.p.length) :
    ∃ p, Straight t l r p := by
  let q := walkSlice t.p hl
  have len := walkSlice_length t.p hl hr
  have inj : Function.Injective (embed G) := fun _ _ e => Sum.inl.inj e
  refine ⟨q.map (embed G), (walkSlice_path t.hp hl).map inj,
    (Walk.length_map _ q).trans len, ?_, ?_⟩
  · intro v
    change v ∈ (q.map (embed G)).support ↔ _
    rw [Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← List.mem_toFinset,walkSlice_verts t.p hl hr,mem_walkSpan] at hx
      obtain ⟨i,hi,hi',rfl⟩ := hx
      exact ⟨i,hi,hi',rfl⟩
    · rintro ⟨i,hi,hi',rfl⟩
      refine ⟨t.p.getVert i,?_,rfl⟩
      rw [← List.mem_toFinset,walkSlice_verts t.p hl hr]
      exact walkSpan_getVert t.p hi hi'
  · intro i hi hi'
    change Splice.railEdge t i ∈ (q.map (embed G)).edges
    refine (Walk.mk_mem_edges_iff_exists _).mpr ⟨i-l,?_,?_⟩
    · rw [Walk.length_map,len]
      omega
    · simp only [Walk.getVert_map,q,walkSlice_getVert t.p hl (by omega : i-l ≤ r-l),
        walkSlice_getVert t.p hl (by omega : i-l+1 ≤ r-l),
        ← Nat.add_assoc,Nat.add_sub_of_le hi]
      rfl

theorem Straight.no_marker {p : (Over G).Walk (point t l) (point t r)}
    (h : Straight t l r p) : .inr i ∉ p.support := by
  intro hv
  obtain ⟨_,_,_,eq⟩ := (h.vertices _).mp hv
  contradiction

structure Wrap (t : Track G P σ) (l r : ℕ) (a : Piece (Over G)) : Prop where
  good : a.Good
  fromRight : a.x = point t r
  toLeft : a.y = point t l
  length : a.path.length = t.p.length-r+2+l
  vertices : ∀ v, v ∈ a.path.support ↔ v = .inr 0 ∨
    ∃ i ≤ t.p.length, (i ≤ l ∨ r ≤ i) ∧ v = point t i
  left : s(.inl t.x, .inr 0) ∈ a.path.edges
  right : s(.inl t.y, .inr 0) ∈ a.path.edges
  edges : ∀ i < t.p.length, i < l ∨ r ≤ i → Splice.railEdge t i ∈ a.path.edges

theorem wrap (t : Track G P σ) (hl : l < r) (hr : r ≤ t.p.length) :
    ∃ a, Wrap t l r a := by
  obtain ⟨p,hp⟩ := straight t hr le_rfl
  obtain ⟨q,hq⟩ := straight t (Nat.zero_le l) (hl.le.trans hr)
  have e : (Over G).Adj (point t t.p.length) (.inr 0) := real_marker
  have f : (Over G).Adj (.inr 0) (point t 0) := marker_real
  have ne : point t r ≠ point t l :=
    fun h => hl.ne' (point_inj hr (hl.le.trans hr) h)
  let w := (p.concat e).append (.cons f q)
  have path : w.IsPath := by
    apply join_path ((Walk.isPath_concat e).mpr ⟨hp.path,hp.no_marker⟩)
      ((Walk.cons_isPath_iff f q).mpr ⟨hq.path,hq.no_marker⟩)
    intro v hv hv'
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hv
    rw [Walk.support_cons,List.mem_cons] at hv'
    rcases hv with h | h
    · rcases hv' with h' | h'
      · exact h'
      obtain ⟨i,ri,ib,rfl⟩ := (hp.vertices _).mp h
      obtain ⟨j,_,jl,eq⟩ := (hq.vertices _).mp h'
      have := point_inj ib (jl.trans (hl.le.trans hr)) eq
      omega
    · exact h
  refine ⟨⟨_,_,w⟩,⟨ne,path⟩,rfl,rfl,?_,?_,?_,?_,?_⟩
  · change w.length = _
    rw [Walk.length_append,Walk.length_concat,Walk.length_cons,hp.length,hq.length]
    omega
  · intro v
    change v ∈ w.support ↔ _
    simp only [w,Walk.mem_support_append_iff,Walk.support_concat,List.mem_append,
      Walk.support_cons,List.mem_cons,List.not_mem_nil,or_false,hp.vertices,hq.vertices]
    constructor
    · rintro ((⟨i,ri,ib,rfl⟩ | e') | e' | ⟨i,_,il,rfl⟩)
      · exact Or.inr ⟨i,ib,Or.inr ri,rfl⟩
      · exact Or.inl e'
      · exact Or.inl e'
      · exact Or.inr ⟨i,by omega,Or.inl il,rfl⟩
    · rintro (e' | ⟨i,hi,h | h,rfl⟩)
      · exact Or.inl (Or.inr e')
      · exact Or.inr (Or.inr ⟨i,Nat.zero_le _,h,rfl⟩)
      · exact Or.inl (Or.inl ⟨i,h,hi,rfl⟩)
  · change _ ∈ w.edges
    rw [Walk.edges_append,Walk.edges_cons,List.mem_append]
    exact Or.inr (List.mem_cons.mpr (Or.inl (by rw [point_zero,Sym2.eq_swap])))
  · change _ ∈ w.edges
    rw [Walk.edges_append,Walk.edges_concat,List.concat_eq_append,
      List.mem_append,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inr (by rw [point_end]))
  · intro i hi h
    change Splice.railEdge t i ∈ w.edges
    rw [Walk.edges_append,Walk.edges_concat,List.concat_eq_append,Walk.edges_cons,
      List.mem_append,List.mem_append]
    exact h.elim (fun h' => Or.inr (List.mem_cons_of_mem _ (hq.edges i (Nat.zero_le _) h')))
      (fun h' => Or.inl (Or.inl (hp.edges i h' hi)))

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Integrity of the original track after provisional surgery -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {i j l r n a : ℕ} {cs : List Cut}

theorem Layout.alive_port (layout : Layout n cs) (h : port cs a i) : alive cs i := by
  obtain ⟨b,hb,ht⟩ := h
  intro d hd
  have same : b = d ∨ b.hi < d.lo ∨ d.hi < b.lo := by
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp hb
    obtain ⟨v,hv⟩ := List.mem_iff_get.mp hd
    have ord := List.pairwise_iff_get.mp layout.ordered
    rcases lt_trichotomy u v with elt | rfl | elt
    · exact Or.inr (Or.inl (by simpa only [hu,hv] using ord u v elt))
    · exact Or.inl (hu.symm.trans hv)
    · exact Or.inr (Or.inr (by simpa only [hu,hv] using ord v u elt))
  have v := (layout.valid b hb).1
  rcases same with rfl | hlt | hlt <;> omega

theorem rail_edge_eq (t : Track G P σ) (i : ℕ) :
    Restore.edge (t.p.map (embed G)) i = Splice.railEdge t i := by
  rw [Restore.edge,Walk.getVert_map,Walk.getVert_map]
  rfl

namespace Realized

variable {wire : ℕ → Stitch t} {z : V ⊕ ℕ} {c : (Over G).Walk z z}

theorem mem_point (real : Realized t cs wire c) (layout : Layout t.p.length cs)
    (fit : Fits t cs wire) (hi : i ≤ t.p.length) :
    point t i ∈ c.support ↔ alive cs i := by
  rw [real.vertices]
  constructor
  · rintro (e | ⟨j,hj,h,e⟩ | ⟨a,ha,m⟩)
    · contradiction
    · exact (point_inj hi hj e).symm ▸ h
    · exact layout.alive_port ((fit.ports a ha i).mp ((fit.valid a ha).outside i hi m))
  · exact fun h => Or.inr (Or.inl ⟨i,hi,h,rfl⟩)

theorem sound (real : Realized t cs wire c) (layout : Layout t.p.length cs)
    (fit : Fits t cs wire) (off : ∀ a, ¬port cs a i) :
    Restore.Sound (t.p.map (embed G)) c i := by
  intro hv j hj hi
  rw [Walk.getVert_map] at hv
  rw [Walk.length_map] at hj
  have m := (real.mem_point layout fit (i := i) (by omega)).mp hv
  rw [rail_edge_eq]
  apply real.rails j hj
  intro d hd
  have lo : i ≠ d.lo := fun e => off d.fst ⟨d,hd,Or.inl ⟨rfl,e⟩⟩
  have up : i ≠ d.hi := fun e => off d.snd ⟨d,hd,Or.inr ⟨rfl,e⟩⟩
  have := m d hd
  omega

theorem intact (real : Realized t cs wire c) (hr : r ≤ t.p.length)
    (clean : ∀ d ∈ cs, r ≤ d.lo ∨ d.hi ≤ l) :
    Restore.Intact (t.p.map (embed G)) c l r := by
  intro i il ir
  rw [rail_edge_eq]
  apply real.rails i (ir.trans_le hr)
  intro d hd
  have := clean d hd
  omega

theorem absent (real : Realized t cs wire c) (layout : Layout t.p.length cs)
    (fit : Fits t cs wire) {d : Cut} (hd : d ∈ cs) (hl : d.lo < l) (hr : r < d.hi) :
    Restore.Absent (t.p.map (embed G)) c l r := by
  intro i il ir m
  rw [Walk.getVert_map] at m
  have := (layout.valid d hd).2
  have e := (real.mem_point layout fit (i := i) (by omega)).mp m d hd
  omega

theorem intact_or_absent (real : Realized t cs wire c) (layout : Layout t.p.length cs)
    (fit : Fits t cs wire) (hl : l ≤ r) (hr : r ≤ t.p.length)
    (clean : ∀ i, l ≤ i → i ≤ r → ∀ a, ¬port cs a i) :
    Restore.Intact (t.p.map (embed G)) c l r ∨
      Restore.Absent (t.p.map (embed G)) c l r :=
  Restore.intact_or_absent hl (by rwa [Walk.length_map])
    (fun i il ir => real.sound layout fit (clean i il ir))

end Realized

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Traversing a connected family of pieces -/

namespace LargeTransversals.Upper.Search.Splice.Piece

open SimpleGraph

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {A B : List (Piece H)} {a : Piece H} {x y z v : W}

theorem System.split (s : System (A ++ B)) (hv : v ∈ ends A) :
    (ends A).count v + (ends B).count v = 2 := by
  have all : v ∈ ends (A ++ B) := by
    rw [ends,List.flatMap_append,List.mem_append]
    exact Or.inl hv
  simpa only [ends,List.flatMap_append,List.count_append] using s.degree v all

theorem System.used_le_two (s : System (A ++ B)) (v : W) : (ends A).count v ≤ 2 := by
  have h := s.le_two v
  rw [ends,List.flatMap_append,List.count_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem System.interface (s : System (A ++ B)) (hA : v ∈ ends A) (hB : v ∈ ends B) :
    (ends A).count v = 1 := by
  have h₁ := List.count_pos_iff.mpr hA
  have h₂ := List.count_pos_iff.mpr hB
  have sum := s.split hA
  omega

theorem System.next (s : System (A ++ B)) (hne : x ≠ y) (bd : Boundary A x y) :
    ∃ a ∈ B, y ∈ a.tips := by
  have one := (bd y).mpr ⟨hne,Or.inr rfl⟩
  have total := s.split (v := y) (List.count_pos_iff.mp (by omega))
  exact mem_ends.mp (List.count_pos_iff.mp (by omega))

/-- A closed component has no remaining edge. -/
theorem System.exhausted (s : System (A ++ B)) (nonempty : A ≠ [])
    (bd : Boundary A x x) : B = [] := by
  have dis : ∀ v ∈ ends B, v ∉ ends A :=
    fun v hB hA => ((bd v).mp (s.interface hA hB)).1 rfl
  let f (v : W) := decide (v ∈ ends A)
  have black : ∀ a ∈ A, f a.x = true ∧ f a.y = true := by
    intro a ha
    exact ⟨decide_eq_true (mem_ends.mpr ⟨a,ha,mem_tips.mpr (Or.inl rfl)⟩),
      decide_eq_true (mem_ends.mpr ⟨a,ha,mem_tips.mpr (Or.inr rfl)⟩)⟩
  have white : ∀ a ∈ B, f a.x = false ∧ f a.y = false := by
    intro a ha
    exact ⟨decide_eq_false (dis _ (mem_ends.mpr ⟨a,ha,mem_tips.mpr (Or.inl rfl)⟩)),
      decide_eq_false (dis _ (mem_ends.mpr ⟨a,ha,mem_tips.mpr (Or.inr rfl)⟩))⟩
  have same : ∀ a ∈ A ++ B, f a.x = f a.y := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact (black a h).1.trans (black a h).2.symm
    · exact (white a h).1.trans (white a h).2.symm
  by_contra hb
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨b,hb'⟩ := List.exists_mem_of_ne_nil _ hb
  have h := s.one f same a.x
    (mem_ends.mpr ⟨a,List.mem_append_left _ ha,mem_tips.mpr (Or.inl rfl)⟩) b.x
    (mem_ends.mpr ⟨b,List.mem_append_right _ hb',mem_tips.mpr (Or.inl rfl)⟩)
  rw [(black a ha).1,(white b hb').1] at h
  contradiction

theorem shared {p : H.Walk x y} {q : H.Walk y z}
    (s : System (A ++ B)) (ha : a ∈ B) (u : Uses A p) (w : Uses [a] q)
    (bd : Boundary A x y) (hor : ∀ v, v ∈ a.tips ↔ v = y ∨ v = z)
    (hp : v ∈ p.support) (hq : v ∈ q.support) :
    (v = x ∨ v = y) ∧ (v = y ∨ v = z) := by
  obtain ⟨b,hb,hvb⟩ := (u.vertices v).mp hp
  have hva : v ∈ a.path.support := by simpa using (w.vertices v).mp hq
  obtain ⟨ht,ht'⟩ := (List.pairwise_append.mp s.apart).2.2 b hb a ha v hvb hva
  have eq := s.interface (mem_ends.mpr ⟨b,hb,ht⟩) (mem_ends.mpr ⟨a,ha,ht'⟩)
  exact ⟨((bd v).mp eq).2,(hor v).mp ht'⟩

theorem trace {A B : List (Piece H)} {x y : W} {p : H.Walk x y} (s : System (A ++ B)) (ne : x ≠ y)
    (hp : p.IsPath) (len : 2 ≤ p.length) (u : Uses A p) (bd : Boundary A x y) :
    ∃ c : H.Walk x x, c.IsCycle ∧ Uses (A ++ B) c := by
  classical
  obtain ⟨a,ha,hy⟩ := s.next ne bd
  have good := s.good a (List.mem_append_right _ ha)
  obtain ⟨z,q,hn,hq,w,hor⟩ := orient good hy
  have sep := fun v => shared (v := v) s ha u w bd hor
  have up : Uses (a::A) (p.append q) := (u.append w).perm List.perm_append_comm
  have perm : ((a::A) ++ B.erase a).Perm (A ++ B) :=
    List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase ha).symm)
  have s' := s.perm perm.symm
  have bd' := boundary_step ne hn bd good hor (s'.used_le_two z)
  by_cases close : x = z
  · subst z
    have done := s'.exhausted (List.cons_ne_nil _ _) bd'
    refine ⟨p.append q,close_cycle hp hq (Or.inl len) (fun v f g => (sep v f g).1),?_⟩
    apply Uses.perm _ perm
    rwa [done,List.append_nil]
  · have hpq : (p.append q).IsPath := by
      apply join_path hp hq
      intro v f g
      obtain ⟨a',b'⟩ := sep v f g
      exact a'.resolve_left (fun eq => close (eq.symm.trans (b'.resolve_left
        (fun eq' => ne (eq.symm.trans eq')))))
    obtain ⟨c,hc,uc⟩ := trace (A := a::A) (B := B.erase a) (p := p.append q) s' close hpq (by rw [Walk.length_append]; omega) up bd'
    exact ⟨c,hc,uc.perm perm⟩
termination_by B.length
decreasing_by
  have h := perm.length_eq
  simp only [List.length_append,List.length_cons] at h
  omega

theorem assemble (s : System A) (ha : a ∈ A) (long : 2 ≤ a.path.length) :
    ∃ c : H.Walk a.x a.x, c.IsCycle ∧ Uses A c := by
  classical
  have good := s.good _ ha
  have perm : A.Perm ([a] ++ A.erase a) := List.perm_cons_erase ha
  obtain ⟨c,hc,u⟩ := trace (s.perm perm) good.1 good.2 long (uses_one a) good.boundary
  exact ⟨c,hc,u.perm perm.symm⟩

end LargeTransversals.Upper.Search.Splice.Piece

end

section

/-! # Joining two families with the same tips -/

namespace LargeTransversals.Upper.Search.Splice.Piece

open SimpleGraph

variable {W : Type*} {H : SimpleGraph W} {A B : List (Piece H)} {a b : Piece H}
    {v : W}

structure Series (A : List (Piece H)) : Prop where
  good : ∀ a ∈ A, a.Good
  separate : A.Pairwise (fun a b => a.path.support.Disjoint b.path.support)

theorem Series.empty : Series ([] : List (Piece H)) := by
  constructor <;> simp

theorem Series.cons (h : Series A) (ha : a.Good)
    (hd : ∀ b ∈ A, a.path.support.Disjoint b.path.support) : Series (a::A) := by
  refine ⟨?_,List.pairwise_cons.mpr ⟨hd,h.separate⟩⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | he
  · exact ha
  · exact h.good p he

theorem Series.nodup (h : Series A) : (ends A).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    simp [tips,(h.good a ha).1]
  · apply h.separate.imp
    intro a b d v ha hb
    exact d (tip_support ha) (tip_support hb)

theorem Series.apart (h : Series A) : A.Pairwise Apart :=
  h.separate.imp fun d => apart_if_disjoint d

theorem Series.unique (h : Series A) (ha : a ∈ A) (hb : b ∈ A)
    (va : v ∈ a.path.support) (vb : v ∈ b.path.support) : a = b := by
  have rel : A.Pairwise (fun a b => a = b ∨ a.path.support.Disjoint b.path.support) :=
    h.separate.imp (fun e => Or.inr e)
  have flip : A.Pairwise (fun a b => b = a ∨ b.path.support.Disjoint a.path.support) :=
    h.separate.imp (fun e => Or.inr e.symm)
  exact (List.Pairwise.forall_of_forall_of_flip
    (R := fun a b : Piece H => a = b ∨ a.path.support.Disjoint b.path.support)
    (fun _ _ => Or.inl rfl)
    rel flip ha hb).resolve_right (fun e => e va vb)

theorem Series.tip (h : Series A) (ha : a ∈ A) (va : v ∈ a.path.support)
    (m : v ∈ ends A) : v ∈ a.tips := by
  obtain ⟨b,hb,vb⟩ := mem_ends.mp m
  exact (h.unique hb ha (tip_support vb) va) ▸ vb

variable [DecidableEq W]

theorem Series.count (h : Series A) (m : v ∈ ends A) : (ends A).count v = 1 :=
  Nat.le_antisymm (List.nodup_iff_count_le_one.mp h.nodup v) (List.count_pos_iff.mpr m)

theorem Series.system (h : Series A) (k : Series B)
    (matchup : ∀ v, v ∈ ends A ↔ v ∈ ends B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ a.path.support, v ∈ b.path.support → v ∈ b.tips)
    (one : Single (A ++ B)) : System (A ++ B) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨h.apart,k.apart,?_⟩,?_,one⟩
  · exact fun a ha => (List.mem_append.mp ha).elim (h.good a) (k.good a)
  · intro a ha b hb v va vb
    have e := cross a ha b hb v va vb
    exact ⟨h.tip ha va ((matchup v).mpr (mem_ends.mpr ⟨b,hb,e⟩)), e⟩
  · intro v hv
    rw [ends,List.flatMap_append,List.mem_append] at hv
    have mv : v ∈ ends A := hv.elim id (matchup v).mpr
    rw [ends,List.flatMap_append,List.count_append]
    exact congrArg₂ (· + ·) (h.count mv) (k.count ((matchup v).mp mv))

end LargeTransversals.Upper.Search.Splice.Piece

end

section

/-!
# The internal rails left by a sorted list of cuts

The auxiliary construction starts at an already exposed port and stops at
the last following port. It does not include the protected closure yet.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {s h i : ℕ} {cs : List Cut}

def atCut (t : Track G P σ) (cs : List Cut) (v : V ⊕ ℕ) : Prop :=
  ∃ d ∈ cs, v = point t d.lo ∨ v = point t d.hi

theorem atCut_cons (t : Track G P σ) (d : Cut) (cs : List Cut) (v : V ⊕ ℕ) :
    atCut t (d::cs) v ↔ v = point t d.lo ∨ v = point t d.hi ∨ atCut t cs v := by
  simp only [atCut,List.exists_mem_cons_iff,or_assoc]

theorem atCut_port (t : Track G P σ) (cs : List Cut) (v : V ⊕ ℕ) :
    atCut t cs v ↔ ∃ a i, port cs a i ∧ v = point t i := by
  constructor
  · rintro ⟨d,hd,hv | hv⟩
    · exact ⟨d.fst,d.lo,⟨d,hd,Or.inl ⟨rfl,rfl⟩⟩,hv⟩
    · exact ⟨d.snd,d.hi,⟨d,hd,Or.inr ⟨rfl,rfl⟩⟩,hv⟩
  · rintro ⟨_,_,⟨d,hd,⟨_,rfl⟩ | ⟨_,rfl⟩⟩,rfl⟩
    · exact ⟨d,hd,Or.inl rfl⟩
    · exact ⟨d,hd,Or.inr rfl⟩

def Painted (t : Track G P σ) (cs : List Cut) (f : V ⊕ ℕ → Bool) (g : ℕ → Bool) : Prop :=
  ∀ d ∈ cs, f (point t d.lo) = g d.fst ∧ f (point t d.hi) = g d.snd

structure Inner (t : Track G P σ) (s : ℕ) (cs : List Cut) (h : ℕ)
    (R : List (Piece (Over G))) : Prop where
  bounds : s ≤ h ∧ h ≤ t.p.length
  last : ∀ d ∈ cs, d.hi ≤ h
  series : Piece.Series R
  vertices : ∀ v, (∃ a ∈ R, v ∈ a.path.support) ↔
    ∃ i, s ≤ i ∧ i < h ∧ alive cs i ∧ v = point t i
  endpoints : ∀ v, (v ∈ Piece.ends R ∨ v = point t h) ↔
    v = point t s ∨ atCut t cs v
  edges : ∀ i, s ≤ i → i < h → keep cs i → ∃ a ∈ R, Splice.railEdge t i ∈ a.path.edges
  size : Piece.size R + loss cs + s = h
  colors : ∀ (f : V ⊕ ℕ → Bool) (g : ℕ → Bool), (∀ a ∈ R, f a.x = f a.y) →
    Painted t cs f g → ∀ x y, f (point t s) = g x → f (point t h) = g y →
    ∀ e ∈ (x :: cs.map Cut.snd).zip (cs.map Cut.fst ++ [y]), g e.1 = g e.2

theorem inner_empty (t : Track G P σ) (hs : s ≤ t.p.length) :
    Inner t s [] s [] := by
  refine ⟨⟨le_rfl,hs⟩,by simp,Piece.Series.empty,?_,?_,?_,?_,?_⟩
  · intro v
    constructor
    · rintro ⟨a,ha,_⟩
      contradiction
    · rintro ⟨i,hi,hi',_⟩
      omega
  · simp [Piece.ends,atCut]
  · intro i hi hi'
    omega
  · simp [Piece.size,loss]
  · intro f g _ _ x y hx hy e he
    have := List.mem_singleton.mp (show e ∈ [(x,y)] from he)
    subst e
    exact hx.symm.trans hy

theorem inner_cons (t : Track G P σ) (d : Cut) (cs : List Cut) (s h : ℕ)
    (left : s < d.lo) (valid : d.lo < d.hi)
    (ordered : ∀ c ∈ cs, d.hi < c.lo)
    {R : List (Piece (Over G))} (m : Inner t d.hi cs h R) :
    ∃ R', Inner t s (d::cs) h R' := by
  have high := m.bounds.1
  have endpt := m.bounds.2
  have upper := valid.le.trans (high.trans endpt)
  obtain ⟨p,hp⟩ := straight t left.le upper
  let a : Piece (Over G) := ⟨_,_,p⟩
  have good : a.Good := ⟨fun e => left.ne (point_inj (left.le.trans upper) upper e),hp.path⟩
  have disjoint : ∀ b ∈ R, a.path.support.Disjoint b.path.support := by
    intro b hb v va vb
    obtain ⟨i,_,id',rfl⟩ := (hp.vertices _).mp va
    obtain ⟨j,dj,jh,_,eq⟩ := (m.vertices _).mp ⟨b,hb,vb⟩
    have := point_inj (id'.trans upper) (jh.le.trans endpt) eq
    omega
  refine ⟨a::R,⟨by omega,endpt⟩,?_,m.series.cons good disjoint,?_,?_,?_,?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | ha
    · exact high
    · exact m.last _ ha
  · intro v
    rw [List.exists_mem_cons_iff,m.vertices]
    change v ∈ p.support ∨ _ ↔ _
    rw [hp.vertices]
    constructor
    · rintro (⟨i,si,il,rfl⟩ | ⟨i,di,ih,al,rfl⟩)
      · refine ⟨i,si,by omega,?_,rfl⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | ha
        · exact Or.inl il
        · exact Or.inl (il.trans (valid.trans (ordered c ha)).le)
      · refine ⟨i,by omega,ih,?_,rfl⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | ha
        · exact Or.inr di
        · exact al c ha
    · rintro ⟨i,si,ih,al,rfl⟩
      rcases al d List.mem_cons_self with il | di
      · exact Or.inl ⟨i,si,il,rfl⟩
      · exact Or.inr ⟨i,di,ih,fun c hc => al _ (List.mem_cons_of_mem _ hc),rfl⟩
  · intro v
    have eq : Piece.ends (a::R) = a.tips ++ Piece.ends R := List.flatMap_cons
    rw [eq,List.mem_append,Piece.mem_tips,or_assoc (a := v = a.x ∨ v = a.y),
      m.endpoints,atCut_cons]
    change (v = point t s ∨ v = point t d.lo) ∨ _ ↔ _
    tauto
  · intro i si ih kept
    rcases kept d List.mem_cons_self with il | di
    · exact ⟨a,List.mem_cons_self,hp.edges i si il⟩
    · obtain ⟨b,hb,hbe⟩ := m.edges i di ih (fun c hc => kept c (List.mem_cons_of_mem _ hc))
      exact ⟨b,List.mem_cons_of_mem _ hb,hbe⟩
  · have len : Piece.size (a::R) = (d.lo-s) + Piece.size R := by
      simp only [a, Piece.size,List.map_cons,List.sum_cons,hp.length]
    have lo : loss (d::cs) = (d.hi-d.lo) + loss cs := by
      simp only [loss,List.map_cons,List.sum_cons]
    rw [len,lo]
    have := m.size
    omega
  · intro f g links painted x y hx hy e he
    have ds := painted d List.mem_cons_self
    have tail : Painted t cs f g := fun c hc => painted c (List.mem_cons_of_mem _ hc)
    change e ∈ (x,d.fst) :: (d.snd :: cs.map Cut.snd).zip (cs.map Cut.fst ++ [y]) at he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hx.symm.trans ((links a List.mem_cons_self).trans ds.1)
    · exact m.colors f g (fun b hb => links b (List.mem_cons_of_mem _ hb)) tail
        d.snd y ds.2 hy e he'

theorem inner (t : Track G P σ) (hs : s ≤ t.p.length)
    (after : ∀ c ∈ cs, s < c.lo)
    (valid : ∀ c ∈ cs, c.lo < c.hi ∧ c.hi ≤ t.p.length)
    (ordered : cs.Pairwise (fun c d => c.hi < d.lo)) :
    ∃ h R, Inner t s cs h R := by
  induction cs generalizing s with
  | nil => exact ⟨_,_,inner_empty t hs⟩
  | cons d cs ih =>
    have hd := valid d List.mem_cons_self
    obtain ⟨later,ord⟩ := List.pairwise_cons.mp ordered
    obtain ⟨h,R,m⟩ := ih hd.2 later (fun c hc => valid c (List.mem_cons_of_mem _ hc)) ord
    exact ⟨h,inner_cons t d cs s h (after d List.mem_cons_self) hd.1 later m⟩

end LargeTransversals.Upper.Search.Splice

end

section

/-! # From cuts to all retained rail pieces, including the closure -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {cs : List Cut}

structure Frame (t : Track G P σ) (cs : List Cut) (R : List (Piece (Over G))) : Prop where
  series : Piece.Series R
  protectedEdges : ∃ w ∈ R, 2 ≤ w.path.length ∧
    s(.inl t.x, .inr 0) ∈ w.path.edges ∧ s(.inl t.y, .inr 0) ∈ w.path.edges
  vertices : ∀ v, (∃ a ∈ R, v ∈ a.path.support) ↔ v = .inr 0 ∨
    ∃ i ≤ t.p.length, alive cs i ∧ v = point t i
  endpoints : ∀ v, v ∈ Piece.ends R ↔ atCut t cs v
  edges : ∀ i < t.p.length, keep cs i → ∃ a ∈ R, Splice.railEdge t i ∈ a.path.edges
  size : Piece.size R + loss cs = t.p.length + 2
  colors : ∀ (f : V ⊕ ℕ → Bool) (g : ℕ → Bool), (∀ a ∈ R, f a.x = f a.y) →
    Painted t cs f g → ∀ e ∈ Rails (cutWord cs), g e.1 = g e.2

theorem cutWord_cons_rails (c : Cut) (cs : List Cut) :
    Rails (cutWord (c::cs)) = (c.snd :: cs.map Cut.snd).zip (cs.map Cut.fst ++ [c.fst]) := by
  rw [cutWord,List.map_cons,Cut.word,rails_head,List.map_map,List.map_map]
  rfl

theorem frame (layout : Layout t.p.length cs) : ∃ R, Frame t cs R := by
  cases cs with
  | nil => exact (layout.nonempty rfl).elim
  | cons c cs =>
    obtain ⟨ch,hi⟩ := layout.valid c List.mem_cons_self
    obtain ⟨later,ord⟩ := List.pairwise_cons.mp layout.ordered
    obtain ⟨h,R,m⟩ := inner t hi later
      (fun d hd => layout.valid d (List.mem_cons_of_mem _ hd)) ord
    obtain ⟨hh,hp⟩ := m.bounds
    obtain ⟨w,hw⟩ := wrap t (ch.trans_le hh) hp
    have disjoint : ∀ a ∈ R, w.path.support.Disjoint a.path.support := by
      intro a ha v vw va
      obtain ⟨i,ci,ih,_,rfl⟩ := (m.vertices _).mp ⟨a,ha,va⟩
      rcases (hw.vertices _).mp vw with e | ⟨j,hj,side,e⟩
      · contradiction
      · have := point_inj (ih.le.trans hp) hj e
        omega
    refine ⟨w::R,m.series.cons hw.good disjoint,⟨w,List.mem_cons_self,?_,hw.left,hw.right⟩,
      ?_,?_,?_,?_,?_⟩
    · rw [hw.length]
      omega
    · intro v
      rw [List.exists_mem_cons_iff,hw.vertices,m.vertices]
      constructor
      · rintro ((e | ⟨i,hi',left,rfl⟩) | ⟨i,ci,ih,al,rfl⟩)
        · exact Or.inl e
        · refine Or.inr ⟨i,hi',?_,rfl⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · omega
          · have := later _ hd'
            have := m.last _ hd'
            omega
        · refine Or.inr ⟨i,ih.le.trans hp,?_,rfl⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact Or.inr ci
          · exact al _ hd'
      · rintro (e | ⟨i,hi',al,rfl⟩)
        · exact Or.inl (Or.inl e)
        · by_cases side : i ≤ c.lo ∨ h ≤ i
          · exact Or.inl (Or.inr ⟨i,hi',side,rfl⟩)
          · have := al c List.mem_cons_self
            exact Or.inr ⟨i,by omega,by omega,
              fun d hd => al d (List.mem_cons_of_mem _ hd),rfl⟩
    · intro v
      have eq : Piece.ends (w::R) = w.tips ++ Piece.ends R := List.flatMap_cons
      rw [eq,List.mem_append,Piece.mem_tips,hw.fromRight,hw.toLeft,atCut_cons]
      have := m.endpoints v
      tauto
    · intro i il keep'
      by_cases side : i < c.lo ∨ h ≤ i
      · exact ⟨w,List.mem_cons_self,hw.edges i il side⟩
      · have := keep' c List.mem_cons_self
        obtain ⟨a,ha,e⟩ := m.edges i (by omega) (by omega)
          (fun d hd => keep' d (List.mem_cons_of_mem _ hd))
        exact ⟨a,List.mem_cons_of_mem _ ha,e⟩
    · have len : Piece.size (w::R) = w.path.length + Piece.size R := by
        simp only [Piece.size,List.map_cons,List.sum_cons]
      have lo : loss (c::cs) = (c.hi-c.lo) + loss cs := by
        simp only [loss,List.map_cons,List.sum_cons]
      rw [len,lo,hw.length]
      have := m.size
      omega
    · intro f g links painted
      rw [cutWord_cons_rails]
      have hcut := painted c List.mem_cons_self
      have tail : Painted t cs f g := fun d hd => painted d (List.mem_cons_of_mem _ hd)
      have eq := links w List.mem_cons_self
      rw [hw.fromRight,hw.toLeft] at eq
      exact m.colors f g (fun d hd => links d (List.mem_cons_of_mem _ hd)) tail
        c.snd c.fst hcut.2 (eq.trans hcut.1)

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Putting in one connection per letter -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {cs : List Cut} {wire : ℕ → Stitch t}

def Stitch.piece (s : Stitch t) : Piece (Over G) := ⟨_,_,s.path⟩

theorem Stitch.Valid.good {s : Stitch t} (h : s.Valid) : s.piece.Good :=
  ⟨fun e => h.distinct (point_inj h.start_le h.stop_le e),h.simple⟩

theorem Stitch.tips (s : Stitch t) (v : V ⊕ ℕ) :
    v ∈ s.piece.tips ↔ ∃ i, s.hasEnd i ∧ v = point t i := by
  rw [Piece.mem_tips]
  constructor
  · rintro (h | h)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  · rintro ⟨i,rfl | rfl,h⟩
    · exact Or.inl h
    · exact Or.inr h

noncomputable def bundle (cs : List Cut) (wire : ℕ → Stitch t) :=
  (letters (cutWord cs)).toFinset.toList.map fun a => (wire a).piece

theorem mem_bundle (p : Piece (Over G)) :
    p ∈ bundle cs wire ↔ ∃ a ∈ letters (cutWord cs), (wire a).piece = p := by
  simp only [bundle,List.mem_map,Finset.mem_toList,List.mem_toFinset]

theorem size_bundle (cs : List Cut) (wire : ℕ → Stitch t) :
    Piece.size (bundle cs wire) = gain cs wire := by
  rw [Piece.size,bundle,List.map_map,Finset.sum_map_toList]
  rfl

theorem letter_of_port {a i : ℕ} (h : port cs a i) : a ∈ letters (cutWord cs) := by
  obtain ⟨d,hd,e⟩ := h
  exact mem_letters.mpr ⟨_,List.mem_map_of_mem (f := Cut.word) hd,e.imp And.left And.left⟩

theorem Fits.bundle_series (fit : Fits t cs wire) : Piece.Series (bundle cs wire) := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := (mem_bundle p).mp hp
    exact (fit.valid a ha).good
  · rw [bundle,List.pairwise_map]
    have nd := (letters (cutWord cs)).toFinset.nodup_toList
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne
    rw [Finset.mem_toList,List.mem_toFinset] at ha hb
    exact fit.disjoint a ha b hb ne

theorem Fits.bundle_ends (fit : Fits t cs wire) (v : V ⊕ ℕ) :
    v ∈ Piece.ends (bundle cs wire) ↔ atCut t cs v := by
  rw [Piece.mem_ends,atCut_port]
  constructor
  · rintro ⟨p,hp,hv⟩
    obtain ⟨a,ha,rfl⟩ := (mem_bundle p).mp hp
    obtain ⟨i,hi,he⟩ := ((wire a).tips _).mp hv
    exact ⟨a,i,(fit.ports a ha i).mp hi,he⟩
  · rintro ⟨a,i,hp,rfl⟩
    have ha := letter_of_port hp
    exact ⟨_,(mem_bundle _).mpr ⟨a,ha,rfl⟩,
      ((wire a).tips _).mpr ⟨i,(fit.ports a ha i).mpr hp,rfl⟩⟩

theorem Fits.paint_at_port (fit : Fits t cs wire) (f : V ⊕ ℕ → Bool)
    (h : ∀ p ∈ bundle cs wire, f p.x = f p.y) {a i : ℕ} (e : port cs a i) :
    f (point t i) = f (wire a).piece.x := by
  have m := letter_of_port e
  rcases (fit.ports a m i).mpr e with rfl | rfl
  · rfl
  · exact (h _ ((mem_bundle _).mpr ⟨a,m,rfl⟩)).symm

theorem Fits.painted (fit : Fits t cs wire) (f : V ⊕ ℕ → Bool)
    (h : ∀ p ∈ bundle cs wire, f p.x = f p.y) :
    Painted t cs f (fun a => f (wire a).piece.x) := by
  intro d hd
  exact ⟨fit.paint_at_port f h ⟨d,hd,Or.inl ⟨rfl,rfl⟩⟩,
    fit.paint_at_port f h ⟨d,hd,Or.inr ⟨rfl,rfl⟩⟩⟩

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Realization of a connected cut word on the protected track

An invariant two-colouring of all physical pieces restricts to a colouring
of the letters. Connectivity of the word then makes the colouring constant.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {cs : List Cut} {wire : ℕ → Stitch t}
    {R : List (Piece (Over G))}

theorem Frame.single (fr : Frame t cs R) (h : Layout t.p.length cs) (fit : Fits t cs wire) :
    Piece.Single (R ++ bundle cs wire) := by
  intro f agree
  let g (a : ℕ) := f (wire a).piece.x
  have rail : ∀ p ∈ R, f p.x = f p.y := fun p hp => agree p (List.mem_append_left _ hp)
  have uses : ∀ p ∈ bundle cs wire, f p.x = f p.y :=
    fun p hp => agree p (List.mem_append_right _ hp)
  have colors := fr.colors f g rail (fit.painted f uses)
  have all := (connected_iff _).mp h.circuit.2 g colors
  have transfer : ∀ v ∈ Piece.ends (R ++ bundle cs wire),
      ∃ a ∈ letters (Rails (cutWord cs)), f v = g a := by
    intro v hv
    have ht : atCut t cs v := by
      rw [Piece.ends,List.flatMap_append,List.mem_append] at hv
      exact hv.elim (fr.endpoints v).mp (fit.bundle_ends v).mp
    obtain ⟨a,i,hp,rfl⟩ := (atCut_port _ _ _).mp ht
    exact ⟨a,(rails_perm_letters _).mem_iff.mpr (letter_of_port hp),fit.paint_at_port _ uses hp⟩
  intro x hx y hy
  obtain ⟨a,ha,hx'⟩ := transfer x hx
  obtain ⟨b,hb,hy'⟩ := transfer y hy
  exact hx'.trans ((all _ ha _ hb).trans hy'.symm)

theorem Frame.system (fr : Frame t cs R) (h : Layout t.p.length cs) (fit : Fits t cs wire) :
    Piece.System (R ++ bundle cs wire) := by
  apply fr.series.system fit.bundle_series (fun v => (fr.endpoints v).trans
    (fit.bundle_ends v).symm) _ (fr.single h fit)
  intro a ha b hb v va vb
  obtain ⟨u,hu,rfl⟩ := (mem_bundle b).mp hb
  have valid := fit.valid u hu
  rcases (fr.vertices v).mp ⟨a,ha,va⟩ with rfl | ⟨i,hi,_,rfl⟩
  · exact (valid.free vb).elim
  · exact ((wire u).tips _).mpr ⟨i,valid.outside i hi vb,rfl⟩

theorem realize (h : Layout t.p.length cs) (fit : Fits t cs wire) :
    ∃ z, ∃ c : (Over G).Walk z z, Realized t cs wire c := by
  obtain ⟨R,fr⟩ := frame h
  obtain ⟨w,hw,long,left,right⟩ := fr.protectedEdges
  have m := List.mem_append_left (bundle cs wire) hw
  obtain ⟨c,hc,u⟩ := Piece.assemble (fr.system h fit) m long
  refine ⟨_,c,hc,u.edges _ m left,u.edges _ m right,?_,?_,?_,?_⟩
  · intro a ha
    exact u.edges _ (List.mem_append_right _ ((mem_bundle _).mpr ⟨a,ha,rfl⟩))
  · intro i hi keep'
    obtain ⟨a,ha,e⟩ := fr.edges i hi keep'
    exact u.edges _ (List.mem_append_left _ ha) e
  · intro v
    rw [u.vertices]
    constructor
    · rintro ⟨p,hp,hv⟩
      rcases List.mem_append.mp hp with ha | hb
      · exact ((fr.vertices _).mp ⟨p,ha,hv⟩).imp_right Or.inl
      · obtain ⟨a,ha,rfl⟩ := (mem_bundle _).mp hb
        exact Or.inr (Or.inr ⟨a,ha,hv⟩)
    · rintro (h0 | hs | ⟨a,ha,hv⟩)
      · obtain ⟨p,hp,hv⟩ := (fr.vertices _).mpr (Or.inl h0)
        exact ⟨p,List.mem_append_left _ hp,hv⟩
      · obtain ⟨p,hp,hv⟩ := (fr.vertices _).mpr (Or.inr hs)
        exact ⟨p,List.mem_append_left _ hp,hv⟩
      · exact ⟨_,List.mem_append_right _ ((mem_bundle _).mpr ⟨a,ha,rfl⟩),hv⟩
  · have total : c.length = Piece.size R + gain cs wire := by
      rw [u.length,← size_bundle,Piece.size,List.map_append,List.sum_append]
      rfl
    have := fr.size
    omega

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Choosing an arc of D with exact restrictions on its vertices -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {o : V} {d : G.Walk o o} {l r : ℕ}

def Band (outer : Bool) (l r i : ℕ) : Prop :=
  if outer then i ≤ l ∨ r ≤ i else l ≤ i ∧ i ≤ r

theorem band_left (b : Bool) (h : l ≤ r) : Band b l r l := by
  cases b <;> simp [Band,h]

theorem band_right (b : Bool) (h : l ≤ r) : Band b l r r := by
  cases b <;> simp [Band,h]

variable [DecidableEq V]

structure ArcSpec (d : G.Walk o o) (l r : ℕ) (outer : Bool)
    {x y : V} (p : G.Walk x y) : Prop where
  path : p.IsPath
  sub : p.support.toFinset ⊆ d.support.toFinset
  band : ∀ v ∈ p.support, Band outer l r (d.tail.support.idxOf v)
  length : outer = true → d.length ≤ p.length + (r-l)

theorem slice_vertex {x y v : V} {p : G.Walk x y} (hp : p.IsPath)
    (ord : l ≤ r) (hr : r ≤ p.length) (hv : v ∈ (walkSlice p ord).support) :
    v ∈ p.support.toFinset ∧ l ≤ p.support.idxOf v ∧ p.support.idxOf v ≤ r := by
  have m := List.mem_toFinset.mpr hv
  rw [walkSlice_verts _ ord hr] at m
  refine ⟨walkSpan_subset _ _ _ m,?_⟩
  obtain ⟨i,li,ir,rfl⟩ := mem_walkSpan.mp m
  rw [path_idx_get hp (ir.trans hr)]
  exact ⟨li,ir⟩

theorem short_arc (hc : d.IsCycle) (lt : l < r) (end_le : r ≤ d.tail.length) :
    ∃ p : G.Walk (d.tail.getVert l) (d.tail.getVert r), ArcSpec d l r false p := by
  refine ⟨walkSlice d.tail lt.le,walkSlice_path hc.isPath_tail lt.le,?_,?_,by simp⟩
  · rw [walkSlice_verts _ lt.le end_le,← cycle_open hc]
    exact walkSpan_subset _ _ _
  · exact fun _ hv => (slice_vertex hc.isPath_tail lt.le end_le hv).2

theorem outer_arc (hc : d.IsCycle) (lt : l < r) (end_le : r ≤ d.tail.length) :
    ∃ p : G.Walk (d.tail.getVert l) (d.tail.getVert r), ArcSpec d l r true p := by
  let p := walkSlice d.tail end_le
  let q := walkSlice d.tail (Nat.zero_le l)
  have edge : G.Adj (d.tail.getVert d.tail.length) (d.tail.getVert 0) := by
    rw [Walk.getVert_length,Walk.getVert_zero]
    exact d.adj_snd hc.not_nil
  have hp := walkSlice_path hc.isPath_tail end_le
  have hq := walkSlice_path hc.isPath_tail (Nat.zero_le l)
  have vr : ∀ v ∈ p.support, v ∈ d.tail.support.toFinset ∧
      r ≤ d.tail.support.idxOf v ∧ d.tail.support.idxOf v ≤ d.tail.length :=
    fun _ h => slice_vertex hc.isPath_tail end_le le_rfl h
  have vl : ∀ v ∈ q.support, v ∈ d.tail.support.toFinset ∧
      0 ≤ d.tail.support.idxOf v ∧ d.tail.support.idxOf v ≤ l :=
    fun _ h => slice_vertex hc.isPath_tail (Nat.zero_le l) (lt.le.trans end_le) h
  have sep : p.support.Disjoint q.support := by
    intro v hv hu
    have := (vr v hv).2.1
    have := (vl v hu).2.2
    omega
  have path : (p.append (.cons edge q)).IsPath := by
    apply join_path hp ((Walk.cons_isPath_iff edge q).mpr
      ⟨hq,fun hm => sep p.end_mem_support hm⟩)
    intro v hv hm
    exact (List.mem_cons.mp hm).resolve_right (sep hv)
  have info : ∀ v ∈ (p.append (.cons edge q)).reverse.support,
      v ∈ d.support.toFinset ∧ Band true l r (d.tail.support.idxOf v) := by
    intro v hv
    rw [Walk.support_reverse,List.mem_reverse,Walk.mem_support_append_iff,Walk.support_cons,
      List.mem_cons] at hv
    rw [← cycle_open hc]
    rcases hv with h | rfl | h
    · exact ⟨(vr _ h).1,Or.inr (vr _ h).2.1⟩
    · exact ⟨(vr _ p.end_mem_support).1,Or.inr (vr _ p.end_mem_support).2.1⟩
    · exact ⟨(vl _ h).1,Or.inl (vl _ h).2.2⟩
  refine ⟨_,path.reverse,fun v h => (info _ (List.mem_toFinset.mp h)).1,
    fun v h => (info _ h).2,?_⟩
  intro _
  rw [Walk.length_reverse,Walk.length_append,Walk.length_cons,walkSlice_length _ end_le le_rfl,
    walkSlice_length _ (Nat.zero_le l) (lt.le.trans end_le)]
  have := d.length_tail_add_one hc.not_nil
  omega

theorem arc_at {x y : V} (hc : d.IsCycle) (lt : l < r) (hr : r ≤ d.tail.length)
    (hlx : d.tail.getVert l = x) (hry : d.tail.getVert r = y) (b : Bool) :
    ∃ p : G.Walk x y, ArcSpec d l r b p := by
  subst x y
  cases b
  · exact short_arc hc lt hr
  · exact outer_arc hc lt hr

end LargeTransversals.Upper.Search.Splice

end
