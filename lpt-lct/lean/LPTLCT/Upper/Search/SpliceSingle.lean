module

public import LPTLCT.Upper.Arms
public import LPTLCT.Upper.Search.IntactStitch

@[expose] public section

section

/-! # Inserting the two disjoint root links at the ends of an arc -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}

def dIdx (z : Arms G F X σ a) (i : Fin a.q) :=
  z.d.tail.support.idxOf (z.links.link i).x

theorem dIdx_spec (z : Arms G F X σ a) (i : Fin a.q) :
    z.lo ≤ dIdx z i ∧ dIdx z i ≤ z.hi ∧
      z.d.tail.getVert (dIdx z i) = (z.links.link i).x := by
  obtain ⟨j,lo,hi,eq⟩ := mem_walkSpan.mp (z.locate i)
  have pos : dIdx z i = j := by
    rw [dIdx,← eq,path_idx_get z.cycle.isPath_tail (hi.trans z.inRange)]
  exact pos.symm ▸ (show z.lo ≤ j ∧ j ≤ z.hi ∧
    z.d.tail.getVert j = (z.links.link i).x from ⟨lo,hi,eq⟩)

structure Pass (z : Arms G F X σ a) (i j : Fin a.q) (b : Bool) (s : Stitch z.t) : Prop where
  increasing : dIdx z i < dIdx z j
  valid : s.Valid
  start : s.start = z.rootPos i
  stop : s.stop = z.rootPos j
  gain : b = true → z.d.length ≤ s.path.length + (z.hi-z.lo)
  origin : ∀ w ∈ s.path.support, ∃ v, w = .inl v ∧
    ((v ∈ z.d.support ∧ Band b (dIdx z i) (dIdx z j) (z.d.tail.support.idxOf v)) ∨
      (v ∉ z.d.support ∧ (v ∈ (z.links.link i).verts ∨ v ∈ (z.links.link j).verts)))

theorem pass (z : Arms G F X σ a) (i j : Fin a.q) (b : Bool)
    (lt : dIdx z i < dIdx z j) : ∃ s, Pass z i j b s := by
  obtain ⟨lo,_,eu⟩ := dIdx_spec z i
  obtain ⟨_,hi,ev⟩ := dIdx_spec z j
  obtain ⟨q,hq⟩ := arc_at z.cycle lt (hi.trans z.inRange) eu ev b
  have ne : i ≠ j := fun h => lt.ne (congrArg (dIdx z) h)
  have dis := z.links.disjoint ne
  have disr := z.links.reverse.disjoint ne
  let r := (z.links.link i).reverse.across (z.links.link j).reverse q
  have ext : Exterior z.P r := Link.across_exterior disr z.miss.symm hq.path hq.sub
  have start := (z.root_eq i).symm
  have stop := (z.root_eq j).symm
  let p := r.copy start stop
  let s : Stitch z.t := ⟨z.rootPos i,z.rootPos j,p.map (embed G)⟩
  have vert : s.path.support = r.support.map (embed G) := by
    change (p.map (embed G)).support = _
    erw [Walk.support_map,Walk.support_copy]
  have distinct : s.start ≠ s.stop :=
    fun h => Link.y_ne dis (start.trans ((congrArg z.t.p.getVert h).trans stop.symm))
  have simple : s.path.IsPath := by
    apply Walk.IsPath.map (f := embed G) (p := p) (fun _ _ e => Sum.inl.inj e)
    erw [Walk.isPath_copy]
    exact ext.1
  refine ⟨s,lt,⟨distinct,(z.root_bound i).le,(z.root_bound j).le,simple,?_,?_⟩,
    rfl,rfl,?_,?_⟩
  · intro k hk hv
    rw [vert,List.mem_map] at hv
    obtain ⟨v,m,e⟩ := hv
    have eq : v = z.t.p.getVert k := Sum.inl.inj e
    subst v
    rcases ext.2 _ m (z.t.mem k) with e' | e'
    · exact Or.inl (z.t.hp.getVert_injOn hk (z.root_bound i).le (e'.trans start))
    · exact Or.inr (z.t.hp.getVert_injOn hk (z.root_bound j).le (e'.trans stop))
  · rw [vert,List.mem_map]
    rintro ⟨_,_,e⟩
    contradiction
  · intro outer
    change z.d.length ≤ (p.map (embed G)).length + _
    erw [Walk.length_map,Walk.length_copy,Link.length_across]
    apply (hq.length outer).trans
    exact Nat.add_le_add ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
      (show dIdx z j - dIdx z i ≤ z.hi-z.lo by omega)
  · intro w hw
    rw [vert,List.mem_map] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    have inr := List.mem_toFinset.mpr hv
    erw [Link.vertices_across,Link.verts_reverse,Link.verts_reverse,mem_union,mem_union] at inr
    refine ⟨v,rfl,?_⟩
    rcases inr with (vi | vq) | vj
    · by_cases vd : v ∈ z.d.support
      · have eq := (z.links.link i).left v (List.mem_toFinset.mpr vd) (Link.mem_verts.mp vi)
        exact Or.inl ⟨vd,by rw [eq]; exact band_left b lt.le⟩
      · exact Or.inr ⟨vd,Or.inl vi⟩
    · exact Or.inl ⟨List.mem_toFinset.mp (hq.sub vq),hq.band v (List.mem_toFinset.mp vq)⟩
    · by_cases vd : v ∈ z.d.support
      · have eq := (z.links.link j).left v (List.mem_toFinset.mpr vd) (Link.mem_verts.mp vj)
        exact Or.inl ⟨vd,by rw [eq]; exact band_right b lt.le⟩
      · exact Or.inr ⟨vd,Or.inr vj⟩

variable {z : Arms G F X σ a} {i j k l : Fin a.q} {b c : Bool} {s u : Stitch z.t}

theorem Pass.disjoint (h : Pass z i j b s) (m : Pass z k l c u)
    (sep : ∀ n, Band b (dIdx z i) (dIdx z j) n → Band c (dIdx z k) (dIdx z l) n → False) :
    s.path.support.Disjoint u.path.support := by
  intro w ws wu
  obtain ⟨v,rfl,hv⟩ := h.origin w ws
  obtain ⟨v',e,hv'⟩ := m.origin _ wu
  obtain rfl := Sum.inl.inj e
  rcases hv with ⟨hd,hb⟩ | ⟨hd,hl⟩ <;> rcases hv' with ⟨vd,vb⟩ | ⟨vd,vl⟩
  · exact sep _ hb vb
  · exact vd hd
  · exact hd vd
  · have clash : ∀ r t : Fin a.q, v ∈ (z.links.link r).verts → v ∈ (z.links.link t).verts →
        Band b (dIdx z i) (dIdx z j) (dIdx z r) →
        Band c (dIdx z k) (dIdx z l) (dIdx z t) → False := by
      intro r t vr vt hb hc
      by_cases eq : r = t
      · subst t
        exact sep _ hb hc
      · exact disjoint_left.mp (z.links.disjoint eq) vr vt
    rcases hl with vi | vj <;> rcases vl with vk | vl
    · exact clash i k vi vk (band_left b h.increasing.le) (band_left c m.increasing.le)
    · exact clash i l vi vl (band_left b h.increasing.le) (band_right c m.increasing.le)
    · exact clash j k vj vk (band_right b h.increasing.le) (band_left c m.increasing.le)
    · exact clash j l vj vl (band_right b h.increasing.le) (band_right c m.increasing.le)

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Pairing the extreme root links and consecutive interior links

The argument applies to every positive even number of links.
-/

namespace LargeTransversals.Upper.Search.Splice.DSlot

variable {r base : ℕ}

def first (j : Fin (r/2)) : Fin r :=
  ⟨if j.val = 0 then 0 else 2*j.val - 1,by split <;> omega⟩

def last (j : Fin (r/2)) : Fin r :=
  ⟨if j.val = 0 then r - 1 else 2*j.val,by split <;> omega⟩

def outer (j : Fin (r/2)) := decide (j.val = 0)

def slot (hr : 2 ≤ r) (i : Fin r) : Fin (r/2) :=
  ⟨(i.val+1)/2 % (r/2),Nat.mod_lt _ (by omega)⟩

theorem increasing (j : Fin (r/2)) : first j < last j := by
  simp only [Fin.lt_def,first,last]
  split <;> omega

theorem first_letter (base : ℕ) (j : Fin (r/2)) :
    dLetter base (first j) = base+j.val := by
  have e : ((first j).val + 1)/2 = j.val := by
    simp only [first]
    split <;> omega
  rw [dLetter,e,Nat.mod_eq_of_lt j.isLt]

theorem last_letter (base : ℕ) (j : Fin (r/2)) :
    dLetter base (last j) = base+j.val := by
  by_cases zero : j.val = 0
  · have e : ((last j).val + 1)/2 = r/2 := by
      simp only [last,ite_eq_left zero]
      omega
    rw [dLetter,e,Nat.mod_self,zero]
  · have e : ((last j).val + 1)/2 = j.val := by
      simp only [last,ite_eq_right zero]
      omega
    rw [dLetter,e,Nat.mod_eq_of_lt j.isLt]

theorem letter_iff (even : r%2 = 0) (base : ℕ) (j : Fin (r/2)) (i : Fin r) :
    dLetter base i = base+j.val ↔ i = first j ∨ i = last j := by
  constructor
  · intro h
    unfold dLetter at h
    by_cases lo : (i.val+1)/2 < r/2
    · rw [Nat.mod_eq_of_lt lo] at h
      simp only [Fin.ext_iff,first,last]
      split <;> omega
    · have eq : (i.val+1)/2 = r/2 := by omega
      rw [eq,Nat.mod_self] at h
      have zero : j.val = 0 := by omega
      apply Or.inr
      rw [Fin.ext_iff]
      simp only [last,ite_eq_left zero]
      omega
  · rintro (rfl | rfl)
    · exact first_letter base j
    · exact last_letter base j

theorem apart {p : Fin r → ℕ} (mono : StrictMono p) {j k : Fin (r/2)} (hj : j < k)
    {x : ℕ} (u : Band (outer j) (p (first j)) (p (last j)) x)
    (v : Band (outer k) (p (first k)) (p (last k)) x) : False := by
  have kpos : k.val ≠ 0 := by omega
  have inside : p (first k) ≤ x ∧ x ≤ p (last k) := by
    simpa only [Band,outer,decide_eq_true_eq,ite_eq_right kpos] using v
  by_cases zero : j.val = 0
  · have out : x ≤ p (first j) ∨ p (last j) ≤ x := by
      simpa only [Band,outer,decide_eq_true_eq,ite_eq_left zero] using u
    have front : p (first j) < p (first k) := mono (by
      simp only [Fin.lt_def,first,ite_eq_left zero,ite_eq_right kpos]
      omega)
    have back : p (last k) < p (last j) := mono (by
      simp only [Fin.lt_def,last,ite_eq_left zero,ite_eq_right kpos]
      omega)
    omega
  · have inner : p (first j) ≤ x ∧ x ≤ p (last j) := by
      simpa only [Band,outer,decide_eq_true_eq,ite_eq_right zero] using u
    have gap : p (last j) < p (first k) := mono (by
      simp only [Fin.lt_def,first,last,ite_eq_right zero,ite_eq_right kpos]
      omega)
    omega

theorem disjoint {p : Fin r → ℕ} (mono : StrictMono p) {j k : Fin (r/2)} (ne : j ≠ k)
    {x : ℕ} (u : Band (outer j) (p (first j)) (p (last j)) x)
    (v : Band (outer k) (p (first k)) (p (last k)) x) : False :=
  ne.lt_or_gt.elim (fun lt => apart mono lt u v) (fun gt => apart mono gt v u)

end LargeTransversals.Upper.Search.Splice.DSlot

end

section

/-! # Physical realization of the prescribed matching via D -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph DSlot

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {r : ℕ}

theorem even_detours (z : Arms G F X σ a) (p : Fin r → Fin a.q) (base : ℕ)
    (hr : 2 ≤ r) (even : r%2 = 0)
    (ordered : StrictMono fun i => z.d.tail.support.idxOf (z.links.link (p i)).x) :
    ∃ wire, Detours z p base wire := by
  have strict : StrictMono (fun i => dIdx z (p i)) := ordered
  choose s hs using fun j : Fin (r/2) =>
    pass z (p (first j)) (p (last j)) (DSlot.outer j) (strict (increasing j))
  let wire (n : ℕ) := s ⟨(n-base)%(r/2),Nat.mod_lt _ (by omega)⟩
  have eq (j : Fin (r/2)) : wire (base+j.val) = s j := by
    apply congrArg s
    apply Fin.ext
    dsimp only
    rw [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt j.isLt]
  have atLetter (i : Fin r) : wire (dLetter base i) = s (slot hr i) := eq (slot hr i)
  refine ⟨wire,?_,?_,?_,?_,?_⟩
  · intro i
    rw [atLetter]
    exact (hs _).valid
  · intro i u
    let j := slot hr i
    rw [atLetter,Stitch.hasEnd,(hs _).start,(hs _).stop]
    change u = z.rootPos (p (first j)) ∨ u = z.rootPos (p (last j)) ↔
      ∃ k : Fin r, dLetter base k = base+j.val ∧ u = z.rootPos (p k)
    constructor
    · rintro (h | h)
      · exact ⟨_,first_letter _ j,h⟩
      · exact ⟨_,last_letter _ j,h⟩
    · rintro ⟨k,h,e⟩
      rcases (letter_iff even base j k).mp h with rfl | rfl
      · exact Or.inl e
      · exact Or.inr e
  · intro i j ne
    rw [atLetter,atLetter]
    have other : slot hr i ≠ slot hr j :=
      fun e => ne (congrArg (fun k : Fin (r/2) => base+k.val) e)
    exact (hs _).disjoint (hs _) (fun _ => DSlot.disjoint strict other)
  · intro i v hv
    rw [atLetter] at hv
    obtain ⟨x,hx,h⟩ := (hs _).origin v hv
    refine ⟨x,hx,?_⟩
    rcases h with ⟨hd,_⟩ | ⟨_,h | h⟩
    · exact Or.inl hd
    · exact Or.inr ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩
  · let j : Fin (r/2) := ⟨0,by omega⟩
    have zero : wire base = s j := eq j
    rw [zero]
    exact (hs j).gain rfl

theorem exists_detours (z : Arms G F X σ a) (p : Fin r → Fin a.q) (base : ℕ)
    (ht : r = 2 ∨ r = 4 ∨ r = 6)
    (ordered : StrictMono fun i => z.d.tail.support.idxOf (z.links.link (p i)).x) :
    ∃ wire, Detours z p base wire :=
  even_detours z p base (by omega) (by omega) ordered

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Cut-word realization and the length comparison after resolving the cables

The main entries are `realize`, `exists_detours`, `Realized.sound`, and
`Realized.cost_bound`. Only the new cycle has to be opened. No virtual edge
belongs to the final comparison path in G.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {cs : List Cut}

theorem Layout.distinct (h : Layout t.p.length cs) : t.x ≠ t.y := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  have := h.valid _ hc
  intro e
  have eq := t.hp.getVert_injOn (Nat.zero_le t.p.length) (Nat.le_refl t.p.length)
    (by rw [Walk.getVert_zero,Walk.getVert_length]; exact e)
  omega

theorem gain_le {a : ℕ} (wire : ℕ → Stitch t) (ha : a ∈ letters (cutWord cs)) :
    (wire a).path.length ≤ gain cs wire :=
  Finset.single_le_sum (f := fun i => (wire i).path.length)
    (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr ha)

theorem loss_le {b : ℕ} (h : ∀ c ∈ cs, c.hi-c.lo ≤ b) :
    loss cs ≤ cs.length*b := by
  induction cs with
  | nil => simp [loss]
  | cons c cs ih =>
    have a := h c List.mem_cons_self
    have d := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have len : loss (c::cs) = (c.hi-c.lo) + loss cs := by
      simp only [loss,List.map_cons,List.sum_cons]
    rw [len,List.length_cons,Nat.succ_mul]
    omega

/-- The initial gain can never exceed the total of the original cuts, the
allowed deficit, and the losses during resolution. Here the losses can also
include the temporary marker edges which disappear. -/
theorem Realized.cost_bound {wire : ℕ → Stitch t} {u v : V ⊕ ℕ}
    {c : (Over G).Walk u u} {d : (Over G).Walk v v} {cost : ℕ}
    (real : Realized t cs wire c) (h : Layout t.p.length cs)
    (hc : d.IsCycle) (ha : s(.inl t.x, .inr 0) ∈ d.edges)
    (hb : s(.inl t.y, .inr 0) ∈ d.edges)
    (free : ∀ i : ℕ, .inr i ∈ d.support → i = 0)
    (budget : c.length ≤ d.length + cost) :
    gain cs wire ≤ loss cs + σ + cost := by
  have final := track_bound h.distinct hc ha hb free
  have start := real.length
  omega

end LargeTransversals.Upper.Search.Splice

end

section

/-! # An open path from an issuing interval to a point on a different link -/

namespace LargeTransversals.Upper.Search.Splice

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D R : Finset V}
    {v : V} {σ : ℕ}

/-- Follow the first link, the specified arc, and only the prefix of the
other link up to the hit. The prefix cannot contain its far end on P. -/
theorem arc_to_hit (l r : Link G D P) (sep : Disjoint l.verts r.verts)
    (off : Disjoint D P) (q : G.Walk l.x r.x) (hq : q.IsPath)
    (sub : q.support.toFinset ⊆ D) (hv : v ∈ r.verts) (away : v ∉ P) :
    ∃ p : G.Walk l.y v, p.IsPath ∧ q.length ≤ p.length ∧
      (∀ u ∈ p.support, u ∈ P → u = l.y) ∧
      p.support.toFinset ⊆ D ∪ (l.verts ∪ r.verts) := by
  obtain ⟨b,t,eq⟩ := Walk.mem_support_iff_exists_append.mp (Link.mem_verts.mp hv)
  have hbt : (b.append t).IsPath := eq ▸ r.isPath
  have subr : ∀ u ∈ b.support, u ∈ r.verts := by
    intro u hu
    rw [Link.mem_verts,eq]
    exact Walk.support_subset_support_append_left b t hu
  have disP : ∀ u ∈ b.support, u ∉ P := by
    intro u hu up
    have same := r.right _ up (Link.mem_verts.mp (subr _ hu))
    have atV := join_unique hbt hu (same.symm ▸ t.end_mem_support)
    exact away (atV ▸ up)
  have first : (l.p.reverse.append q).IsPath := by
    apply join_path l.isPath.reverse hq
    intro u hl hr
    rw [Walk.support_reverse,List.mem_reverse] at hl
    exact l.left _ (sub (List.mem_toFinset.mpr hr)) hl
  refine ⟨(l.p.reverse.append q).append b,?_,?_,?_,?_⟩
  · apply join_path first hbt.of_append_left
    intro u m hb
    rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at m
    rcases m with hl | hd
    · exact (disjoint_left.mp sep (Link.mem_verts.mpr hl) (subr u hb)).elim
    · exact r.left _ (sub (List.mem_toFinset.mpr hd)) (Link.mem_verts.mp (subr u hb))
  · rw [Walk.length_append,Walk.length_append]
    omega
  · intro u m up
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse] at m
    rcases m with (hl | hd) | hb
    · exact l.right _ up hl
    · exact (disjoint_left.mp off (sub (List.mem_toFinset.mpr hd)) up).elim
    · exact (disP _ hb up).elim
  · intro u m
    rw [List.mem_toFinset,Walk.mem_support_append_iff,Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse] at m
    rw [mem_union,mem_union]
    exact m.elim (fun e => e.elim (fun hl => Or.inr (Or.inl (Link.mem_verts.mpr hl)))
      (fun hd => Or.inl (sub (List.mem_toFinset.mpr hd))))
      (fun hb => Or.inr (Or.inr (subr _ hb)))

/-- The only missing rail edge is the one immediately following the root. -/
structure OnePath (t : Track G P σ) (a : ℕ) (D R : Finset V) (L : ℕ)
    {u w : V ⊕ ℕ} (p : (Over G).Walk u w) : Prop where
  simple : p.IsPath
  left : s(.inl t.x, .inr 0) ∈ p.edges
  right : s(.inl t.y, .inr 0) ∈ p.edges
  rail : ∀ i < t.p.length, i ≠ a → Restore.edge (t.p.map (embed G)) i ∈ p.edges
  vertices : ∀ z ∈ p.support, z = .inr 0 ∨ ∃ x, z = .inl x ∧ (x ∈ P ∨ x ∈ D ∪ R)
  length : t.p.length + 1 + L ≤ p.length

theorem single_wrap (t : Track G P σ) {a : ℕ} (ha : a < t.p.length)
    {y : V} (hy : t.p.getVert a = y)
    {q : G.Walk y v} (hq : q.IsPath) (out : ∀ x ∈ q.support, x ∈ P → x = y)
    (sub : q.support.toFinset ⊆ D ∪ R) :
    ∃ p : (Over G).Walk ((t.p.map (embed G)).getVert (a+1)) (.inl v),
      OnePath t a D R q.length p := by
  obtain ⟨b,hb⟩ := wrap t (Nat.lt_succ_self _) ha
  have ex : b.x = (t.p.map (embed G)).getVert (a+1) := by
    rw [hb.fromRight,Walk.getVert_map]
    rfl
  have ey : b.y = embed G y := by rw [hb.toLeft,point,hy,embed_apply]
  let l := b.path.copy ex ey
  let r := q.map (embed G)
  have path : (l.append r).IsPath := by
    have lp : l.IsPath := by rw [Walk.isPath_copy]; exact hb.good.2
    have rp : r.IsPath := hq.map (f := embed G) (fun _ _ e => Sum.inl.inj e)
    apply join_path lp rp
    intro z zl zr
    rw [Walk.support_copy] at zl
    rw [Walk.support_map,List.mem_map] at zr
    obtain ⟨x,hx,rfl⟩ := zr
    rcases (hb.vertices _).mp zl with e | ⟨i,_,_,e⟩
    · contradiction
    · have eq : x = t.p.getVert i := Sum.inl.inj e
      exact congrArg (embed G) (out x hx (eq.symm ▸ t.mem _))
  have kept : b.path.edges ⊆ (l.append r).edges := by
    intro e he
    rw [Walk.edges_append,Walk.edges_copy]
    exact List.mem_append_left _ he
  have spec : OnePath t a D R q.length (l.append r) := by
    refine ⟨path,kept hb.left,kept hb.right,?_,?_,?_⟩
    · intro i hi ne
      rw [rail_edge_eq]
      exact kept (hb.edges i hi (by omega))
    · intro z hz
      rw [Walk.mem_support_append_iff,Walk.support_copy,Walk.support_map,List.mem_map] at hz
      rcases hz with h | ⟨x,hx,rfl⟩
      · rcases (hb.vertices _).mp h with e | ⟨i,_,_,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨_,e,Or.inl (t.mem i)⟩
      · exact Or.inr ⟨x,rfl,Or.inr (sub (List.mem_toFinset.mpr hx))⟩
    · rw [Walk.length_append,Walk.length_copy,Walk.length_map,hb.length]
      omega
  exact ⟨_,spec⟩

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

theorem single_opening (z : Arms G F X σ b) (i j : Fin b.q) (ne : i ≠ j)
    (reserve : ∀ k, (z.links.link k).verts ⊆ R)
    (hv : v ∈ (z.links.link j).verts) (away : v ∉ z.P) :
    ∃ p : (Over G).Walk ((z.t.p.map (embed G)).getVert (z.rootPos i+1)) (.inl v),
      OnePath z.t (z.rootPos i) z.d.support.toFinset R (z.d.length - (z.hi-z.lo)) p := by
  have sep := z.links.disjoint ne
  obtain ⟨q,hq,sub,_,long⟩ := z.long_arc (z.locate i) (z.locate j) (Link.x_ne sep)
  obtain ⟨r,hr,len,out,m⟩ := arc_to_hit _ _ sep z.miss q hq sub hv away
  have small := m.trans (union_subset_union (Subset.refl _) (union_subset (reserve i) (reserve j)))
  obtain ⟨p,hp⟩ := single_wrap z.t (z.root_bound i) (z.root_eq i) hr out small
  refine ⟨p,{hp with length := ?_}⟩
  have := hp.length
  omega

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Resolving a one-sided contact with an original root link -/

namespace LargeTransversals.Upper.Search.Forbid

open Finset SimpleGraph Splice Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D R : Finset V}
    {v x y : V} {a T B : ℕ} {r : G.Walk x y} {h : Head r v}
    {M : Mask V} {A : Window}

theorem single_fits (good : h.Bounded M A T)
    (lo : A.lo = a+1) (ha : a < r.length)
    (separate : ∀ i ∈ M.incident, ¬ A.contains i) :
    h.F.Fits (a+1) A.width := by
  refine ⟨ha,?_,?_⟩
  · intro u hu
    have bound := (good.source u hu).1
    unfold Window.contains at bound
    unfold Window.width Nat.dist
    omega
  · intro u hu i bi j rng
    have bound := (good.source u hu).1
    apply separate i (good.ordinary i ⟨j,rng⟩)
    unfold Between at bi
    unfold Window.contains at bound ⊢
    omega

theorem single_open {p : G.Walk (r.getVert (a+1)) v} (good : h.Bounded M A T)
    (lo : A.lo = a+1) (noRoot : a ∉ M.incident)
    (simple : p.IsPath) (long : T + A.width + 2 ≤ p.length)
    (rail : ∀ i < r.length, i ≠ a → edge r i ∈ p.edges)
    (clear : ∀ w ∈ M.outside, w ∉ p.support) :
    h.F.Open (a+1) A.width h.budget h.c p := by
  have budget := good.length
  refine ⟨simple,by omega,⟨?_,?_,?_⟩,?_⟩
  · intro u hu i il ir
    have bound := (good.source u hu).1
    have := h.F.start_le u hu
    unfold Window.contains at bound
    exact rail i (by omega) (by omega)
  · intro j
    left
    intro i il ir
    have tag := good.ordinary i ⟨j,inRange_of_edge (mem_Ico.mpr ⟨il,ir⟩)⟩
    exact rail i (ir.trans_le (high_le (h.F.tag_le j))) (fun eq => noRoot (eq ▸ tag))
  · intro i u hu
    exact disjoint_left.mpr fun w hw hw' =>
      clear w (good.exterior w ⟨i,u,hu,hw⟩) (List.mem_toFinset.mp hw')
  · exact disjoint_left.mpr fun w hw hw' =>
      clear w (good.last hw) (List.mem_toFinset.mp hw')

variable {σ : ℕ} {t : Track G P σ}
    {p : (Over G).Walk ((t.p.map (embed G)).getVert (a+1)) (.inl v)}
    {L : ℕ} {q0 : V ⊕ ℕ} {q : (Over G).Walk q0 q0}
    {sites : Finset (V ⊕ ℕ)}

theorem single_marker_off (t : Track G P σ) (j i : ℕ) :
    (t.p.map (embed G)).getVert j ≠ .inr i := by
  rw [Walk.getVert_map,embed_apply]
  intro e
  contradiction

theorem single_free (op : OnePath t a D R L p) (h : Head t.p v)
    (res : h.over.F.Result (a+1) B h.over.budget h.over.c p sites q) :
    ∀ i : ℕ, .inr i ∈ q.support → i = 0 := by
  intro i hi
  rcases res.support _ hi with old | site | ⟨j,_,eq⟩
  · rcases op.vertices _ old with same | ⟨_,bad,_⟩
    · exact Sum.inr.inj same
    · contradiction
  · rcases res.touched _ site with cable | ⟨j,_,eq⟩ | ⟨j,u,hu,mem⟩
    · change Sum.inr i ∈ h.c.over.path.support at cable
      rw [Cable.over_support,List.mem_map] at cable
      obtain ⟨_,_,eq⟩ := cable
      contradiction
    · exact (single_marker_off t j i eq).elim
    · obtain ⟨_,_,eq⟩ := (interior_over_iff h.F (.inr i)).mp ⟨j,u,hu,mem⟩
      contradiction
  · exact (single_marker_off t j i eq).elim

theorem single_bound (op : OnePath t a D R L p) (ha : a < t.p.length) (h : Head t.p v)
    (res : h.over.F.Result (a+1) B h.over.budget h.over.c p sites q) :
    L ≤ σ + h.budget + B + 1 := by
  have distinct : t.x ≠ t.y := by
    intro e
    have := t.hp.getVert_injOn (Nat.zero_le t.p.length) (Nat.le_refl t.p.length)
      (by rw [Walk.getVert_zero,Walk.getVert_length]; exact e)
    omega
  have keep (x : V) (m : s(.inl x, .inr 0) ∈ p.edges) :
      s(.inl x, .inr 0) ∈ q.edges := by
    apply res.keep _ m
    rintro ⟨i,_,eq,_⟩
    rcases Sym2.eq_iff.mp eq with ⟨_,e⟩ | ⟨_,e⟩
    · exact single_marker_off t (i+1) 0 e.symm
    · exact single_marker_off t i 0 e.symm
  have finish := track_bound distinct res.cycle (keep _ op.left) (keep _ op.right)
    (single_free op h res)
  have size := op.length
  have pay := res.length
  change p.length ≤ q.length + h.budget + B at pay
  omega

theorem single_pay (op : OnePath t a D R L p) (ha : a < t.p.length)
    (h : Head t.p v) (good : h.Bounded M A T)
    (lo : A.lo = a+1) (noRoot : a ∉ M.incident)
    (separate : ∀ i ∈ M.incident, ¬ A.contains i)
    (external : ∀ z ∈ M.outside, z ∉ P)
    (free : Disjoint M.outside (D ∪ R))
    (long : T + A.width + 2 ≤ L) :
    L ≤ σ + T + A.width + 1 := by
  have clear : ∀ w ∈ (M.over G).outside, w ∉ p.support := by
    intro w hw mem
    rw [Mask.over_outside,mem_image] at hw
    obtain ⟨x,hx,rfl⟩ := hw
    rcases op.vertices _ mem with bad | ⟨y,eq,hv⟩
    · contradiction
    obtain rfl := Sum.inl.inj eq
    exact hv.elim (external _ hx) (disjoint_left.mp free hx)
  have room := op.length
  have fits := (single_fits good lo ha separate).over
  have ready := single_open good.over lo noRoot op.simple (by omega)
    (by rw [Walk.length_map]; exact op.rail) clear
  have simple := t.hp.map (f := embed G) (embed_injective G)
  obtain ⟨sites,z,q,res⟩ := File.resolve _ ℕ _ _ _ simple fits h.over.ready ready
  have bound := single_bound op ha h res
  have := good.length
  omega

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # Excluding a single stopped contact with an original link -/

namespace LargeTransversals.Upper.Search.Forbid

open Finset SimpleGraph Splice

variable {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

theorem initialSingle (z : Arms G F X 0 b) (labels : Finset ℕ) (win : ℕ → Window)
    (link : ℕ → Finset V) (R : Finset V) (fixed : Finset ℕ) (T : ℕ)
    (labels_sub : labels ⊆ univ.image z.rootPos)
    (windows : ∀ i, win (z.rootPos i) = ⟨z.rootPos i+1,z.last i⟩)
    (links : ∀ i, link (z.rootPos i) = (z.links.link i).verts)
    (reserve : ∀ i, (z.links.link i).verts ⊆ R)
    (protect : ∀ i, z.rootPos i ∈ fixed ∧ z.rootPos i+1 ∈ fixed)
    (small : ∀ i, T + (win (z.rootPos i)).width + 20 + (z.hi-z.lo) < z.d.length) :
    Single z.t labels win link z.d.support.toFinset R fixed T := by
  intro a ha y hy ne v hv away _ h M good incident clear external free
  obtain ⟨i,_,rfl⟩ := mem_image.mp (labels_sub ha)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (labels_sub hy)
  have distinct : i ≠ j := fun e => ne (congrArg z.rootPos e)
  rw [links j] at hv
  obtain ⟨p,op⟩ := single_opening z i j distinct reserve hv away
  have skip : z.rootPos i ∉ M.incident :=
    fun e => disjoint_left.mp clear e (protect i).1
  have bound := small i
  have paid := single_pay op (z.root_bound i) h good (by rw [windows]) skip
    (fun x hx => (incident x hx).2) external free (by omega)
  omega

end LargeTransversals.Upper.Search.Forbid

end
