module

public import LPTLCT.Upper.Search.SpliceLayout
public import LPTLCT.Upper.Search.RestoreGap

@[expose] public section

section

/-!
# Opening a circuit at a formal edge

Treat the marker as an ordinary subdivision vertex. The assertions on
supports and edge sets are exact, so they also apply to any other
unresolved markers and the protected edge.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u α v m : V}

/-- Remove a marked vertex from a cycle and orient the resulting path
by the two prescribed neighbors. No incidence away from the marker changes. -/
theorem cut_marker_mem {p : G.Walk u u} (hp : p.IsCycle) (hne : α ≠ v)
    (ha : s(α,m) ∈ p.edges) (hv : s(v,m) ∈ p.edges) :
    ∃ q : G.Walk α v, q.IsPath ∧ q.length + 2 = p.length ∧
      (∀ x, x ∈ q.support ↔ x ∈ p.support ∧ x ≠ m) ∧
      ∀ e, e ∈ q.edges ↔ e ∈ p.edges ∧ m ∉ e := by
  classical
  have hm := p.snd_mem_support_of_mem_edges ha
  let c := p.rotate m hm
  have hc : c.IsCycle := hp.rotate hm
  have notnil : ¬c.tail.Nil := by
    intro h
    have l := hc.three_le_length
    have t := Walk.length_eq_zero_iff.mpr h
    rw [Walk.length_tail] at t
    omega
  let d := c.tail.dropLast
  have hconcat : d.concat (c.tail.adj_penultimate notnil) = c.tail :=
    c.tail.concat_dropLast _
  have hd : d.IsPath ∧ m ∉ d.support :=
    (Walk.isPath_concat (c.tail.adj_penultimate notnil)).mp (by
      rw [hconcat]
      exact hc.isPath_tail)
  have length : d.length + 2 = p.length := by
    have h₁ : d.length + 1 = c.tail.length := c.tail.length_dropLast_add_one notnil
    have h₂ := c.length_tail_add_one hc.not_nil
    have h₃ : c.length = p.length := p.length_rotate m hm
    omega
  have verts : ∀ x, x ∈ d.support ↔ x ∈ p.support ∧ x ≠ m := by
    intro x
    have hs : m :: (d.support ++ [m]) = c.support := by
      rw [show d.support ++ [m] = c.tail.support from c.tail.support_dropLast_concat notnil]
      exact c.cons_support_tail hc.not_nil
    rw [← p.mem_support_rotate_iff m hm, ← hs, List.mem_cons, List.mem_append,
      List.mem_singleton]
    constructor
    · exact fun h => ⟨Or.inr (Or.inl h), fun e => hd.2 (e ▸ h)⟩
    · rintro ⟨h | h | h, ne⟩
      · exact (ne h).elim
      · exact h
      · exact (ne h).elim
  have split : ∀ e, e ∈ p.edges ↔
      e = s(m,c.snd) ∨ e ∈ d.edges ∨ e = s(c.tail.penultimate,m) := by
    intro e
    have es : s(m,c.snd) :: (d.edges ++ [s(c.tail.penultimate,m)]) = c.edges := by
      rw [← List.concat_eq_append, ← Walk.edges_concat d (c.tail.adj_penultimate notnil),
        hconcat, ← Walk.edges_cons (c.adj_snd hc.not_nil), c.cons_tail_eq hc.not_nil]
    rw [← (p.rotate_edges m hm).perm.mem_iff, ← es, List.mem_cons, List.mem_append,
      List.mem_singleton]
  have edges : ∀ e, e ∈ d.edges ↔ e ∈ p.edges ∧ m ∉ e := by
    intro e
    rw [split]
    constructor
    · exact fun h => ⟨Or.inr (Or.inl h), fun hm' => hd.2 (Walk.mem_support_of_mem_edges h hm')⟩
    · rintro ⟨rfl | he | rfl, ne⟩
      · exact (ne (Sym2.mem_iff.mpr (Or.inl rfl))).elim
      · exact he
      · exact (ne (Sym2.mem_iff.mpr (Or.inr rfl))).elim
  have neighbors : ∀ x, s(x,m) ∈ p.edges → x = c.snd ∨ x = c.tail.penultimate := by
    intro x hx
    have hxm := (p.adj_of_mem_edges hx).ne
    rcases (split _).mp hx with h | h | h
    · exact Or.inl ((Sym2.eq_iff.mp h).resolve_left (fun z => hxm z.1)).1
    · exact (hd.2 (d.snd_mem_support_of_mem_edges h)).elim
    · exact Or.inr ((Sym2.eq_iff.mp h).resolve_right (fun z => hxm z.1)).1
  rcases neighbors α ha with e | e <;> rcases neighbors v hv with f | f
  · exact (hne (e.trans f.symm)).elim
  · subst α v
    exact ⟨d, hd.1, length, verts, edges⟩
  · subst α v
    refine ⟨d.reverse, hd.1.reverse, by rw [Walk.length_reverse, length], ?_, ?_⟩
    · simpa only [Walk.support_reverse, List.mem_reverse] using verts
    · simpa only [Walk.edges_reverse, List.mem_reverse] using edges
  · exact (hne (e.trans f.symm)).elim

theorem cut_marker_exact [DecidableEq V] {p : G.Walk u u} (hp : p.IsCycle) (hne : α ≠ v)
    (ha : s(α,m) ∈ p.edges) (hv : s(v,m) ∈ p.edges) :
    ∃ q : G.Walk α v, q.IsPath ∧ q.length + 2 = p.length ∧
      q.support.toFinset = p.support.toFinset.erase m ∧
      ∀ e, e ∈ q.edges ↔ e ∈ p.edges ∧ m ∉ e := by
  obtain ⟨q, hq, hlen, verts, edges⟩ := cut_marker_mem hp hne ha hv
  refine ⟨q, hq, hlen, ?_, edges⟩
  ext x
  rw [Finset.mem_erase, List.mem_toFinset, List.mem_toFinset, verts, and_comm]

theorem cut_marker {p : G.Walk u u} (hp : p.IsCycle) (hne : α ≠ v)
    (ha : s(α,m) ∈ p.edges) (hv : s(v,m) ∈ p.edges) :
    ∃ q : G.Walk α v, q.IsPath ∧ q.length + 2 = p.length ∧
      m ∉ q.support ∧ q.support ⊆ p.support ∧
      ∀ e ∈ p.edges, m ∉ e → e ∈ q.edges := by
  obtain ⟨q, hq, hlen, verts, edges⟩ := cut_marker_mem hp hne ha hv
  exact ⟨q, hq, hlen, fun h => ((verts _).mp h).2 rfl,
    fun _ h => ((verts _).mp h).1, fun e h ne => (edges e).mpr ⟨h, ne⟩⟩

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# From unchanged incidences to whole ranges

If a position of the range occurs on the new walk, the original edge
on either side is present. Propagating to the next position shows that
a whole range of unchanged incidences is either wholly present or wholly
absent. This remains true after opening a marker off the original rail.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u w a b c d m : V}
    {r : G.Walk u w} {p : G.Walk a b} {q : G.Walk c d} {x l h : ℕ}

theorem edge_avoids (off : m ∉ r.support) (i : ℕ) : m ∉ edge r i := by
  intro hm
  rcases Sym2.mem_iff.mp hm with e | e <;> exact off (e.symm ▸ r.getVert_mem_support _)

/-- A marker not on the rail can be opened without affecting local soundness. -/
theorem Sound.cut_marker [DecidableEq V] (ok : Sound r p x)
    (off : m ∉ r.support) (sub : q.support.toFinset = p.support.toFinset.erase m)
    (edges : ∀ e, e ∈ q.edges ↔ e ∈ p.edges ∧ m ∉ e) : Sound r q x := by
  intro hx i hi hi'
  have mem := List.mem_toFinset.mpr hx
  rw [sub, Finset.mem_erase, List.mem_toFinset] at mem
  exact (edges _).mpr ⟨ok mem.2 i hi hi', edge_avoids off i⟩

theorem Intact.cut_marker (ok : Intact r p l h) (off : m ∉ r.support)
    (edges : ∀ e, e ∈ q.edges ↔ e ∈ p.edges ∧ m ∉ e) : Intact r q l h :=
  fun i hi hi' => (edges _).mpr ⟨ok i hi hi', edge_avoids off i⟩

theorem Absent.of_subset (ok : Absent r p l h) (sub : q.support ⊆ p.support) :
    Absent r q l h :=
  fun i hi hi' mem => ok i hi hi' (sub mem)

/-- Each position in a sound range is present exactly when its left end is. -/
theorem mem_iff_left_of_sound (hi : h ≤ r.length)
    (ok : ∀ j, l ≤ j → j ≤ h → Sound r p j) (lx : l ≤ x) (xh : x ≤ h) :
    r.getVert x ∈ p.support ↔ r.getVert l ∈ p.support := by
  induction x, lx using Nat.le_induction with
  | base => rfl
  | succ x lx ih =>
    have xh' : x < h := xh
    rw [← ih xh'.le]
    constructor
    · intro hx
      exact p.fst_mem_support_of_mem_edges
        (ok (x+1) (Nat.le_succ_of_le lx) xh hx x (xh'.trans_le hi) (Or.inr rfl))
    · intro hx
      exact p.snd_mem_support_of_mem_edges
        (ok x lx xh'.le hx x (xh'.trans_le hi) (Or.inl rfl))

/-- Preserving all incidences at the surviving points excludes partial erasure.
The empty-edge case `l = h` does not force the singleton to occur. -/
theorem intact_or_absent (bounds : l ≤ h) (hi : h ≤ r.length)
    (ok : ∀ x, l ≤ x → x ≤ h → Sound r p x) : Intact r p l h ∨ Absent r p l h := by
  by_cases left : r.getVert h ∈ p.support
  · left
    intro i li ih
    have mem := (mem_iff_left_of_sound hi ok li ih.le).mpr
      ((mem_iff_left_of_sound hi ok bounds le_rfl).mp left)
    exact ok i li ih.le mem i (ih.trans_le hi) (Or.inl rfl)
  · right
    intro i li ih mem
    exact left ((mem_iff_left_of_sound hi ok bounds le_rfl).mpr
      ((mem_iff_left_of_sound hi ok li ih).mp mem))

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# A one-ended connection of a previous generation

The free end is on the starting interval. The other end is the specified
stop of the label. All positions are measured on the original rail, even
when the circuit already contains other detours. The index type of the
file is internal so that different generations can be stored together.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a b : V}

/-- A stored history and its final cable to the new gate. The exterior
set can include whole trees instead of just the individual branches used. -/
structure Work (r : G.Walk u w) where
  Index : Type
  file : File Index r
  port : ℕ
  trim : ℕ
  stop : ℕ
  budget : ℕ
  fits : file.Fits port trim
  stop_le : stop ≤ r.length
  separated : port ≠ stop
  c : Cable r (r.getVert stop)
  entry : file.Entry c budget
  exterior : Finset V
  last_sub : c.inside ⊆ exterior
  link_sub : ∀ i y hy, (file.link i y hy).inside ⊆ exterior

namespace Work

variable {r : G.Walk u w} (W : Work r)

/-- Conditions at the moment the provisional edge is opened. -/
structure Clean (m : V) (p : G.Walk a a) : Prop where
  cycle : p.IsCycle
  long : W.budget + W.trim + 4 ≤ p.length
  off : m ∉ r.support
  left : s(r.getVert W.port,m) ∈ p.edges
  right : s(r.getVert W.stop,m) ∈ p.edges
  start : ∀ x ∈ W.file.start, Intact r p (min W.port x) (max W.port x)
  slots : ∀ i,
    Intact r p (low (W.file.book.tags i)) (high (W.file.book.tags i)) ∨
    Absent r p (low (W.file.book.tags i)) (high (W.file.book.tags i))
  clear : Disjoint W.exterior p.support.toFinset

/-- Guarantees available for the next application. -/
structure Result (m : V) (p : G.Walk a a) (q : G.Walk b b) : Prop where
  cycle : q.IsCycle
  length : p.length ≤ q.length + W.budget + W.trim + 2
  removed : m ∉ q.support
  keep : ∀ e ∈ p.edges, m ∉ e → ¬ W.file.UsedEdge W.port e → e ∈ q.edges
  sound : ∀ j, j ≤ r.length → ¬ W.file.OnRail W.port j → j ≠ W.stop →
    Sound r p j → Sound r q j
  support : ∀ y ∈ q.support, y ∈ p.support ∨ y ∈ W.exterior ∨
    ∃ j, W.file.OnRail W.port j ∧ r.getVert j = y

/-- One step with arbitrary pivot choices and a prescribed provisional
marker. Opening and closing take place inside the same ambient graph. -/
def Resolution (r : G.Walk u w) : Prop :=
  ∀ (W : Work r) {m a : V} {p : G.Walk a a}, r.IsPath → W.Clean m p →
    ∃ (b : V) (q : G.Walk b b), W.Result m p q

end Work
end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Reading a rail and its clock from the other end

The second walk is specified by its coordinates. This also covers reversing
a physical track before mapping it into the graph with formal edges.
Only positions in the closed coordinate range are reflected.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock Splice

variable {V : Type*} {G : SimpleGraph V} {u w u' w' a b v : V}
    {r : G.Walk u w} {r' : G.Walk u' w'} {p : G.Walk a b} {i x l h n : ℕ}

structure RailFlip (r : G.Walk u w) (r' : G.Walk u' w') : Prop where
  length : r'.length = r.length
  vert : ∀ i ≤ r.length, r'.getVert (r.length - i) = r.getVert i

namespace RailFlip

theorem reverse (r : G.Walk u w) : RailFlip r r.reverse := by
  refine ⟨Walk.length_reverse _,fun i hi => ?_⟩
  rw [Walk.getVert_reverse,Nat.sub_sub_self hi]

theorem track [DecidableEq V] {P : Finset V} {σ : ℕ} (t : Track G P σ) :
    RailFlip (t.p.map (embed G)) (t.reverse.p.map (embed G)) := by
  change RailFlip _ (t.p.reverse.map (embed G))
  rw [← Walk.reverse_map]
  exact reverse _

theorem atPos (f : RailFlip r r') (hi : i ≤ r.length) :
    r'.getVert i = r.getVert (r.length - i) := by
  simpa only [Nat.sub_sub_self hi] using f.vert _ (Nat.sub_le r.length i)

theorem symm (f : RailFlip r r') : RailFlip r' r := by
  refine ⟨f.length.symm,fun i hi => ?_⟩
  rw [f.length] at hi ⊢
  exact (f.atPos hi).symm

theorem support (f : RailFlip r r') : v ∈ r'.support ↔ v ∈ r.support := by
  rw [Walk.mem_support_iff_exists_getVert,Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨i,rfl,hi⟩
    exact ⟨_, f.symm.vert _ hi, (Nat.sub_le _ _).trans f.length.le⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨_, f.vert _ hi, (Nat.sub_le _ _).trans f.length.ge⟩

theorem atEdge (f : RailFlip r r') (hi : i < r.length) :
    edge r' i = edge r (r.length - (i+1)) := by
  rw [edge,edge,f.atPos hi.le,f.atPos hi,
    show r.length - (i+1) + 1 = r.length-i by omega, Sym2.eq_swap]

theorem sound (f : RailFlip r r') (hx : x ≤ r.length) (ok : Sound r p x) :
    Sound r' p (r.length - x) := by
  intro mem i hi near
  rw [f.vert _ hx] at mem
  rw [f.length] at hi
  rw [f.atEdge hi]
  exact ok mem _ (by omega) (by omega)

theorem intact (f : RailFlip r r') (hi : h ≤ r.length) (ok : Intact r p l h) :
    Intact r' p (r.length - h) (r.length - l) := by
  intro i h₁ h₂
  rw [f.atEdge (by omega : i < r.length)]
  exact ok _ (by omega) (by omega)

theorem absent (f : RailFlip r r') (hl : l ≤ r.length) (hi : h ≤ r.length)
    (ok : Absent r p l h) : Absent r' p (r.length - h) (r.length - l) := by
  intro i h₁ h₂
  rw [f.atPos (by omega : i ≤ r.length)]
  exact ok _ (by omega) (by omega)

end RailFlip

/-- Reflect a finite set of positions in the closed interval from zero to n. -/
def reflected (n : ℕ) (s : Finset ℕ) : Finset ℕ := s.image (n-·)

namespace reflected

variable {s : Finset ℕ} {t : ℕ → ℕ} {d : ℕ}

theorem intro (n : ℕ) (hx : x ∈ s) : n-x ∈ reflected n s :=
  mem_image.mpr ⟨x,hx,rfl⟩

theorem mem (bd : ∀ i ∈ s, i ≤ n) : x ∈ reflected n s ↔ x ≤ n ∧ n-x ∈ s := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨Nat.sub_le _ _,by rw [Nat.sub_sub_self (bd i hi)]; exact hi⟩
  · rintro ⟨hx,inset⟩
    simpa only [Nat.sub_sub_self hx] using intro n inset

theorem range (bd : ∀ i ∈ s, i ≤ n) :
    InRange (reflected n s) x ↔ x ≤ n ∧ InRange s (n-x) := by
  constructor
  · rintro ⟨l,hl,r,hr,lx,xr⟩
    obtain ⟨_,lh⟩ := (mem bd).mp hl
    obtain ⟨rn,rh⟩ := (mem bd).mp hr
    exact ⟨xr.trans rn,_,rh,_,lh,by omega,by omega⟩
  · rintro ⟨xn,l,hl,r,hr,lx,xr⟩
    exact ⟨_,intro n hr,_,intro n hl,by omega,by omega⟩

theorem ready (bd : ∀ i ∈ s, i ≤ n) (ok : Ready s t x d) :
    Ready (reflected n s) (fun i => t (n-i)) (n-x) d := by
  obtain ⟨l,hl,r,hr,lx,xr,pay⟩ := ok
  have rn := bd _ hr
  have ln := bd _ hl
  refine ⟨_,intro n hr,_,intro n hl,by omega,by omega,?_⟩
  dsimp only
  rw [Nat.sub_sub_self rn,Nat.sub_sub_self ln,max_comm]
  omega

end reflected
end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Carrying records into the graph with formal edges

The inclusion preserves every position and clock. In particular it neither
uses any marker nor changes which interiors intersect. The `overTo` version
handles the propositionally equal target supplied by `getVert_map`.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Splice

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w v : V}
    {r : G.Walk u w} {v' : V ⊕ ℕ} {port trim budget : ℕ}

omit [DecidableEq V] in
theorem embed_injective (G : SimpleGraph V) : Function.Injective (embed G) :=
  fun _ _ e => Sum.inl.inj e

namespace Cable

/-- Transport a physical cable to an explicitly specified image endpoint. -/
def overTo (c : Cable r v) (eq : embed G v = v') : Cable (r.map (embed G)) v' where
  pivot := c.pivot
  path := (c.path.map (embed G)).copy (Walk.getVert_map (embed G) r c.pivot).symm eq
  bound := (Walk.length_map (embed G) r).symm ▸ c.bound
  exterior := by
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact c.exterior.1.map (embed_injective G)
    · intro z hz hr
      rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      rw [List.mem_toFinset, Walk.support_map, List.mem_map] at hr
      obtain ⟨y,hy,hxy⟩ := hr
      obtain rfl := embed_injective G hxy
      rw [Walk.getVert_map, ← eq]
      exact (c.exterior.2 _ hx (List.mem_toFinset.mpr hy)).imp
        (congrArg (embed G)) (congrArg (embed G))
  positive := by
    rw [Walk.length_copy, Walk.length_map]
    exact c.positive

@[simp] theorem overTo_pivot (c : Cable r v) (eq : embed G v = v') :
    (c.overTo eq).pivot = c.pivot := rfl

@[simp] theorem overTo_length (c : Cable r v) (eq : embed G v = v') :
    (c.overTo eq).path.length = c.path.length := by
  simp only [overTo, Walk.length_copy, Walk.length_map]

@[simp] theorem overTo_support (c : Cable r v) (eq : embed G v = v') :
    (c.overTo eq).path.support = c.path.support.map (embed G) := by
  simp only [overTo, Walk.support_copy, Walk.support_map]

@[simp] theorem overTo_edges (c : Cable r v) (eq : embed G v = v') :
    (c.overTo eq).path.edges = c.path.edges.map (Sym2.map (embed G)) := by
  simp only [overTo, Walk.edges_copy, Walk.edges_map]

@[simp] theorem overTo_inside (c : Cable r v) (eq : embed G v = v') :
    (c.overTo eq).inside = c.inside.image (embed G) := by
  ext z
  rw [mem_inside, overTo_support, overTo_pivot, Walk.getVert_map, ← eq, mem_image,
    List.mem_map]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h₁,h₂⟩
    exact ⟨x,(c.mem_inside _).mpr ⟨hx, fun e => h₁ (congrArg (embed G) e),
      fun e => h₂ (congrArg (embed G) e)⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,h₁,h₂⟩ := (c.mem_inside x).mp hx
    exact ⟨⟨x,mem,rfl⟩, fun e => h₁ (embed_injective G e), fun e => h₂ (embed_injective G e)⟩

/-- The free target need not be a position on the rail. -/
def over (c : Cable r v) : Cable (r.map (embed G)) (.inl v) := c.overTo rfl

@[simp] theorem over_pivot (c : Cable r v) : c.over.pivot = c.pivot := rfl

@[simp] theorem over_length (c : Cable r v) : c.over.path.length = c.path.length :=
  c.overTo_length rfl

@[simp] theorem over_support (c : Cable r v) :
    c.over.path.support = c.path.support.map (embed G) :=
  c.overTo_support rfl

@[simp] theorem over_edges (c : Cable r v) :
    c.over.path.edges = c.path.edges.map (Sym2.map (embed G)) :=
  c.overTo_edges rfl

@[simp] theorem over_inside (c : Cable r v) : c.over.inside = c.inside.image (embed G) :=
  c.overTo_inside rfl

end Cable

namespace File

/-- The clock book, physical coordinates, and starting interval are verbatim. -/
def over (F : File I r) : File I (r.map (embed G)) where
  book := F.book
  start := F.start
  horizon := F.horizon
  start_le := by rw [Walk.length_map]; exact F.start_le
  tag_le := by rw [Walk.length_map]; exact F.tag_le
  early := F.early
  link := fun i y hy => (F.link i y hy).overTo (Walk.getVert_map (embed G) r y).symm
  rule := by
    intro i y hy
    dsimp only
    rw [Cable.overTo_length]
    exact F.rule i y hy
  separate := by
    intro i y hy j z hz ne
    rw [Cable.overTo_inside, Cable.overTo_inside, disjoint_image (embed_injective G)]
    exact F.separate i y hy j z hz ne

@[simp] theorem over_book (F : File I r) : F.over.book = F.book := rfl
@[simp] theorem over_start (F : File I r) : F.over.start = F.start := rfl
@[simp] theorem over_horizon (F : File I r) : F.over.horizon = F.horizon := rfl
@[simp] theorem over_link (F : File I r) (i y hy) :
    F.over.link i y hy = (F.link i y hy).overTo (Walk.getVert_map (embed G) r y).symm := rfl
@[simp] theorem over_onRail (F : File I r) (port i : ℕ) :
    F.over.OnRail port i ↔ F.OnRail port i := Iff.rfl

variable {F : File I r} {c : Cable r v}

theorem Fits.over (h : F.Fits port trim) : F.over.Fits port trim :=
  ⟨by rw [Walk.length_map]; exact h.port_le, h.short, h.separate⟩

theorem Entry.overTo (h : F.Entry c budget) (eq : embed G v = v') :
    F.over.Entry (c.overTo eq) budget := by
  constructor
  · rw [Cable.overTo_length]
    exact h.source
  · intro i y hy ne
    rw [over_link, Cable.overTo_inside, Cable.overTo_inside, disjoint_image (embed_injective G)]
    exact h.separate i y hy ne

theorem Entry.over (h : F.Entry c budget) : F.over.Entry c.over budget :=
  h.overTo rfl

end File

namespace Work

/-- Reinterpret a physical older connection in the graph with formal edges. -/
def over (W : Work r) : Work (r.map (embed G)) where
  Index := W.Index
  file := W.file.over
  port := W.port
  trim := W.trim
  stop := W.stop
  budget := W.budget
  fits := W.fits.over
  stop_le := by rw [Walk.length_map]; exact W.stop_le
  separated := W.separated
  c := W.c.overTo (Walk.getVert_map (embed G) r W.stop).symm
  entry := W.entry.overTo _
  exterior := W.exterior.image (embed G)
  last_sub := by
    rw [Cable.overTo_inside]
    exact image_mono _ W.last_sub
  link_sub := by
    intro i y hy
    rw [File.over_link, Cable.overTo_inside]
    exact image_mono _ (W.link_sub i y hy)

@[simp] theorem over_file (W : Work r) : W.over.file = W.file.over := rfl
@[simp] theorem over_port (W : Work r) : W.over.port = W.port := rfl
@[simp] theorem over_stop (W : Work r) : W.over.stop = W.stop := rfl
@[simp] theorem over_trim (W : Work r) : W.over.trim = W.trim := rfl
@[simp] theorem over_budget (W : Work r) : W.over.budget = W.budget := rfl
@[simp] theorem over_c (W : Work r) :
    W.over.c = W.c.overTo (Walk.getVert_map (embed G) r W.stop).symm := rfl
@[simp] theorem over_exterior (W : Work r) : W.over.exterior = W.exterior.image (embed G) := rfl

end Work
end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Replacing the provisional edge of an older gate

This is the interface between one open-path reversal and the iteration
on circuits. In particular we keep track of the removed marker and all
incidences needed to open further provisional edges.
-/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph Finset Clock

variable {I V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w a b m v : V}
    {r : G.Walk u w} {p : G.Walk a a} {q : G.Walk b b}
    {F : File I r} {port trim j i : ℕ}

theorem File.Fits.rail_bound (fit : F.Fits port trim) (hj : F.OnRail port j) :
    j ≤ r.length := by
  rcases hj with ⟨x,hx,_,hi⟩ | ⟨t,_,_,z,hz,_,hi⟩
  · exact hi.trans (max_le fit.port_le (F.start_le _ hx))
  · exact hi.trans (F.tag_le t z hz)

theorem File.slots_of_sound (F : File I r) (p : G.Walk a b)
    (hs : ∀ i j, InRange (F.book.tags i) j → Sound r p j) (t : I) :
    Intact r p (low (F.book.tags t)) (high (F.book.tags t)) ∨
    Absent r p (low (F.book.tags t)) (high (F.book.tags t)) := by
  by_cases active : (F.book.tags t).Nonempty
  · have lo : low (F.book.tags t) ∈ F.book.tags t := by
      rw [low, dite_eq_left active]
      exact min'_mem _ _
    have hi : high (F.book.tags t) ∈ F.book.tags t := by
      rw [high, dite_eq_left active]
      exact max'_mem _ _
    have le : low (F.book.tags t) ≤ high (F.book.tags t) := by
      rw [low, dite_eq_left active]
      exact min'_le _ _ hi
    exact intact_or_absent le (F.tag_le t _ hi) (fun j lj jh => hs t j ⟨_,lo,_,hi,lj,jh⟩)
  · left
    intro j _ hh
    simp [high, active] at hh

namespace Work

variable {W : Work r}

theorem pivot_on_rail (W : Work r) : W.file.OnRail W.port W.c.pivot := by
  rcases W.entry.source with ⟨hx,_⟩ | ⟨i,h⟩
  · exact Or.inl ⟨_,hx,min_le_right _ _,le_max_right _ _⟩
  · exact Or.inr ⟨i,h.ready.inRange⟩

/-- All sites touched by a chosen earlier connection are issued by that
file, outside the rail, or at the prescribed terminal. -/
theorem locate (W : Work r) {y : V}
    (hy : y ∈ W.c.path.support ∨ W.file.Owned W.port y) :
    y = r.getVert W.stop ∨ (y ∈ W.exterior ∧ y ∉ r.support) ∨
    ∃ j, W.file.OnRail W.port j ∧ r.getVert j = y := by
  rcases hy with hl | ho | ⟨i,z,hz,hi⟩
  · by_cases sy : y = r.getVert W.stop
    · exact Or.inl sy
    by_cases py : y = r.getVert W.c.pivot
    · exact Or.inr (Or.inr ⟨_,W.pivot_on_rail,py.symm⟩)
    have inside := (W.c.mem_inside _).mpr ⟨hl,py,sy⟩
    exact Or.inr (Or.inl ⟨W.last_sub inside,W.c.outside inside⟩)
  · exact Or.inr (Or.inr ho)
  · exact Or.inr (Or.inl ⟨W.link_sub i z hz hi,(W.file.link i z hz).outside hi⟩)

/-- Applying a single open-path resolution to any compatible circuit. -/
theorem resolve (res : ∀ I : Type, File.Resolution r I) : Work.Resolution r := by
  intro W m a p hr cl
  have ne : r.getVert W.port ≠ r.getVert W.stop :=
    fun e => W.separated (hr.getVert_injOn W.fits.port_le W.stop_le e)
  obtain ⟨d,hd,len,verts,edges⟩ := cut_marker_exact cl.cycle ne cl.left cl.right
  have dsub : d.support ⊆ p.support := by
    intro z hz
    have h := List.mem_toFinset.mpr hz
    rw [verts, mem_erase, List.mem_toFinset] at h
    exact h.2
  have free : Disjoint W.exterior d.support.toFinset :=
    cl.clear.mono_right (verts ▸ erase_subset _ _)
  have op : W.file.Open W.port W.trim W.budget W.c d := by
    refine ⟨hd,?_,⟨?_,?_,?_⟩, free.mono_left W.last_sub⟩
    · have l := cl.long
      omega
    · exact fun x hx => (cl.start x hx).cut_marker cl.off edges
    · exact fun i => (cl.slots i).imp (fun h => h.cut_marker cl.off edges)
        (fun h => h.of_subset dsub)
    · exact fun i y hy => free.mono_left (W.link_sub i y hy)
  obtain ⟨sites,b,q,ans⟩ := res W.Index W.file W.c d hr W.fits W.entry op
  have extra (y : V) (hy : y ∈ q.support) : y ∈ d.support ∨ y ∈ W.exterior ∨
      ∃ j, W.file.OnRail W.port j ∧ r.getVert j = y := by
    rcases ans.support y hy with hd' | hs | ht
    · exact Or.inl hd'
    · rcases W.locate (ans.touched y hs) with rfl | ⟨he,_⟩ | ht
      · exact Or.inl d.end_mem_support
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ht)
    · exact Or.inr (Or.inr ht)
  refine ⟨b,q,ans.cycle,?_,?_,?_,?_,?_⟩
  · have l := ans.length
    omega
  · intro h
    rcases extra m h with hd' | he | ⟨j,_,eq⟩
    · have hm := List.mem_toFinset.mpr hd'
      rw [verts,mem_erase] at hm
      exact hm.1 rfl
    · exact disjoint_left.mp cl.clear he
        (List.mem_toFinset.mpr (p.snd_mem_support_of_mem_edges cl.left))
    · exact cl.off (eq ▸ r.getVert_mem_support _)
  · exact fun e he hm => ans.keep _ ((edges e).mpr ⟨he,hm⟩)
  · intro j hj away stop sound
    apply ans.sound j hj _ (sound.cut_marker cl.off verts edges)
    intro hs
    rcases W.locate (ans.touched _ hs) with e | ⟨_,outside⟩ | ⟨i,hi,e⟩
    · exact stop (hr.getVert_injOn hj W.stop_le e)
    · exact outside (r.getVert_mem_support j)
    · exact away (hr.getVert_injOn (W.fits.rail_bound hi) hj e ▸ hi)
  · exact fun y hy => (extra y hy).imp (fun h => dsub h) id

theorem Result.keep_edge (ans : W.Result m p q) (hr : r.IsPath) (off : m ∉ r.support)
    (hi : i < r.length) (mem : edge r i ∈ p.edges)
    (out : ¬ W.file.OnRail W.port i ∨ ¬ W.file.OnRail W.port (i+1)) :
    edge r i ∈ q.edges := by
  apply ans.keep _ mem (edge_avoids off i)
  rintro ⟨j,hj,eq,a,b⟩
  obtain rfl := edge_injective hr hi hj eq
  exact out.elim (fun h => h a) (fun h => h b)

theorem Result.keep_off (ans : W.Result m p q) {e : Sym2 V} (he : e ∈ p.edges)
    (hm : m ∉ e) (off : e ∉ r.edges) : e ∈ q.edges := by
  apply ans.keep e he hm
  rintro ⟨i,hi,rfl,_⟩
  exact off (edge_mem r hi)

/-- No other provisional edge changes when one of its ends is off the
physical rail and the marker being opened is different. -/
theorem Result.keep_formal (ans : W.Result m p q) {x y : V}
    (he : s(x,y) ∈ p.edges) (hx : m ≠ x) (hy : m ≠ y) (off : y ∉ r.support) :
    s(x,y) ∈ q.edges :=
  ans.keep_off he (fun h => (Sym2.mem_iff.mp h).elim hx hy)
    (fun h => off (r.snd_mem_support_of_mem_edges h))

end Work
end LargeTransversals.Upper.Search.Restore

end
