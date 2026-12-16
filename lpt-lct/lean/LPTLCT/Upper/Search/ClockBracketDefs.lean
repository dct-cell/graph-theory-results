module

public import LPTLCT.Upper.Search.GrowLayer

@[expose] public section

section

/-!
# Histories clear of a temporary bracket

The two outer contacts meet their open gap at facing extremes. For the
center take the earliest actual tag inside the gap if one exists and
otherwise keep the proposed contact. Both the old center history and the
chosen outer history then avoid the portion used for the initial step.
-/

namespace LargeTransversals.Upper.Search.Grow.State

open Finset SimpleGraph Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {C : Config t} {A : State C}
  {i j x y z d : ℕ}

theorem AtHead.west {H : Head t.p (t.p.getVert x)}
    (h : A.AtHead i _ d H) (xe : x ∈ A.coords i → d = A.stamp x)
    (gap : ∀ w, x < w → w < z → ¬ A.Covers i w) (xz : x+1 < z) :
    ∀ q, x ≤ q → q < z → ¬ Ordinary H.F q := by
  intro q xq qz occupied
  rcases xq.eq_or_lt with eq | lt
  · subst q
    obtain ⟨s,l,hl,r,hr,lx,xr⟩ := h.ordinary occupied
    obtain ⟨lm,_⟩ := mem_filter.mp hl
    obtain ⟨rm,early⟩ := mem_filter.mp hr
    rcases xr.eq_or_lt with e | lt
    · subst r
      exact early.ne (xe (mem_tags.mp rm).1).symm
    · exact gap (x+1) (by omega) xz ⟨s,l,lm,r,rm,by omega⟩
  · exact gap q lt qz (h.range occupied)

theorem AtHead.east {H : Head t.p (t.p.getVert z)}
    (h : A.AtHead i _ d H) (ze : z ∈ A.coords i → d = A.stamp z)
    (gap : ∀ w, x < w → w < z → ¬ A.Covers i w) (xz : x+1 < z) :
    ∀ q, x < q → q ≤ z → ¬ Ordinary H.F q := by
  intro q xq qz occupied
  rcases qz.eq_or_lt with eq | lt
  · subst q
    obtain ⟨s,l,hl,r,hr,lz,zr⟩ := h.ordinary occupied
    obtain ⟨lm,early⟩ := mem_filter.mp hl
    obtain ⟨rm,_⟩ := mem_filter.mp hr
    rcases lz.eq_or_lt with e | lt
    · subst l
      exact early.ne (ze (mem_tags.mp lm).1).symm
    · exact gap (z-1) (by omega) (by omega) ⟨s,l,lm,r,rm,by omega⟩
  · exact gap q xq lt (h.range occupied)

theorem AtHead.center {c : ℕ} {H : Head t.p (t.p.getVert c)}
    (h : A.AtHead j _ d H) (ml : ¬ A.Covers j x) (mr : ¬ A.Covers j z)
    (first : ∀ u ∈ A.coords j, x < u → u < z → d ≤ A.stamp u) :
    ∀ q, x ≤ q → q ≤ z → ¬ Ordinary H.F q := by
  intro q xq qz occupied
  obtain ⟨s,l,hl,r,hr,lq,qr⟩ := h.ordinary occupied
  obtain ⟨lm,early⟩ := mem_filter.mp hl
  obtain ⟨rm,_⟩ := mem_filter.mp hr
  have xl : x < l := Nat.lt_of_not_ge fun le => ml ⟨s,l,lm,r,rm,le,xq.trans qr⟩
  have rz : r < z := Nat.lt_of_not_ge fun le => mr ⟨s,l,lm,r,rm,lq.trans qz,le⟩
  exact Nat.not_le_of_gt early (first l (mem_tags.mp lm).1 xl (lq.trans qr |>.trans_lt rz))

/-- Find the contact before selecting any actual earlier history.
Strict truncation also removes all other tags with the same arrival time. -/
theorem Hit.center (e : A.Hit j y) (xy : x < y) (yz : y < z)
    (ml : ¬ A.Covers j x) (mr : ¬ A.Covers j z) :
    ∃ c, x < c ∧ c < z ∧ A.Hit j c ∧ ∀ d (H : Head t.p (t.p.getVert c)),
      A.AtHead j _ d H → (c ∈ A.coords j → d = A.stamp c) →
      ∀ q, x ≤ q → q ≤ z → ¬ Ordinary H.F q := by
  let S := (A.coords j).filter (fun u => x < u ∧ u < z)
  by_cases nonempty : S.Nonempty
  · obtain ⟨c,hc,first⟩ := S.exists_min_image A.stamp nonempty
    obtain ⟨old,xc,cz⟩ := mem_filter.mp hc
    refine ⟨c,xc,cz,Or.inl old,?_⟩
    intro d H h ce
    apply h.center ml mr
    intro u hu xu uz
    rw [ce old]
    exact first u (mem_filter.mpr ⟨hu,xu,uz⟩)
  · refine ⟨y,xy,yz,e,?_⟩
    intro d H h _
    apply h.center ml mr
    intro u hu xu uz
    exact (nonempty ⟨u,mem_filter.mpr ⟨hu,xu,uz⟩⟩).elim

end LargeTransversals.Upper.Search.Grow.State

end

section

/-!
# Synchronous resolution of a gap in two paths

We keep a list of distinguished positions in traversal order. Equality
of these lists forces equal filtered prefixes and suffixes at every
retained pivot. An intact gap with retained endpoints therefore occurs
in the same orientation in both paths. The base vertex of a cycle can
also be shifted to any retained position.
-/

namespace LargeTransversals.Upper.Clock

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w y x z : V} {keep : V → Bool}

private theorem split_once {a b c d : List V}
    (nd : (a ++ x :: b).Nodup) (h : a ++ x :: b = c ++ x :: d) :
    a = c ∧ b = d := by
  classical
  have nd' := nd
  rw [h] at nd'
  have ha : x ∉ a := fun hm => nd.disjoint hm List.mem_cons_self
  have hc : x ∉ c := fun hm => nd'.disjoint hm List.mem_cons_self
  have len := congrArg (List.idxOf x) h
  rw [List.idxOf_append_of_notMem ha,List.idxOf_append_of_notMem hc] at len
  simp at len
  obtain ⟨left,right⟩ := List.append_inj h len
  exact ⟨left,(List.cons.inj right).2⟩

/-- Filtering a nonempty append at the common retained vertex. -/
theorem filter_append (a : G.Walk u x) (b : G.Walk x v) (hx : keep x = true) :
    (a.append b).support.filter keep =
      a.support.dropLast.filter keep ++ x :: b.support.tail.filter keep := by
  rw [Walk.support_append_eq_support_dropLast_append,List.filter_append]
  have hb : b.support.filter keep = x :: b.support.tail.filter keep := by
    conv_lhs => rw [← b.cons_tail_support]
    simp only [List.filter_cons,hx,ite_true]
  rw [hb]

/-- Equality of the filtered paths splits canonically at a retained point. -/
theorem filter_split {a : G.Walk u x} {b : G.Walk x v}
    {c : G.Walk w x} {d : G.Walk x y}
    (hp : (a.append b).IsPath)
    (same : (a.append b).support.filter keep = (c.append d).support.filter keep)
    (hx : keep x = true) :
    a.support.filter keep = c.support.filter keep ∧
      b.support.filter keep = d.support.filter keep := by
  have nd := hp.support_nodup.filter keep
  rw [filter_append a b hx] at nd same
  rw [filter_append c d hx] at same
  obtain ⟨left,right⟩ := split_once nd same
  constructor
  · conv_lhs => rw [← a.dropLast_support_concat,List.filter_append,left]
    rw [← List.filter_append,c.dropLast_support_concat]
  · conv_lhs => rw [← b.cons_tail_support]
    conv_rhs => rw [← d.cons_tail_support]
    simp only [List.filter_cons,hx,right]

/-- The orientation of an intact segment is forced by the side on which
its endpoint lies. This also covers a zero-edge segment. -/
theorem forward_segment {a : G.Walk u x} {b : G.Walk x v} {gap : G.Walk x z}
    (hp : (a.append b).IsPath) (sg : gap.IsPath)
    (sub : gap.edges ⊆ (a.append b).edges) (hz : z ∈ b.support) :
    ∃ r : G.Walk z v, b = gap.append r := by
  by_cases eq : x = z
  · subst z
    rw [(Walk.isPath_iff_nil.mp sg).eq_nil]
    exact ⟨b,rfl⟩
  have first := sub (Walk.mk_start_snd_mem_edges (Walk.not_nil_of_ne eq))
  rw [Walk.edges_append,List.mem_append] at first
  rcases first with rev | fwd
  · have hp' : (b.reverse.append a.reverse).IsPath := by
      rw [← Walk.reverse_append]
      exact hp.reverse
    have sub' : gap.edges ⊆ (b.reverse.append a.reverse).edges := by
      rw [← Walk.reverse_append,Walk.edges_reverse]
      exact fun _ h => List.mem_reverse.mpr (sub h)
    have rev' : s(x,gap.snd) ∈ a.reverse.edges := by
      rwa [Walk.edges_reverse,List.mem_reverse]
    obtain ⟨r,h⟩ := joint_segment hp' sg sub' rev'
    have ha : z ∈ a.support := by
      rw [← List.mem_reverse,← Walk.support_reverse,h]
      exact Walk.support_subset_support_append_left _ _ gap.end_mem_support
    exact (eq (join_unique hp ha hz).symm).elim
  · exact joint_segment hp sg sub fwd

/-- Transfer the oriented gap under equality of the filtered paths and
retention of the edges of the gap in the second path. -/
theorem filter_gap {p : G.Walk u v} {q : G.Walk w y} {gap : G.Walk x z}
    (hp : p.IsPath) (hq : q.IsPath) (same : p.support.filter keep = q.support.filter keep)
    (hx : keep x = true) (hz : keep z = true) (sub : gap.IsSubwalk p)
    (edges : gap.edges ⊆ q.edges) : gap.IsSubwalk q := by
  have sg := Walk.isPath_of_isSubwalk sub hp
  have hxq : x ∈ q.support := by
    have h : x ∈ p.support.filter keep := List.mem_filter.mpr
      ⟨sub.support_subset gap.start_mem_support,hx⟩
    rw [same] at h
    exact (List.mem_filter.mp h).1
  obtain ⟨c,d,rfl⟩ := Walk.mem_support_iff_exists_append.mp hxq
  obtain ⟨a,b,rfl⟩ := sub
  rw [← Walk.append_assoc] at hp same
  have suffix := (filter_split hp same hx).2
  have mid : z ∈ (gap.append b).support.filter keep :=
    List.mem_filter.mpr ⟨Walk.support_subset_support_append_left _ _ gap.end_mem_support,hz⟩
  rw [suffix] at mid
  obtain ⟨r,hr⟩ := forward_segment hq sg edges (List.mem_filter.mp mid).1
  exact ⟨c,r,by rw [hr,Walk.append_assoc]⟩

/-- The two remaining pieces agree after deleting an identically oriented
gap from two paths. The second path can use different endpoints. -/
theorem filter_sides {a : G.Walk u x} {b : G.Walk z v}
    {c : G.Walk w x} {d : G.Walk z y} {gap : G.Walk x z}
    (hp : ((a.append gap).append b).IsPath)
    (same : ((a.append gap).append b).support.filter keep =
      ((c.append gap).append d).support.filter keep)
    (hx : keep x = true) (hz : keep z = true) :
    a.support.filter keep = c.support.filter keep ∧
      b.support.filter keep = d.support.filter keep := by
  have right := (filter_split hp same hz).2
  rw [← Walk.append_assoc] at hp
  rw [← Walk.append_assoc,← Walk.append_assoc] at same
  exact ⟨(filter_split hp same hx).1,right⟩

/-- Transfer the gap and return both sides as witnesses. -/
theorem filter_transfer {a : G.Walk u x} {b : G.Walk z v}
    {q : G.Walk w y} {gap : G.Walk x z}
    (hp : ((a.append gap).append b).IsPath) (hq : q.IsPath)
    (same : ((a.append gap).append b).support.filter keep = q.support.filter keep)
    (hx : keep x = true) (hz : keep z = true) (edges : gap.edges ⊆ q.edges) :
    ∃ (c : G.Walk w x) (d : G.Walk z y), q = (c.append gap).append d ∧
      a.support.filter keep = c.support.filter keep ∧
      b.support.filter keep = d.support.filter keep := by
  obtain ⟨c,d,rfl⟩ := filter_gap hp hq same hx hz ⟨a,b,rfl⟩ edges
  exact ⟨c,d,rfl,filter_sides hp same hx hz⟩

private theorem filtered_tail {a : G.Walk u x} (ha : ¬ a.Nil) (hx : keep x = true) :
    ∃ l, a.support.tail.filter keep = l ++ [x] := by
  refine ⟨a.tail.support.dropLast.filter keep,?_⟩
  rw [← a.support_tail_of_not_nil ha]
  conv_lhs => rw [← a.tail.dropLast_support_concat,List.filter_append]
  simp [hx]

private theorem rotate_pieces {a : G.Walk u x} {b : G.Walk x u}
    (hp : (a.append b).IsCycle) (hx : keep x = true) :
    ∃ l r, (a.append b).support.tail.filter keep = l ++ x :: r ∧
      (b.append a).support.tail.filter keep = r ++ l ++ [x] := by
  by_cases ha : a.Nil
  · cases ha
    have hb : ¬ b.Nil := by simpa only [Walk.nil_append] using hp.not_nil
    obtain ⟨l,hl⟩ := filtered_tail hb hx
    exact ⟨l,[],by simp [hl]⟩
  obtain ⟨l,hl⟩ := filtered_tail ha hx
  refine ⟨l,b.support.tail.filter keep,?_⟩
  simp only [Walk.tail_support_append,List.filter_append,hl,List.append_assoc,
    List.singleton_append,and_self]

/-- Rotating both cycles to a common retained marker preserves equality
of the entire filtered cyclic order, even if a rotation is trivial. -/
theorem filter_rotate {a : G.Walk u x} {b : G.Walk x u}
    {c : G.Walk w x} {d : G.Walk x w}
    (hp : (a.append b).IsCycle) (hq : (c.append d).IsCycle)
    (same : (a.append b).support.tail.filter keep = (c.append d).support.tail.filter keep)
    (hx : keep x = true) :
    (b.append a).support.tail.filter keep = (d.append c).support.tail.filter keep := by
  obtain ⟨l,r,hl,hr⟩ := rotate_pieces hp hx
  obtain ⟨j,k,hj,hk⟩ := rotate_pieces hq hx
  have nd := hp.support_nodup.filter keep
  rw [hl] at nd same
  rw [hj] at same
  obtain ⟨e,f⟩ := split_once nd same
  rw [hr,hk,e,f]

end LargeTransversals.Upper.Clock

end

section

/-!
# Filtered paths under synchronized path operations

A common join need not be retained by the filter. In particular these
facts also apply when a step appends an off-rail branch hidden from the
comparison.
-/

namespace LargeTransversals.Upper.Clock

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w y x z : V} {keep : V → Bool}

/-- Remove the first position from each path with the same start. -/
theorem filter_tail {p : G.Walk x v} {q : G.Walk x y}
    (same : p.support.filter keep = q.support.filter keep) :
    p.support.tail.filter keep = q.support.tail.filter keep := by
  conv_lhs at same => rw [← p.cons_tail_support]
  conv_rhs at same => rw [← q.cons_tail_support]
  cases h : keep x <;> simpa only [List.filter_cons,h,Bool.false_eq_true,ite_false,
    ite_true,List.cons.injEq,true_and] using same

theorem filter_append_pair {a : G.Walk u x} {b : G.Walk x v}
    {c : G.Walk w x} {d : G.Walk x y}
    (left : a.support.filter keep = c.support.filter keep)
    (right : b.support.filter keep = d.support.filter keep) :
    (a.append b).support.filter keep = (c.append d).support.filter keep := by
  simp only [Walk.support_append,List.filter_append,left,filter_tail right]

theorem filter_reverse_pair {a : G.Walk u x} {b : G.Walk w y}
    (same : a.support.filter keep = b.support.filter keep) :
    a.reverse.support.filter keep = b.reverse.support.filter keep := by
  have rev (l : List V) : l.reverse.filter keep = (l.filter keep).reverse := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      cases h : keep x <;> simp [h,ih]
  rw [Walk.support_reverse,Walk.support_reverse,rev,rev,same]

/-- Synchronous turning at a chosen gap with a common cable. -/
theorem filter_turn {a : G.Walk u x} {b : G.Walk z v}
    {c : G.Walk w x} {d : G.Walk z v} {gap : G.Walk x z}
    (hp : ((a.append gap).append b).IsPath)
    (same : ((a.append gap).append b).support.filter keep =
      ((c.append gap).append d).support.filter keep)
    (hx : keep x = true) (hz : keep z = true) (cable : G.Walk x v) :
    ((a.append cable).append b.reverse).support.filter keep =
      ((c.append cable).append d.reverse).support.filter keep := by
  obtain ⟨left,right⟩ := filter_sides hp same hx hz
  exact filter_append_pair (filter_append_pair left rfl) (filter_reverse_pair right)

/-- Synchronized delivery into two surviving pieces that have the same
filtered landmark lists. -/
theorem filter_turn_pair {a : G.Walk u x} {b : G.Walk z v}
    {c : G.Walk w x} {d : G.Walk z v}
    (left : a.support.filter keep = c.support.filter keep)
    (right : b.support.filter keep = d.support.filter keep) (cable : G.Walk x v) :
    ((a.append cable).append b.reverse).support.filter keep =
      ((c.append cable).append d.reverse).support.filter keep :=
  filter_append_pair (filter_append_pair left rfl) (filter_reverse_pair right)

/-- Rebase the two records at a kept marker without explicitly supplying
the two cyclic factorizations. -/
theorem filter_rotate_at [DecidableEq V] {p : G.Walk u u} {q : G.Walk v v}
    (hp : p.IsCycle) (hq : q.IsCycle)
    (same : p.support.tail.filter keep = q.support.tail.filter keep)
    (hx : keep x = true) (px : x ∈ p.support) (qx : x ∈ q.support) :
    (p.rotate x px).support.tail.filter keep = (q.rotate x qx).support.tail.filter keep := by
  unfold Walk.rotate
  exact filter_rotate (by rwa [Walk.take_spec]) (by rwa [Walk.take_spec])
    (by rwa [Walk.take_spec,Walk.take_spec]) hx

end LargeTransversals.Upper.Clock

end

section

/-!
# Opening two filtered circuits at the same marked incidence

The arguments allow arbitrary witnesses to the exact cut specification.
After rotation to the marker, both surviving paths are read in the same
direction, since both prescribed neighboring vertices are retained.
-/

namespace LargeTransversals.Upper.Clock

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v m a b : V} {keep : V → Bool}

private theorem tail_one {r : G.Walk a b} (h : r.length = 1) :
    r.support.tail = [b] := by
  cases r with
  | nil => simp at h
  | cons e r =>
    have hz : r.length = 0 := by simpa using h
    cases Walk.length_eq_zero_iff.mp hz
    rfl

private theorem path_after_marker {p : G.Walk m m} {r : G.Walk a b}
    (hp : p.IsCycle) (hr : r.IsPath) (len : r.length + 2 = p.length)
    (sub : ∀ e ∈ r.edges, e ∈ p.edges ∧ m ∉ e) (head : a = p.snd) :
    p.support.tail = r.support ++ [m] := by
  subst a
  have sub' : r.edges ⊆ p.tail.edges := by
    intro e he
    obtain ⟨mem,off⟩ := sub _ he
    rw [← p.cons_tail_eq hp.not_nil,Walk.edges_cons,List.mem_cons] at mem
    exact mem.resolve_left fun h => off (h.symm ▸ Sym2.mem_iff.mpr (Or.inl rfl))
  obtain ⟨b',h⟩ := prefix_of_edges hr hp.isPath_tail sub'
  have t := p.length_tail_add_one hp.not_nil
  rw [h,Walk.length_append] at t
  rw [← p.support_tail_of_not_nil hp.not_nil,h,Walk.support_append,tail_one (by omega)]

private theorem marker_word {p : G.Walk m m} {r : G.Walk a b}
    (hp : p.IsCycle) (ne : a ≠ b) (ha : s(a,m) ∈ p.edges) (hb : s(b,m) ∈ p.edges)
    (hr : r.IsPath) (len : r.length + 2 = p.length)
    (sub : ∀ e ∈ r.edges, e ∈ p.edges ∧ m ∉ e) :
    p.support.tail = r.support ++ [m] ∨ p.support.tail = r.reverse.support ++ [m] := by
  have neighbor (x : V) (hx : s(x,m) ∈ p.edges) :
      x = p.snd ∨ x = p.tail.penultimate := by
    have nx := (p.adj_of_mem_edges hx).ne
    rw [← p.cons_tail_eq hp.not_nil,Walk.edges_cons,List.mem_cons] at hx
    rcases hx with eq | he
    · exact Or.inl ((Sym2.eq_iff.mp eq).resolve_left (fun h => nx h.1)).1
    · exact Or.inr (hp.isPath_tail.eq_penultimate_of_mem_edges (by rwa [Sym2.eq_swap]))
  rcases neighbor a ha with h | h
  · exact Or.inl (path_after_marker hp hr len sub h)
  · have eq := (neighbor b hb).resolve_right (fun e => ne (h.trans e.symm))
    exact Or.inr (path_after_marker hp hr.reverse (by rw [Walk.length_reverse,len])
      (fun e he => sub e (by simpa only [Walk.edges_reverse,List.mem_reverse] using he)) eq)

private theorem marker_rotate_word [DecidableEq V] {p : G.Walk u u} {r : G.Walk a b}
    (hp : p.IsCycle) (ne : a ≠ b) (ha : s(a,m) ∈ p.edges) (hb : s(b,m) ∈ p.edges)
    (hr : r.IsPath) (len : r.length + 2 = p.length)
    (sub : ∀ e ∈ r.edges, e ∈ p.edges ∧ m ∉ e)
    (hm : m ∈ p.support) :
    (p.rotate m hm).support.tail = r.support ++ [m] ∨
      (p.rotate m hm).support.tail = r.reverse.support ++ [m] := by
  have edges (e : Sym2 V) : e ∈ p.edges → e ∈ (p.rotate m hm).edges :=
    (p.rotate_edges m hm).perm.mem_iff.mpr
  exact marker_word (hp.rotate hm) ne (edges _ ha) (edges _ hb) hr
    (by rwa [Walk.length_rotate]) (fun e he => ⟨edges e (sub e he).1,(sub e he).2⟩)

private theorem head_agrees {p : G.Walk a u} {q : G.Walk b v}
    (ka : keep a = true) (kb : keep b = true)
    (same : p.support.filter keep = q.support.filter keep) : a = b := by
  conv_lhs at same => rw [← p.cons_tail_support]
  conv_rhs at same => rw [← q.cons_tail_support]
  simp only [List.filter_cons,ka,kb,ite_true,List.cons.injEq] at same
  exact same.1

/-- A weak output contract suffices: only the lengths and the forward
implications on edge membership are used. -/
theorem filter_marker_parts [DecidableEq V] {p : G.Walk u u} {q : G.Walk v v}
    {r s : G.Walk a b} (hp : p.IsCycle) (hq : q.IsCycle)
    (same : p.support.tail.filter keep = q.support.tail.filter keep)
    (ne : a ≠ b) (pa : s(a,m) ∈ p.edges) (pb : s(b,m) ∈ p.edges)
    (qa : s(a,m) ∈ q.edges) (qb : s(b,m) ∈ q.edges)
    (km : keep m = true) (ka : keep a = true) (kb : keep b = true)
    (hr : r.IsPath) (lr : r.length + 2 = p.length)
    (er : ∀ e ∈ r.edges, e ∈ p.edges ∧ m ∉ e)
    (hs : s.IsPath) (ls : s.length + 2 = q.length)
    (es : ∀ e ∈ s.edges, e ∈ q.edges ∧ m ∉ e) :
    r.support.filter keep = s.support.filter keep := by
  have pm := p.snd_mem_support_of_mem_edges pa
  have qm := q.snd_mem_support_of_mem_edges qa
  have rot := filter_rotate_at hp hq same km pm qm
  rcases marker_rotate_word hp ne pa pb hr lr er pm with wp | wp <;>
    rcases marker_rotate_word hq ne qa qb hs ls es qm with wq | wq <;>
    rw [wp,wq,List.filter_append,List.filter_append] at rot <;>
    have h := List.append_cancel_right rot
  · exact h
  · exact (ne (head_agrees ka kb h)).elim
  · exact (ne (head_agrees ka kb h.symm)).elim
  · simpa only [Walk.reverse_reverse] using filter_reverse_pair h

/-- The exact output condition of `Search.Restore.cut_marker_exact`. -/
def ExactCut [DecidableEq V] (p : G.Walk u u) (m : V) (r : G.Walk a b) : Prop :=
  r.IsPath ∧ r.length + 2 = p.length ∧
    r.support.toFinset = p.support.toFinset.erase m ∧
    ∀ e, e ∈ r.edges ↔ e ∈ p.edges ∧ m ∉ e

/-- Synchronous opening with the two exact cut witnesses. -/
theorem filter_marker [DecidableEq V] {p : G.Walk u u} {q : G.Walk v v}
    {r s : G.Walk a b} (hp : p.IsCycle) (hq : q.IsCycle)
    (same : p.support.tail.filter keep = q.support.tail.filter keep)
    (ne : a ≠ b) (pa : s(a,m) ∈ p.edges) (pb : s(b,m) ∈ p.edges)
    (qa : s(a,m) ∈ q.edges) (qb : s(b,m) ∈ q.edges)
    (km : keep m = true) (ka : keep a = true) (kb : keep b = true)
    (cr : ExactCut p m r) (cs : ExactCut q m s) :
    r.support.filter keep = s.support.filter keep :=
  filter_marker_parts hp hq same ne pa pb qa qb km ka kb cr.1 cr.2.1
    (fun e => (cr.2.2.2 e).mp) cs.1 cs.2.1 (fun e => (cs.2.2.2 e).mp)

/-- Full support variant when the cycles start at the same vertex. -/
theorem filter_marker_full [DecidableEq V] {p q : G.Walk u u}
    {r s : G.Walk a b} (hp : p.IsCycle) (hq : q.IsCycle)
    (same : p.support.filter keep = q.support.filter keep)
    (ne : a ≠ b) (pa : s(a,m) ∈ p.edges) (pb : s(b,m) ∈ p.edges)
    (qa : s(a,m) ∈ q.edges) (qb : s(b,m) ∈ q.edges)
    (km : keep m = true) (ka : keep a = true) (kb : keep b = true)
    (cr : ExactCut p m r) (cs : ExactCut q m s) :
    r.support.filter keep = s.support.filter keep :=
  filter_marker hp hq (filter_tail same) ne pa pb qa qb km ka kb cr cs

/-- Opening both compatible cycles at a marker produces compatible paths. -/
theorem open_filtered [DecidableEq V] {p : G.Walk u u} {q : G.Walk v v}
    (hp : p.IsCycle) (hq : q.IsCycle)
    (same : p.support.tail.filter keep = q.support.tail.filter keep)
    (ne : a ≠ b) (pa : s(a,m) ∈ p.edges) (pb : s(b,m) ∈ p.edges)
    (qa : s(a,m) ∈ q.edges) (qb : s(b,m) ∈ q.edges)
    (km : keep m = true) (ka : keep a = true) (kb : keep b = true) :
    ∃ r s : G.Walk a b, ExactCut p m r ∧ ExactCut q m s ∧
      r.support.filter keep = s.support.filter keep := by
  obtain ⟨r,cr⟩ := Search.Restore.cut_marker_exact hp ne pa pb
  obtain ⟨s,cs⟩ := Search.Restore.cut_marker_exact hq ne qa qb
  exact ⟨r,s,cr,cs,filter_marker hp hq same ne pa pb qa qb km ka kb cr cs⟩

end LargeTransversals.Upper.Clock

end

section

/-!
# Contract for a common first bracket in two replays
-/

namespace LargeTransversals.Upper.Clock

open SimpleGraph Search.Restore

variable {V : Type*} {G : SimpleGraph V} {s t a b : V}

/-- The selected endpoint `w` and filtered word do not depend on the
particular path replayed from a compatible state. -/
structure BracketResult (r : G.Walk s t) (x y z w : ℕ) (p : G.Walk a b)
    (m : V) (keep : V → Bool) (word : List V) (q : G.Walk a (r.getVert w)) : Prop where
  simple : q.IsPath
  filtered : q.support.filter keep = word
  terminal : s(b,m) ∈ q.edges
  pivot : s(m,r.getVert y) ∈ q.edges
  retained : ∀ e ∈ p.edges, (∀ i, Cross y w i → e ≠ edge r i) → e ∈ q.edges
  vertices : ∀ v ∈ q.support, v ∈ p.support ∨ v = m ∨
    ∃ i, x ≤ i ∧ i ≤ z ∧ r.getVert i = v
  length : p.length + 2 ≤ q.length + (z-x)
  sound : ∀ i, i ≤ r.length → i ≠ x → i ≠ y → i ≠ z →
    Sound r p i → Sound r q i
  keptSound : ∀ i, i ≤ r.length → i ≠ y → i ≠ w →
    Sound r p i → Sound r q i
  between : ∀ v ∈ q.support, v ∈ p.support ∨ v = m ∨
    ∃ i, Between y w i ∧ r.getVert i = v

/-- A single side and a single word work for all compatible paths. -/
def BracketStep (r : G.Walk s t) (x y z : ℕ) (p : G.Walk a b)
    (m : V) (keep : V → Bool) : Prop :=
  ∃ w, (w = x ∨ w = z) ∧ ∃ word : List V, ∀ p' : G.Walk a b, p'.IsPath →
    (Search.Restore.Intact r p' x z ∨ Absent r p' x z) → m ∉ p'.support →
    p'.support.filter keep = p.support.filter keep →
    ∃ q : G.Walk a (r.getVert w), BracketResult r x y z w p' m keep word q

end LargeTransversals.Upper.Clock

end
