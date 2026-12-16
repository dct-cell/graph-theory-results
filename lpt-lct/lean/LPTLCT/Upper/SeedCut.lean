module

public import LPTLCT.Upper.Basic

@[expose] public section

/-!
# Three consecutive intervals on an expensive path

We split walks at edges, keeping the supports of the resulting pieces
disjoint for a simple path. Costs may be measured after any fixed deletion.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] {G : SimpleGraph V} {F : Set (Finset V)}
  {x y z u v : V} {m : ℕ} {S : Finset V}

theorem split_vertices (l : G.Walk x u) (e : G.Adj u v) (r : G.Walk v y) :
    (l.append (.cons e r)).support.toFinset = l.support.toFinset ∪ r.support.toFinset := by
  rw [Walk.support_append,Walk.support_cons,List.tail_cons,List.toFinset_append]

theorem split_disjoint {l : G.Walk x u} {e : G.Adj u v} {r : G.Walk v y}
    (hp : (l.append (.cons e r)).IsPath) :
    Disjoint l.support.toFinset r.support.toFinset := by
  have nd := hp.support_nodup
  rw [Walk.support_append,Walk.support_cons,List.tail_cons] at nd
  exact Finset.disjoint_left.mpr fun _ hl hr =>
    List.disjoint_left.mp (List.disjoint_of_nodup_append nd)
      (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hr)

theorem split_path {l : G.Walk x u} {e : G.Adj u v} {r : G.Walk v y}
    (hl : l.IsPath) (hr : r.IsPath) (dis : Disjoint l.support.toFinset r.support.toFinset) :
    (l.append (.cons e r)).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append]
  exact ⟨hl.support_nodup,hr.support_nodup,fun _ h _ h' eq =>
    disjoint_left.mp dis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr (eq.symm ▸ h'))⟩

variable [Fintype V]

/-- Cut off a suffix of prescribed cost, leaving the edge at the cut. -/
theorem cost_suffix (p : G.Walk x y) (hm : 1 ≤ m) (large : m < h F S p.support.toFinset) :
    ∃ (u v : V) (l : G.Walk x u) (r : G.Walk v y) (e : G.Adj u v),
      p = l.append (.cons e r) ∧ h F S r.support.toFinset = m := by
  induction p with
  | @nil x =>
    have low := h_le_card F S {x}
    rw [card_singleton] at low
    change m < h F S {x} at large
    omega
  | @cons x y z e p ih =>
    by_cases ht : m < h F S p.support.toFinset
    · obtain ⟨u,v,l,r,f,eq,hr⟩ := ih ht
      exact ⟨u,v,.cons e l,r,f,by rw [Walk.cons_append,← eq],hr⟩
    · refine ⟨x,y,.nil,p,e,rfl,?_⟩
      have step := h_insert_le F S p.support.toFinset x
      rw [Walk.support_cons,List.toFinset_cons] at large
      omega

/-- Cut off a prefix of prescribed cost. -/
theorem cost_prefix (p : G.Walk x y) (hm : 1 ≤ m) (large : m < h F S p.support.toFinset) :
    ∃ (u v : V) (l : G.Walk x u) (r : G.Walk v y) (e : G.Adj u v),
      p = l.append (.cons e r) ∧ h F S l.support.toFinset = m := by
  obtain ⟨u,v,l,r,e,eq,hr⟩ := cost_suffix (F := F) (S := S) p.reverse hm
    (by rwa [vertices_reverse])
  refine ⟨v,u,r.reverse,l.reverse,e.symm,?_,by rwa [vertices_reverse]⟩
  have eq' := congrArg Walk.reverse eq
  rw [Walk.reverse_reverse,Walk.reverse_append,Walk.reverse_cons,
    ← Walk.append_assoc,Walk.cons_nil_append] at eq'
  exact eq'

theorem trim_at_start (p : G.Walk x y) (hm : 1 ≤ m) (large : m ≤ h F S p.support.toFinset) :
    ∃ C ⊆ p.support.toFinset, x ∈ C ∧ ConnectedOn G C ∧ h F S C = m := by
  rcases large.eq_or_lt with eq | lt
  · exact ⟨_,Subset.rfl,List.mem_toFinset.mpr p.start_mem_support,walk_connectedOn p,eq.symm⟩
  obtain ⟨u,v,l,r,e,he,hl⟩ := cost_prefix p hm lt
  exact ⟨l.support.toFinset,by rw [he,split_vertices]; exact subset_union_left,
    List.mem_toFinset.mpr l.start_mem_support,walk_connectedOn l,hl⟩

theorem trim_at_end (p : G.Walk x y) (hm : 1 ≤ m) (large : m ≤ h F S p.support.toFinset) :
    ∃ C ⊆ p.support.toFinset, y ∈ C ∧ ConnectedOn G C ∧ h F S C = m := by
  simpa only [vertices_reverse] using trim_at_start (F := F) (S := S) p.reverse hm
    (by rwa [vertices_reverse])

/-- A middle path with connected sets attached at its ends. -/
structure SeedFrame (G : SimpleGraph V) (F : Set (Finset V)) (m : ℕ) where
  I : Finset V
  J : Finset V
  a : V
  b : V
  mid : G.Walk a b
  simple : mid.IsPath
  left : ConnectedOn G I
  right : ConnectedOn G J
  edgeL : ∃ u ∈ I, G.Adj u a
  edgeR : ∃ v ∈ J, G.Adj b v
  sepL : Disjoint I mid.support.toFinset
  sepR : Disjoint J mid.support.toFinset
  sep : Disjoint I J
  cost : h F ∅ mid.support.toFinset = m
  costL : h F mid.support.toFinset I = m
  costR : h F mid.support.toFinset J = m

theorem seed_frame {p : G.Walk x y} (hp : p.IsPath) (hm : 1 ≤ m)
    (large : 5*m ≤ h F ∅ p.support.toFinset) : Nonempty (SeedFrame G F m) := by
  obtain ⟨u,a,l,r,e,he,hl⟩ := cost_prefix (F := F) (S := ∅) p (m := 2*m) (by omega) (by omega)
  rw [he] at hp large
  rw [split_vertices] at large
  have hsub := h_union_le F ∅ l.support.toFinset r.support.toFinset
  have hr : r.IsPath := hp.of_append_right.of_cons
  obtain ⟨b,v,M,q,f,hf,hM⟩ := cost_prefix (F := F) (S := ∅) r hm (by omega)
  rw [hf] at hr hp hsub large
  rw [split_vertices] at hsub large
  have hsub' := h_union_le F ∅ M.support.toFinset q.support.toFinset
  have left := h_delete F ∅ M.support.toFinset l.support.toFinset
  have right := h_delete F ∅ M.support.toFinset q.support.toFinset
  rw [empty_union] at left right
  obtain ⟨I,si,hi,ci,ei⟩ := trim_at_end (F := F) (S := M.support.toFinset) l hm (by omega)
  obtain ⟨J,sj,hj,cj,ej⟩ := trim_at_start (F := F) (S := M.support.toFinset) q hm (by omega)
  have dl := split_disjoint hp
  rw [split_vertices,disjoint_union_right] at dl
  exact ⟨⟨I,J,a,b,M,hr.of_append_left,ci,cj,⟨u,hi,e⟩,⟨v,hj,f⟩,
    Disjoint.mono_left si dl.1,Disjoint.mono_left sj (split_disjoint hr).symm,
    Disjoint.mono si sj dl.2,hM,ei,ej⟩⟩

namespace SeedFrame

variable (d : SeedFrame G F m)

def M : Finset V := d.mid.support.toFinset

def Y : Finset V := d.M ∪ (d.I ∪ d.J)

theorem costM : h F ∅ d.M = m := d.cost

theorem costI : h F ∅ d.I ≤ 2*m := by
  have q := h_delete F ∅ d.M d.I
  rw [empty_union,d.costM,show h F d.M d.I = m from d.costL] at q
  omega

theorem costY : h F ∅ d.Y ≤ 3*m := by
  have q := h_split F ∅ d.M (d.I ∪ d.J)
  rw [empty_union,d.costM] at q
  have q' := h_union_le F d.M d.I d.J
  rw [show h F d.M d.I = m from d.costL,show h F d.M d.J = m from d.costR] at q'
  unfold Y
  omega

/-- From any point of I to any point of J there is a path traversing the
entire middle path and otherwise staying in the two side sets. -/
theorem through (hx : x ∈ d.I) (hy : y ∈ d.J) :
    ∃ p : G.Walk x y, p.IsPath ∧ d.M ⊆ p.support.toFinset ∧
      p.support.toFinset ⊆ d.Y ∧ 2 ≤ p.length := by
  obtain ⟨u,hu,e⟩ := d.edgeL
  obtain ⟨v,hv,f⟩ := d.edgeR
  obtain ⟨l,hl,sl⟩ := d.left.path hx hu
  obtain ⟨r,hr,sr⟩ := d.right.path hv hy
  have hm : (d.mid.append (.cons f r)).IsPath :=
    split_path d.simple hr (Disjoint.mono_right sr d.sepR.symm)
  have dis : Disjoint l.support.toFinset (d.mid.append (.cons f r)).support.toFinset := by
    rw [split_vertices]
    exact Disjoint.mono_left sl (disjoint_union_right.mpr
      ⟨d.sepL,Disjoint.mono_right sr d.sep⟩)
  refine ⟨_,split_path (e := e) hl hm dis,?_,?_,?_⟩
  · rw [split_vertices,split_vertices]
    exact subset_union_left.trans subset_union_right
  · rw [split_vertices,split_vertices]
    refine union_subset (sl.trans (subset_union_left.trans subset_union_right)) ?_
    exact union_subset subset_union_left (sr.trans (subset_union_right.trans subset_union_right))
  · rw [Walk.length_append,Walk.length_cons,Walk.length_append,Walk.length_cons]
    omega

end SeedFrame

end LargeTransversals.Upper
