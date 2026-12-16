module

public import LPTLCT.Upper.Physical.Lines
public import LPTLCT.Upper.Marks

@[expose] public section

noncomputable section

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

/-!
# A reference ear and a donor with receiving rows

The middle interval is recorded as an actual subpath, so one can replace
it while leaving the two outer parts intact. The set of available gates
also retains the full rows needed in the large circumference case.
-/

section Ear

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V}

structure Ear (G : SimpleGraph V) (D : Finset V) where
  u : V
  v : V
  x : V
  y : V
  hu : u ∈ D
  hv : v ∈ D
  ne : u ≠ v
  before : G.Walk u x
  interval : G.Walk x y
  after : G.Walk y v
  outside : Exterior D (before.append (interval.append after))
  clear : Disjoint interval.support.toFinset D

namespace Ear

variable (e : Ear G D)

abbrev p := e.before.append (e.interval.append e.after)
abbrev verts := e.p.support.toFinset
abbrev I := e.interval.support.toFinset

theorem simple : e.p.IsPath := e.outside.1

theorem interval_path : e.interval.IsPath := e.simple.of_append_right.of_append_left

theorem I_sub : e.I ⊆ e.verts := by
  rw [verts,p,vertices_append,vertices_append]
  exact subset_union_left.trans subset_union_right

theorem conn (c : ConnectedOn G D) : ConnectedOn G (D ∪ e.verts) :=
  c.union (walk_connectedOn e.p) (not_disjoint_iff.mpr
    ⟨e.u,e.hu,List.mem_toFinset.mpr e.p.start_mem_support⟩)

theorem in_block {J P : Finset V} (j : BlockOff G J P) (dj : D ⊆ J)
    (safe : Disjoint P e.verts) : e.verts ⊆ J :=
  j.contains_path (dj e.hu) (dj e.hv) e.simple safe.symm

theorem interval_in_block {J P : Finset V} (j : BlockOff G J P) (dj : D ⊆ J)
    (safe : Disjoint P e.verts) : e.I ⊆ J := e.I_sub.trans (e.in_block j dj safe)

/-- An exterior replacement of the interval yields another ear with the
same ends. -/
theorem replace {q : G.Walk e.x e.y} (out : Exterior e.verts q)
    (off : Disjoint q.support.toFinset D) :
    Exterior D (e.before.append (q.append e.after)) := by
  refine ⟨replace_path e.simple rfl out,?_⟩
  intro w hw hd
  have mem := List.mem_toFinset.mpr hw
  rw [vertices_append,vertices_append,mem_union,mem_union] at mem
  apply e.outside.2 _ _ hd
  rw [← List.mem_toFinset,vertices_append,vertices_append,mem_union,mem_union]
  exact mem.elim Or.inl (fun h => Or.inr (Or.inr
    (h.resolve_left (fun m => disjoint_left.mp off m hd))))

end Ear
end Ear

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-- A retained donor and a return row, together with an actual exterior
ear between distinct vertices of D. The interval I is the donor prefix
ending at the chosen return mark. -/
structure Donor (C : Class A) where
  clear : C.ClearStarts
  i : Fin m
  j : Fin m
  z : V
  hi : (i,z) ∈ C.entries
  hj : (j,z) ∈ C.entries
  ne : i ≠ j
  ear : Ear G D
  rows : Finset (Fin m)
  gates : Finset V
  W : Finset V
  rows_sub : rows ⊆ C.rows
  rows_ne : ∀ r ∈ rows, r ≠ i ∧ r ≠ j
  rows_off : ∀ r ∈ rows, Disjoint ((R.row r).C ∪ (R.row r).J) (D ∪ ear.verts)
  gates_sub : gates ⊆ C.gates
  gates_off : Disjoint gates (D ∪ ear.verts)
  dense : ∀ r ∈ rows, (C.terms r).card ≤ 4 * (C.terms r ∩ gates).card
  degree : ∀ y ∈ W, (C.parents y).card ≤ 4 * (C.parents y ∩ rows).card
  eligible : W ⊆ C.terms i
  available : W ⊆ gates
  many : (C.terms i).card ≤ 2 * W.card
  interval : ear.I ⊆ (R.row i).J
  marks : ∀ y ∈ W, ∀ hy : (i,y) ∈ C.entries, (C.path i y hy).x ∈ ear.I
  return_sub : (C.path i z hi).verts ⊆ ear.verts
  region : (R.row i).C ∩ (D ∪ ear.verts) ⊆ ear.I ∪ (C.path i z hi).verts
  cheap : L^5 * h F D ear.verts ≤ 4 * τ F + L^5 * (2*T)

namespace Donor

variable (d : Donor C)

abbrev H := D ∪ d.ear.verts
abbrev S₀ := (C.path d.i d.z d.hi).verts

theorem W_sub : d.W ⊆ C.gates := d.available.trans d.gates_sub

theorem W_off : Disjoint d.W d.H := d.gates_off.mono_left d.available

theorem entry (y : V) (hy : y ∈ d.W) : (d.i,y) ∈ C.entries :=
  Table.mem_terms.mp (d.eligible hy)

abbrev line (y : V) (hy : y ∈ d.W) := C.path d.i y (d.entry y hy)

theorem line_mark (y : V) (hy : y ∈ d.W) : (d.line y hy).x ∈ d.ear.I :=
  d.marks y hy _

theorem z_return : d.z ∈ d.S₀ := by
  have hz := (C.path d.i d.z d.hi).y_mem
  rwa [C.endpoint] at hz

theorem z_off : d.z ∉ d.W :=
  fun hz => disjoint_left.mp d.W_off hz (mem_union_right _ (d.return_sub d.z_return))

theorem line_free (y : V) (hy : y ∈ d.W) : Disjoint (d.line y hy).verts d.S₀ :=
  C.line_disjoint (d.entry y hy) d.hi (fun eq => d.z_off (eq ▸ hy))

theorem row_mem : d.i ∈ C.rows := Table.mem_rows.mpr ⟨d.z,d.hi⟩

theorem line_meets (y : V) (hy : y ∈ d.W) {v : V}
    (hv : v ∈ (d.line y hy).verts) (vh : v ∈ d.H) : v = (d.line y hy).x := by
  have vc : v ∈ (R.row d.i).C := (mem_union.mp (C.via _ _ (d.entry y hy) hv)).resolve_right
    (fun h => disjoint_left.mp d.W_off hy ((mem_singleton.mp h) ▸ vh))
  have vi := (mem_union.mp (d.region (mem_inter.mpr ⟨vc,vh⟩))).resolve_right
    (disjoint_left.mp (d.line_free y hy) hv)
  exact (d.line y hy).left _ (mem_inter.mpr
    ⟨(R.row d.i).own (mem_inter.mpr ⟨vc,d.interval vi⟩),vc⟩) (Link.mem_verts.mp hv)

end Donor

end LargeTransversals.Upper.Physical

end
