module

public import LPTLCT.Packing.Copies

@[expose] public section

section

/-!
# Relabelling a finite set system

A bijection of the ground set transports transversal and packing numbers.
The transversal argument includes families containing the empty set, for
which the sentinel depends on the cardinality of the ground set.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V W : Type} [Fintype V] [Fintype W]
  {F : Set (Finset V)} {E : Set (Finset W)}

/-- A packing pushes forward under any injection carrying members to members. -/
theorem number_map_le (f : V ↪ W) (mem : ∀ X ∈ F, X.map f ∈ E) :
    number F ≤ number E := by
  obtain ⟨P,hp,size⟩ := attained F
  let g : Finset V ↪ Finset W := ⟨map f,map_injective f⟩
  have pack : Pack E (P.map g) := by
    constructor
    · intro X hx
      obtain ⟨S,hs,rfl⟩ := mem_map.mp hx
      exact mem S (hp.mem S hs)
    · intro X hx Y hy ne
      obtain ⟨S,hs,rfl⟩ := mem_map.mp hx
      obtain ⟨T,ht,rfl⟩ := mem_map.mp hy
      exact (disjoint_map f).mpr (hp.sep S hs T ht fun eq => ne (congrArg g eq))
  exact size.symm.le.trans ((card_map g).symm.le.trans pack.le)

theorem number_image (e : V ≃ W)
    (forward : ∀ X ∈ F, X.map e.toEmbedding ∈ E)
    (back : ∀ Y ∈ E, Y.map e.symm.toEmbedding ∈ F) :
    number F = number E :=
  le_antisymm (number_map_le e.toEmbedding forward) (number_map_le e.symm.toEmbedding back)

variable [DecidableEq V] [DecidableEq W]

/-- Pull a transversal back through a relabelling. -/
theorem τ_map_le (e : V ≃ W) (mem : ∀ X ∈ F, X.map e.toEmbedding ∈ E) :
    τ F ≤ τ E := by
  rcases τ_spec E with z | ⟨S,hS,size⟩
  · rw [z,← Fintype.card_congr e]
    exact τ_le_sentinel F
  rw [← size,← card_map (s := S) e.symm.toEmbedding]
  apply τ_le
  apply hits_iff.mpr
  intro X hx
  obtain ⟨y,hy,ys⟩ := not_disjoint_iff.mp (hits_iff.mp hS _ (mem X hx))
  obtain ⟨x,hx',rfl⟩ := mem_map.mp hy
  exact not_disjoint_iff.mpr ⟨x,hx',mem_map.mpr ⟨_,ys,e.symm_apply_apply _⟩⟩

theorem τ_image (e : V ≃ W)
    (forward : ∀ X ∈ F, X.map e.toEmbedding ∈ E)
    (back : ∀ Y ∈ E, Y.map e.symm.toEmbedding ∈ F) :
    τ F = τ E :=
  le_antisymm (τ_map_le e forward) (τ_map_le e.symm back)

end LargeTransversals.Upper.Packing.Star

end

section

/-!
# Transporting the graph parameters

Map a path or cycle and compare it with the inverse image of an arbitrary
competitor. Thus both families of maximum supports are carried to the
corresponding families after relabelling the graph.
-/

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}

omit [DecidableEq V] [DecidableEq W] in
/-- Transfer of a maximum support when the feasible routes can be
transported in both directions. -/
private theorem map_best {P : Route V → Prop} {Q : Route W → Prop}
    (e : V ≃ W)
    (go : ∀ X, P X → ∃ Y, Q Y ∧ X.verts.map e.toEmbedding = Y.verts)
    (back : ∀ Y, Q Y → ∃ X, P X ∧ Y.verts.map e.symm.toEmbedding = X.verts)
    (S : Finset V) (h : S ∈ Route.family Route.verts P) :
    S.map e.toEmbedding ∈ Route.family Route.verts Q := by
  obtain ⟨X,⟨p,best⟩,rfl⟩ := h
  obtain ⟨Y,q,eq⟩ := go X p
  refine ⟨Y,⟨q,?_⟩,eq⟩
  intro B hb
  obtain ⟨A,ha,remap⟩ := back B hb
  have bound := best A ha
  unfold Route.order at bound ⊢
  rw [← remap,card_map] at bound
  rw [← eq,card_map]
  exact bound

private theorem iso_support (f : G ≃g H) {x y : V} (p : G.Walk x y) :
    (Route.read p).verts.map f.toEquiv.toEmbedding = (Route.read (p.map f.toHom)).verts := by
  ext a
  simp only [Route.read,Walk.support_map,mem_map,List.mem_toFinset,List.mem_map]
  rfl

theorem map_path (f : G ≃g H) (X : Route V) (h : Route.Path G X) :
    ∃ Y, Route.Path H Y ∧ X.verts.map f.toEquiv.toEmbedding = Y.verts := by
  obtain ⟨x,y,p,hp,rfl⟩ := h
  exact ⟨_,⟨_,_,p.map f.toHom,hp.map f.injective,rfl⟩,iso_support f p⟩

theorem map_cycle (f : G ≃g H) (X : Route V) (h : Route.Cycle G X) :
    ∃ Y, Route.Cycle H Y ∧ X.verts.map f.toEquiv.toEmbedding = Y.verts := by
  obtain ⟨x,p,hp,rfl⟩ := h
  exact ⟨_,⟨_,p.map f.toHom,hp.map f.injective,rfl⟩,iso_support f p⟩

theorem map_longPaths (f : G ≃g H) (S : Finset V) (h : S ∈ LongPaths G) :
    S.map f.toEquiv.toEmbedding ∈ LongPaths H :=
  map_best f.toEquiv (map_path f) (map_path f.symm) S h

theorem map_longCycles (f : G ≃g H) (S : Finset V) (h : S ∈ LongCycles G) :
    S.map f.toEquiv.toEmbedding ∈ LongCycles H :=
  map_best f.toEquiv (map_cycle f) (map_cycle f.symm) S h

theorem map_both (f : G ≃g H) (S : Finset V) (h : S ∈ both G) :
    S.map f.toEquiv.toEmbedding ∈ both H :=
  h.imp (map_longPaths f S) (map_longCycles f S)

variable [Fintype V] [Fintype W]

/-- All parameters used by the connected examples with prescribed
packing number are invariant under an isomorphism of the ground graphs. -/
theorem iso (f : G ≃g H) :
    (G.Connected → H.Connected) ∧ (G.IsBipartite → H.IsBipartite) ∧ G.girth = H.girth ∧
    lpt G = lpt H ∧ lct G = lct H ∧ joint G = joint H ∧
    number (LongCycles G) = number (LongCycles H) ∧ number (both G) = number (both H) :=
  ⟨f.connected_iff.mp,Colorable.of_hom f.symm.toHom,f.girth_eq,
    τ_image f.toEquiv (map_longPaths f) (map_longPaths f.symm),
    τ_image f.toEquiv (map_longCycles f) (map_longCycles f.symm),
    τ_image f.toEquiv (map_both f) (map_both f.symm),
    number_image f.toEquiv (map_longCycles f) (map_longCycles f.symm),
    number_image f.toEquiv (map_both f) (map_both f.symm)⟩

end LargeTransversals.Upper.Packing.Star

end
