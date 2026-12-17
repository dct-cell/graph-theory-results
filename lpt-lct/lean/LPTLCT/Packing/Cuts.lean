module

public import LPTLCT.Upper.Main
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

section

/-!
# Packing and covering fixed-end longest paths

A one-vertex separation allows the problem to be solved on its two sides in
sequence. The first side leaves uncovered only sets meeting the adhesion.
-/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V]

/-- Vertex sets of the two sides of a separation of order at most one. -/
structure Split (G : SimpleGraph V) (L R : Finset V) : Prop where
  full : ∀ x : V, x ∈ L ∨ x ∈ R
  small : (L ∩ R).card ≤ 1
  edge : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)

theorem Split.symm {G : SimpleGraph V} {L R : Finset V}
    (h : Split G L R) : Split G R L where
  full x := (h.full x).symm
  small := by rw [inter_comm]; exact h.small
  edge _ _ e := (h.edge e).symm

/-- Nonempty restrictions to a side. -/
def shore (F : Set (Finset V)) (L : Finset V) : Set (Finset V) :=
  {B | ∃ A ∈ F, (A ∩ L).Nonempty ∧ A ∩ L = B}

def Covers (F : Set (Finset V)) (T : Finset V) : Prop :=
  ∀ A ∈ F, ¬ Disjoint A T

/-- A collection of pairwise disjoint members. -/
structure Pack (F : Set (Finset V)) (P : Finset (Finset V)) : Prop where
  mem : ∀ A ∈ P, A ∈ F
  sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

/-- Intersecting subfamilies on u vertices cost at most a + b * (u - 1). -/
def Local (G : SimpleGraph V) (a b : ℝ) : Prop :=
  ∀ (U : Finset V) (F : Set (Finset V)), (∀ A ∈ F, A ⊆ U) →
    (∀ A ∈ F, Deficit G A 0) → Intersecting F →
    ∃ T : Finset V, Covers F T ∧ (T.card : ℝ) ≤ a + b * ((U.card - 1 : ℕ) : ℝ)

/-- A partial cover on U with a boundary D. Surviving members meet D and are
disjoint from the packing already charged for this cover. -/
structure Account (F : Set (Finset V)) (U D : Finset V) (a b : ℝ)
    (T : Finset V) (P : Finset (Finset V)) : Prop where
  pack : Pack F P
  away : ∀ A ∈ P, Disjoint A D
  boundary : ∀ A ∈ F, Disjoint A T → ¬ Disjoint A D
  fresh : ∀ A ∈ F, Disjoint A T → ∀ B ∈ P, Disjoint A B
  cost : (T.card : ℝ) ≤ a * P.card + b * ((U.card - 1 : ℕ) : ℝ)

end LargeTransversals.Upper.Packing

end

section

/-! # Applying the intersecting bound inside an induced graph -/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U A : Finset V} {a b : ℝ}

/-- A route in the induced graph can be compared in the ambient graph.
This preserves any allowed deficit, with the original ends in the path case. -/
theorem deficit_induce {σ : ℕ} (opt : Deficit G A σ) (sub : A ⊆ U) :
    Deficit (G.induce (U : Set V)) (A.subtype (· ∈ U)) σ := by
  let f := (SimpleGraph.Embedding.induce (G := G) (U : Set V)).toHom
  have inj : Function.Injective f := Subtype.val_injective
  rcases opt with ⟨x,y,p,hp,rfl,best⟩ | ⟨x,p,hp,rfl,best⟩
  · have inside : ∀ z ∈ p.support, z ∈ (U : Set V) :=
      fun _ hz => sub (List.mem_toFinset.mpr hz)
    let r := p.induce (U : Set V) inside
    have eq : r.map f = p := Walk.map_induce p inside
    refine Or.inl ⟨_,_,r,Walk.IsPath.of_map (f := f) (eq.symm ▸ hp),?_,?_⟩
    · ext z
      simp only [r, Walk.support_induce, List.mem_toFinset, List.mem_attachWith, mem_subtype]
    intro q hq
    have le := best (q.map f) (hq.map inj)
    rw [← Walk.length_map f q, ← Walk.length_map f r, eq]
    exact le
  · have inside : ∀ z ∈ p.support, z ∈ (U : Set V) :=
      fun _ hz => sub (List.mem_toFinset.mpr hz)
    let r := p.induce (U : Set V) inside
    have eq : r.map f = p := Walk.map_induce p inside
    refine Or.inr ⟨_,r,Walk.IsCycle.of_map (f := f) (eq.symm ▸ hp),?_,?_⟩
    · ext z
      simp only [r, Walk.support_induce, List.mem_toFinset, List.mem_attachWith, mem_subtype]
    intro z q hq
    have le := best z.val (q.map f) (hq.map inj)
    rw [← Walk.length_map f q, ← Walk.length_map f r, eq]
    exact le

/-- Use the small shore itself below the threshold, and otherwise apply
the power estimate to its own vertex type and lift the resulting cover. -/
theorem local_of_power {α : ℝ} {N : ℕ} (ha : (N:ℝ) ≤ a) (hb : 0 ≤ b)
    (big : ∀ {W : Type} [DecidableEq W] [Fintype W], N ≤ Fintype.card W →
      ∀ (H : SimpleGraph W) (E : Set (Finset W)), Intersecting E →
      (∀ A ∈ E, Deficit H A 0) → (τ E : ℝ) < (Fintype.card W:ℝ)^α)
    (bound : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^α ≤ a + b * ((t - 1 : ℕ) : ℝ)) : Local G a b := by
  intro U F sub opt inter
  by_cases hi : N ≤ U.card ∧ 1 ≤ U.card
  · let E : Set (Finset U) := Finset.subtype (· ∈ U) '' F
    have meet : Intersecting E := by
      rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩
      obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (inter _ ha _ hb)
      exact not_disjoint_iff.mpr ⟨⟨v,sub _ ha hv⟩,mem_subtype.mpr hv,mem_subtype.mpr hv'⟩
    have best : ∀ X ∈ E, Deficit (G.induce (U : Set V)) X 0 := by
      rintro _ ⟨A,hA,rfl⟩
      exact deficit_induce (opt _ hA) (sub _ hA)
    have est := big (W := ↥U) (by rw [Fintype.card_coe]; exact hi.1) _ E meet best
    rw [Fintype.card_coe] at est
    obtain ⟨S,hit,size,_⟩ := τ_minimum meet.empty_notMem
    refine ⟨S.image Subtype.val,?_,?_⟩
    · intro A hA
      obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp (hits_iff.mp hit _ ⟨A,hA,rfl⟩)
      exact not_disjoint_iff.mpr ⟨_,mem_subtype.mp hx,mem_image_of_mem _ hs⟩
    rw [card_image_of_injective _ Subtype.val_injective, size]
    exact est.le.trans (bound _ hi.2)
  · have small : U.card ≤ N := by omega
    refine ⟨U,?_,(Nat.cast_le.mpr small).trans (ha.trans (le_add_of_nonneg_right
      (mul_nonneg hb (Nat.cast_nonneg _))))⟩
    intro A hA
    obtain ⟨x,hx⟩ := (opt _ hA).nonempty
    exact not_disjoint_iff.mpr ⟨x,hx,sub _ hA hx⟩

end LargeTransversals.Upper.Packing

end

section

/-!
# Recovering disjoint members from their traces

A connected set meeting both sides must meet the adhesion. Consequently
two connected sets with disjoint nonempty traces on one side cannot
both extend to the opposite side when the adhesion has order at most one.
-/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {L R A B : Finset V}

/-- A trace avoiding the adhesion is the entire original member. -/
theorem Split.inside (s : Split G L R) (h : Deficit G A 0) (nz : (A ∩ L).Nonempty)
    (away : Disjoint (A ∩ L) (L ∩ R)) : A ∩ L = A ∧ Disjoint A R := by
  obtain ⟨x,hx⟩ := nz
  have avoid : Disjoint A (L ∩ R) := Finset.disjoint_left.mpr fun _ ha hlr =>
    Finset.disjoint_left.mp away (mem_inter.mpr ⟨ha,(mem_inter.mp hlr).1⟩) hlr
  have reach (y : V) (hy : y ∈ A) : y ∈ L ∧ y ∉ R := by
    obtain ⟨p,hp⟩ := h.connectedOn x (mem_inter.mp hx).1 y hy
    refine walk_propagate p (P := fun v => v ∈ L ∧ v ∉ R) ?_
      (Disjoint.mono_left hp avoid) ⟨(mem_inter.mp hx).2,?_⟩
    · intro u v edge hu hv
      have inL := ((s.edge edge).resolve_right (fun e => hu.2 e.1)).2
      exact ⟨inL,fun hr => hv (mem_inter.mpr ⟨inL,hr⟩)⟩
    exact fun hr => Finset.disjoint_left.mp away hx (mem_inter.mpr ⟨(mem_inter.mp hx).2,hr⟩)
  exact ⟨inter_eq_left.mpr (fun y hy => (reach y hy).1),
    Finset.disjoint_left.mpr (fun y hy => (reach y hy).2)⟩

/-- Disjoint nonempty traces lift to disjoint original members. -/
theorem Split.separated (s : Split G L R) (h : Deficit G A 0)
    (h' : Deficit G B 0) (na : (A ∩ L).Nonempty) (nb : (B ∩ L).Nonempty)
    (apart : Disjoint (A ∩ L) (B ∩ L)) : Disjoint A B := by
  by_cases ha : Disjoint (A ∩ L) (L ∩ R)
  · have eq := (s.inside h na ha).1
    exact Finset.disjoint_left.mpr fun x hx hy =>
      have hx' : x ∈ A ∩ L := eq.symm ▸ hx
      Finset.disjoint_left.mp apart hx' (mem_inter.mpr ⟨hy,(mem_inter.mp hx').2⟩)
  obtain ⟨x,hx,hs⟩ := not_disjoint_iff.mp ha
  have hb : Disjoint (B ∩ L) (L ∩ R) := by
    refine Finset.disjoint_left.mpr fun y hy hr => ?_
    have eq := card_le_one.mp s.small x hs y hr
    exact Finset.disjoint_left.mp apart hx (eq.symm ▸ hy)
  have eq := (s.inside h' nb hb).1
  exact Finset.disjoint_left.mpr fun y hy hx =>
    have hx' : y ∈ B ∩ L := eq.symm ▸ hx
    Finset.disjoint_left.mp apart (mem_inter.mpr ⟨hy,(mem_inter.mp hx').2⟩) hx'

end LargeTransversals.Upper.Packing

end

section

/-!
# Traces on a side of a separation of order at most one

A simple path with both ends on one side cannot leave that side.
Hence the part of an optimal track between its first and last visits
to the side is still optimal for its ends in the entire graph.
-/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {L R A : Finset V}
    {x y : V}

private theorem crosses (s : Split G L R) (p : G.Walk x y) (hx : x ∈ L) (hy : y ∉ L) :
    ∃ w ∈ p.support, w ∈ L ∩ R := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c e p ih =>
    by_cases hb : b ∈ L
    · obtain ⟨w,hw,mem⟩ := ih hb hy
      exact ⟨w,List.mem_cons_of_mem _ hw,mem⟩
    have right := (s.edge e).resolve_left (fun h => hb h.2)
    exact ⟨a,List.mem_cons_self,mem_inter.mpr ⟨hx,right.1⟩⟩

/-- A departure and a return would both have to visit the sole common vertex. -/
theorem Split.path_inside (s : Split G L R) {p : G.Walk x y} (hp : p.IsPath)
    (hx : x ∈ L) (hy : y ∈ L) : p.support.toFinset ⊆ L := by
  intro z hz
  obtain ⟨a,b,eq⟩ := p.mem_support_iff_exists_append.mp (List.mem_toFinset.mp hz)
  subst p
  by_contra out
  obtain ⟨u,hu,ul⟩ := crosses s a hx out
  obtain ⟨v,hv,vl⟩ := crosses s b.reverse hy out
  have same := card_le_one.mp s.small u ul v vl
  subst v
  rw [Walk.support_reverse,List.mem_reverse] at hv
  exact out ((join_unique hp hu hv) ▸ (mem_inter.mp ul).1)

private theorem first_visit (p : G.Walk x y) (L : Finset V)
    (nz : (p.support.toFinset ∩ L).Nonempty) :
    ∃ u ∈ L, ∃ (a : G.Walk x u) (b : G.Walk u y),
      p = a.append b ∧ ∀ z ∈ a.support, z ∈ L → z = u := by
  obtain ⟨w,hw⟩ := nz
  obtain ⟨inWalk,inL⟩ := mem_inter.mp hw
  obtain ⟨u,hu,mem,first⟩ := p.exists_mem_support_forall_mem_support_imp_eq L
    ⟨w,mem_filter.mpr ⟨inL,List.mem_toFinset.mp inWalk⟩⟩
  exact ⟨u,hu,_,_,(p.take_spec mem).symm,fun z hz hl => first z hl hz⟩

theorem Split.restrict (s : Split G L R) (h : Deficit G A 0) (nz : (A ∩ L).Nonempty) :
    Deficit G (A ∩ L) 0 := by
  obtain ⟨t⟩ := h.track
  rw [← t.verts] at nz
  obtain ⟨u,hu,a,p,eq,left⟩ := first_visit t.p L nz
  have hit : (p.reverse.support.toFinset ∩ L).Nonempty := by
    rw [vertices_reverse]
    exact ⟨u,mem_inter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support,hu⟩⟩
  obtain ⟨v,hv,c,b,eq',right⟩ := first_visit p.reverse L hit
  have back := congrArg Walk.reverse eq'
  rw [Walk.reverse_reverse, Walk.reverse_append] at back
  rw [back] at eq
  have hp := t.hp
  rw [eq] at hp
  have mid := hp.of_append_right.of_append_left
  have tail (z) (hz : z ∈ c.reverse.support) (hl : z ∈ L) : z = v :=
    right z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz) hl
  refine Or.inl ⟨u,v,b.reverse,mid,?_,?_⟩
  · rw [← t.verts,eq,vertices_append,vertices_append]
    apply Subset.antisymm
    · exact subset_inter (subset_trans subset_union_left subset_union_right)
        (s.path_inside mid hu hv)
    · intro z hz
      obtain ⟨mem,inL⟩ := mem_inter.mp hz
      rcases mem_union.mp mem with ha | rest
      · rw [left z (List.mem_toFinset.mp ha) inL]
        exact List.mem_toFinset.mpr b.reverse.start_mem_support
      rcases mem_union.mp rest with hb | hc
      · exact hb
      rw [tail z (List.mem_toFinset.mp hc) inL]
      exact List.mem_toFinset.mpr b.reverse.end_mem_support
  · intro q hq
    have inside := s.path_inside hq hu hv
    have qr := join_path hq hp.of_append_right.of_append_right
      (fun z hz hc => tail z hc (inside (List.mem_toFinset.mpr hz)))
    have whole : (a.append (q.append c.reverse)).IsPath := by
      apply join_path hp.of_append_left qr
      intro z hz hz'
      rcases (Walk.mem_support_append_iff _ _).mp hz' with hq' | hc
      · exact left z hz (inside (List.mem_toFinset.mpr hq'))
      exact join_unique hp hz (Walk.support_subset_support_append_right _ _ hc)
    have best := t.best _ whole
    rw [eq] at best
    simp only [Walk.length_append] at best
    omega

end LargeTransversals.Upper.Packing

end

section

/-!
# A one-vertex separation from disjoint optimal members

Choose two distinct sides in the graph with a small separator deleted.
Vertices outside the current support are assigned sides as well, so the
same ambient graph can be used in every recursive call.
-/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {U D L R A B S : Finset V}

/-- The side reachable from one surviving vertex of A avoids B. -/
private theorem split_from_separator (cut : Separator G A B S) (small : S.card ≤ 1)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (sub : A ⊆ U) (sub' : B ⊆ U) :
    ∃ L R, Split G L R ∧ (U ∩ L).card < U.card ∧ (U ∩ R).card < U.card := by
  classical
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card (show S.card < A.card by omega)
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card (show S.card < B.card by omega)
  let C := univ.filter fun z => ∃ p : G.Walk x z, Disjoint p.support.toFinset S
  have mem (z : V) : z ∈ C ↔ ∃ p : G.Walk x z, Disjoint p.support.toFinset S := by
    simp [C]
  have start : x ∈ C := (mem x).mpr ⟨.nil,by simpa using nx⟩
  have stop : y ∉ C := by
    intro cy
    obtain ⟨p,free⟩ := (mem y).mp cy
    obtain ⟨v,vs,vp⟩ := cut hx hy p
    exact Finset.disjoint_left.mp free (List.mem_toFinset.mpr vp) vs
  have step {u v} (uv : G.Adj u v) (hu : u ∈ C) : v ∈ C ∪ S := by
    by_cases vs : v ∈ S
    · exact mem_union_right _ vs
    obtain ⟨p,free⟩ := (mem u).mp hu
    have us := Finset.disjoint_left.mp free (List.mem_toFinset.mpr p.end_mem_support)
    refine mem_union_left _ ((mem v).mpr ⟨p.append uv.toWalk,?_⟩)
    rw [vertices_append]
    exact disjoint_union_left.mpr ⟨free,by simp [us,vs]⟩
  refine ⟨C ∪ S,Cᶜ,⟨?_,?_,?_⟩,?_,?_⟩
  · intro v
    by_cases h : v ∈ C
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inr (mem_compl.mpr h)
  · refine (card_le_card ?_).trans small
    intro v hv
    obtain ⟨h,no⟩ := mem_inter.mp hv
    exact (mem_union.mp h).resolve_left (mem_compl.mp no)
  · intro u v uv
    by_cases a : u ∈ C
    · exact Or.inl ⟨mem_union_left _ a,step uv a⟩
    by_cases b : v ∈ C
    · exact Or.inl ⟨step uv.symm b,mem_union_left _ b⟩
    exact Or.inr ⟨mem_compl.mpr a,mem_compl.mpr b⟩
  · refine card_lt_card ⟨inter_subset_left,fun h => ?_⟩
    exact (mem_union.mp (mem_inter.mp (h (sub' hy))).2).elim stop ny
  · refine card_lt_card ⟨inter_subset_left,fun h => ?_⟩
    exact mem_compl.mp (mem_inter.mp (h (sub hx))).2 start

/-- Two disjoint nontrivial members of deficit zero force a proper split.
Orient it so that the prescribed boundary belongs to the second side. -/
theorem split_of_disjoint (hA : Deficit G A 0) (hB : Deficit G B 0)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (sep : Disjoint A B)
    (sub : A ⊆ U) (sub' : B ⊆ U) (bd : D.card ≤ 1) :
    ∃ L R, Split G L R ∧ D ⊆ R ∧ (U ∩ L).card < U.card ∧ (U ∩ R).card < U.card := by
  rcases menger G A B 2 with links | ⟨S,small,cut⟩
  · obtain ⟨M⟩ := links
    have limit := hA.link_pair_bound hB sep (M.disjoint (by decide : (0 : Fin 2) ≠ 1))
    have := (M.link 0).length_pos sep
    omega
  obtain ⟨L,R,s,sl,sr⟩ := split_from_separator cut (by omega) ha hb sub sub'
  by_cases right : D ⊆ R
  · exact ⟨L,R,s,right,sl,sr⟩
  obtain ⟨x,hx,nx⟩ := not_subset.mp right
  have left := (s.full x).resolve_right nx
  exact ⟨R,L,s.symm,fun _ hy => (card_le_one_iff.mp bd hx hy) ▸ left,sr,sl⟩

end LargeTransversals.Upper.Packing

end

section

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [Fintype V]
  {F : Set (Finset V)} {P : Finset (Finset V)}

/-- The maximum size of a pairwise disjoint subfamily. -/
noncomputable def number (F : Set (Finset V)) : ℕ := by
  classical
  exact (univ.filter (Pack F)).sup card

theorem Pack.le (hp : Pack F P) : P.card ≤ number F := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_univ P,hp⟩)

theorem attained (F : Set (Finset V)) :
    ∃ P, Pack F P ∧ P.card = number F := by
  classical
  have hz : Pack F ∅ := ⟨by simp,by simp⟩
  obtain ⟨P,mem,t⟩ := exists_mem_eq_sup (univ.filter (Pack F))
    ⟨∅,mem_filter.mpr ⟨mem_univ _,hz⟩⟩ card
  exact ⟨P,(mem_filter.mp mem).2,t.symm⟩

theorem number_pos (h : F.Nonempty) : 0 < number F := by
  classical
  obtain ⟨A,hA⟩ := h
  have ok : Pack F {A} := by
    constructor
    · simpa using hA
    · simp
  have := ok.le
  simp only [card_singleton] at this
  omega

variable [DecidableEq V]

theorem number_le {G : SimpleGraph V} (h : ∀ A ∈ F, Deficit G A 0) :
    number F ≤ Fintype.card V := by
  classical
  obtain ⟨P,p,rfl'⟩ := attained F
  rw [← rfl']
  have hd : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb ne
    exact p.sep A ha B hb ne
  calc
    P.card = ∑ _A ∈ P, 1 := by simp
    _ ≤ ∑ A ∈ P, A.card := sum_le_sum fun A hA =>
      card_pos.mpr (h A (p.mem A hA)).nonempty
    _ = (P.biUnion id).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_univ _

omit [DecidableEq V] in
theorem number_le_one (i : Intersecting F) : number F ≤ 1 := by
  obtain ⟨P,p,h⟩ := attained F
  rw [← h]
  exact card_le_one.mpr fun A ha B hb =>
    by_contra fun ne => i A (p.mem _ ha) B (p.mem _ hb) (p.sep _ ha _ hb ne)

end LargeTransversals.Upper.Packing

end

section

/-! # Opening a longest cycle through a prescribed edge -/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

private theorem through_directed {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {x u v : V} {w : G.Walk x x} (cy : w.IsCycle) {a : G.Adj u v}
    (occurs : a.toWalk.IsSubwalk w)
    (best : ∀ y (q : G.Walk y y), q.IsCycle → s(u,v) ∈ q.edges → q.length ≤ w.length) :
    Deficit G w.support.toFinset 0 := by
  obtain ⟨l,r,e⟩ := occurs
  subst w
  have three := cy.three_le_length
  rw [← Walk.append_assoc] at cy
  have rot := cycle_swap cy
  rw [← Walk.append_assoc] at rot
  have path := rot.isPath_of_append_right (Walk.not_nil_of_ne a.ne)
  have len : (r.append l).length + 1 = ((l.append a.toWalk).append r).length := by
    simp only [Walk.length_append,a.length_toWalk]
    omega
  refine Or.inl ⟨v,u,r.append l,path,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · rw [vertices_append,vertices_append,vertices_append]
      exact union_subset subset_union_right (subset_union_left.trans subset_union_left)
    · rw [path_card path,len,cycle_card (by rwa [← Walk.append_assoc])]
  · intro q hq
    by_cases short : q.length < 2
    · omega
    have close : (q.append a.toWalk).IsCycle := by
      apply close_cycle hq (Walk.IsPath.of_adj a) (Or.inl (by omega))
      intro z _ hz
      rw [a.support_toWalk] at hz
      simpa [or_comm] using hz
    have size := best _ _ close
      (by rw [Walk.edges_append,a.edges_toWalk]; exact List.mem_append.mpr (Or.inr (by simp)))
    rw [Walk.length_append,a.length_toWalk] at size
    omega

/-- A cycle longest among those containing a specified edge becomes
a longest path for its two endpoints upon deletion of that edge. -/
theorem through_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {x : V}
    {w : G.Walk x x} {e : Sym2 V} (cy : w.IsCycle) (he : e ∈ w.edges)
    (best : ∀ y (q : G.Walk y y), q.IsCycle → e ∈ q.edges → q.length ≤ w.length) :
    Deficit G w.support.toFinset 0 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases (Walk.isSubwalk_toWalk_iff_mem_edges (w.adj_of_mem_edges he)).mpr he with h | h
    · exact through_directed cy h best
    · exact through_directed cy h (fun y q hq edge => best y q hq (by rwa [Sym2.eq_swap]))

end LargeTransversals.Upper.Packing

end
