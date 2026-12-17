module

public import LPTLCT.Upper.Parallel.Panels

@[expose] public section

section

noncomputable section

/-!
# A fixed-width parent step

This version of a single stage of the inheritance argument uses a
constant set of actual parent columns. Only the number of potential
coordinates is compared with the earlier, larger footprint allowance.
No lower bound from that allowance is imposed on the available options.
-/

namespace LargeTransversals.Upper.Poly.Solo
open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}

/-- One group's parent choices in a layer, together with their physical
histories. The eligibility and ordering of the six chosen slots will be
checked at the time of insertion. -/
structure Way (t : Track G P σ) (D : Finset V) (M d cap : ℕ) (A B : Frame t) where
  forward : Bool
  pool : Finset ℕ
  options : Fin (slotCount M) → ℕ → Finset ℕ
  band : ℕ → Band
  area : ℕ → Finset V
  sampled : pool ⊆ A.roots
  supplies : ∀ j y, y ∈ B.roots → options j y ⊆ pool
  few_slots : slotCount M ≤ width M
  number : ∀ j y, y ∈ B.roots → (options j y).card ≤ choices M
  apart : ∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → d ≤ 2 * Nat.dist p q
  root : ∀ p ∈ pool, (band p).root = p
  aligned : ∀ p ∈ pool, (band p).Directed forward
  length : ∀ p ∈ pool, (band p).hi ≤ t.p.length
  narrow : ∀ p ∈ pool, 50 * ((band p).hi - (band p).lo) ≤ d
  short : ∀ p ∈ pool, (band p).hi - (band p).lo ≤ cap
  held : ∀ p ∈ pool, (band p).span t ⊆ area p
  links : ∀ p ∈ pool, A.tail p ⊆ area p
  away : ∀ p ∈ pool, Disjoint (area p) (A.reserve ∪ D)
  separate : ∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → Disjoint (area p) (area q)
  inheritReserve : A.reserve ⊆ B.reserve
  inheritAnchors : A.anchors ⊆ B.anchors
  enlarge : ∀ p ∈ pool, area p ⊆ B.reserve
  fixed : ∀ p ∈ pool, band p ∈ B.anchors
  history : ∀ j y, y ∈ B.roots → ∀ p ∈ options j y,
    ∃ W, Registered t (band p) (area p \ A.tail p) y cap W

namespace Way
variable (S : Way t D M d cap A B)

theorem in_area {p x : ℕ} (hp : p ∈ S.pool) (hx : x ∈ (S.band p).points) :
    t.p.getVert x ∈ S.area p := by
  apply S.held p hp
  exact t.mem_span.mpr ⟨x,(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,rfl⟩

theorem disjoint {p q : ℕ} (hp : p ∈ S.pool) (hq : q ∈ S.pool) (lt : p < q) :
    (S.band p).hi < (S.band q).lo := by
  have a := S.apart p hp q hq lt.ne
  rw [Nat.dist_eq_sub_of_le lt.le] at a
  have b := (S.band p).bounds
  have c := (S.band q).bounds
  rw [S.root p hp] at b
  rw [S.root q hq] at c
  have e := S.narrow p hp
  have f := S.narrow q hq
  omega

end Way

variable {S : Way t D M d cap A B} {pos : Fin r → ℕ}

/-- One parent, indexed in the order of the actual detours, for each
of the exposed ends. -/
structure Picked (S : Way t D M d cap A B) (pos : Fin r → ℕ) (E : Finset V) where
  parent : Fin r → ℕ
  child : Equiv.Perm (Fin r)
  eligible : ∀ i, ∃ j, parent i ∈ S.options j (pos (child i))
  order : StrictMono (fun i => A.rank (parent i))
  clear : ∀ i, Disjoint (S.area (parent i)) E

namespace Picked

variable (U : Picked S pos E)

theorem distinct : Function.Injective U.parent :=
  fun _ _ e => U.order.injective (congrArg _ e)

theorem mem (roots : ∀ i, pos i ∈ B.roots) (i : Fin r) :
    U.parent i ∈ S.pool := by
  obtain ⟨j,hj⟩ := U.eligible i
  exact S.supplies j _ (roots _) hj

def newCut (base : ℕ) (i : Fin r) : Cut :=
  (S.band (U.parent i)).gap S.forward (dLetter (base + r) i) (supply base (U.child i))

/-- The constructed output, retaining a count-preserving decomposition
into the old cuts with renamed ports and the new parent gaps. -/
structure LaysOut (base : ℕ) (cs ds : List Cut) : Prop where
  layout : Splice.Layout t.p.length ds
  cuts : ds.Perm (cs.map (unpair pos base) ++ List.ofFn (U.newCut base))
  spare : ∀ i, ∀ c ∈ cs, c.hi < (S.band (U.parent i)).lo ∨ (S.band (U.parent i)).hi < c.lo

end Picked

end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

/-!
# Inserting the chosen parent cuts at physical coordinates
-/

namespace LargeTransversals.Upper.Poly.Solo

open Finset Search Inherit Splice

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Way t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut}

namespace Picked

private theorem add_order {l m u : List Cut}
    (old : (l ++ u).Pairwise (fun c d => c.hi < d.lo))
    (fresh : m.Pairwise (fun c d => c.hi < d.lo))
    (first : ∀ c ∈ l, ∀ d ∈ m, c.hi < d.lo)
    (last : ∀ c ∈ m, ∀ d ∈ u, c.hi < d.lo) :
    (l ++ m ++ u).Pairwise (fun c d => c.hi < d.lo) := by
  obtain ⟨hl,hu,across⟩ := List.pairwise_append.mp old
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hl,fresh,first⟩,hu,?_⟩
  intro c hc
  exact (List.mem_append.mp hc).elim (across c) (last c)

variable (U : Picked S pos E)

theorem extent (roots : ∀ i, pos i ∈ B.roots) (base : ℕ) (i : Fin r) :
    let c := U.newCut base i
    (S.band (U.parent i)).lo ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ (S.band (U.parent i)).hi :=
  (S.aligned _ (U.mem roots i)).gap _ _

theorem new_order (roots : ∀ i, pos i ∈ B.roots) (base : ℕ) (i j : Fin r)
    (lt : U.parent i < U.parent j) : (U.newCut base i).hi < (U.newCut base j).lo :=
  lt_of_le_of_lt (U.extent roots base i).2.2
    ((S.disjoint (U.mem roots i) (U.mem roots j) lt).trans_le (U.extent roots base j).1)

/-- The tentative assignment has already been checked in the formal word.
This lemma transfers it to the ordered physical cuts, even for a backward
parent generation. -/
theorem place (roots : ∀ i, pos i ∈ B.roots) (layout : Splice.Layout t.p.length cs)
    (left right : List Cut) (split : cs = left ++ right)
    (ρ : Equiv.Perm (Fin r))
    (ord : ∀ i j, i < j → if S.forward then U.parent (ρ i) < U.parent (ρ j)
      else U.parent (ρ j) < U.parent (ρ i))
    (low : ∀ c ∈ left, ∀ i, c.hi < (S.band (U.parent i)).lo)
    (high : ∀ c ∈ right, ∀ i, (S.band (U.parent i)).hi < c.lo)
    (one : Circuit (reading S.forward (cutWord (right.map (unpair pos base)) ++
      cutWord (left.map (unpair pos base))) ++
      Subst.insertions (supply base) (dLetter (base+r)) (ρ.trans U.child) ρ)) :
    ∃ ds, U.LaysOut base cs ds := by
  let h := left.map (unpair pos base)
  let f := right.map (unpair pos base)
  let m := inOrder S.forward (List.ofFn (U.newCut base ∘ ρ))
  have mp : m.Perm (List.ofFn (U.newCut base)) :=
    (perm_inOrder _ _).trans (ρ.ofFn_comp_perm _)
  have same : (cs.map (unpair pos base)) = h ++ f := by
    rw [split,List.map_append]
  have perm : (h ++ m ++ f).Perm (cs.map (unpair pos base) ++ List.ofFn (U.newCut base)) := by
    rw [same,List.append_assoc,List.append_assoc]
    exact (List.Perm.refl h).append (List.perm_append_comm.trans ((List.Perm.refl f).append mp))
  refine ⟨h ++ m ++ f,⟨?_,?_,?_,?_⟩,perm,?_⟩
  · intro empty
    have e := perm.length_eq
    rewrite [empty,List.length_append,List.length_map,List.length_nil] at e
    exact layout.nonempty (List.eq_nil_of_length_eq_zero (by omega))
  · intro c hc
    rcases List.mem_append.mp (perm.mem_iff.mp hc) with orig | earlier
    · exact (unpair_geometry layout.geometry pos base).valid c orig
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp earlier
    have e := U.extent roots base i
    exact ⟨e.2.1,e.2.2.trans (S.length _ (U.mem roots i))⟩
  · have old := (unpair_geometry layout.geometry pos base).ordered
    rw [same] at old
    apply add_order old
    · apply pairwise_inOrder
      intro i j hij
      specialize ord i j hij
      split
      · rename_i hfw
        rw [ite_eq_left hfw] at ord
        exact U.new_order roots _ _ _ ord
      · rename_i hfw
        rw [ite_eq_right hfw] at ord
        exact U.new_order roots _ _ _ ord
    · intro c hc k hk
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (mp.mem_iff.mp hk)
      exact (low _ he i).trans_le (U.extent roots base i).1
    · intro k hk c hc
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (mp.mem_iff.mp hk)
      exact lt_of_le_of_lt (U.extent roots base i).2.2 (high _ he i)
  · rw [cutWord_append,cutWord_append]
    have hw : cutWord m =
        reading S.forward (Subst.insertions (supply base) (dLetter (base+r)) (ρ.trans U.child) ρ) :=
      cutWord_inOrder S.forward (fun i => S.band (U.parent (ρ i)))
        (supply base) (dLetter (base+r)) (ρ.trans U.child) ρ
    rw [hw]
    exact reading_close one
  · intro i c hc
    rw [split,List.mem_append] at hc
    exact hc.imp (fun h => low _ h i) (fun h => high _ h i)

namespace LaysOut

variable {U : Picked S pos E}

theorem mem (L : U.LaysOut base cs ds) {c : Cut} :
    c ∈ ds ↔ (∃ a ∈ cs, unpair pos base a = c) ∨ ∃ i, U.newCut base i = c := by
  rw [L.cuts.mem_iff,List.mem_append,List.mem_map,List.mem_ofFn]

theorem length (L : U.LaysOut base cs ds) : ds.length = cs.length + r := by
  simpa only [List.length_append,List.length_map,List.length_ofFn] using L.cuts.length_eq

theorem narrow (L : U.LaysOut base cs ds) (roots : ∀ i, pos i ∈ B.roots)
    (small : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d) :
    ∀ c ∈ ds, 50 * (c.hi-c.lo) ≤ d := by
  intro c hc
  rcases L.mem.mp hc with ⟨a,ha,rfl⟩ | ⟨i,rfl⟩
  · exact small a ha
  · have e := U.extent roots base i
    have w := S.narrow _ (U.mem roots i)
    omega

theorem loss (L : U.LaysOut base cs ds) (roots : ∀ i, pos i ∈ B.roots) :
    Splice.loss ds ≤ Splice.loss cs + r * cap := by
  let gap (c : Cut) := c.hi-c.lo
  let fresh := List.ofFn (U.newCut base)
  have cost := L.cuts.map gap
  rw [List.map_append,List.map_map] at cost
  have bound : ∀ x ∈ fresh.map gap, x ≤ cap := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    have e := U.extent roots base i
    have small := S.short _ (U.mem roots i)
    unfold gap
    omega
  change (ds.map gap).sum ≤ _
  rw [cost.sum_eq,List.sum_append]
  have small := List.sum_le_length_nsmul _ cap bound
  rw [List.length_map,show fresh.length = r from List.length_ofFn] at small
  exact Nat.add_le_add_left small _

end LaysOut
end Picked

end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

/-!
# Exact ports in a substituted circuit

Opening an old pair introduces a fresh letter for each of its incidence
positions. Adding its parent cut supplies precisely the other end of
that letter. Only the new, higher numbered block of letters is paired
provisionally again.
-/

namespace LargeTransversals.Upper.Poly.Solo.Picked

open Finset Search Inherit Splice

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Way t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Picked S pos E}

namespace LaysOut

variable (L : U.LaysOut base cs ds)
include L

theorem port_decomposition (roots : ∀ i, pos i ∈ B.roots) (h : Exposed cs pos base)
    (a u : ℕ) :
    port ds a u ↔
      ((a < base ∧ port cs a u) ∨ ∃ i, a = supply base i ∧ u = pos i) ∨
        ∃ i, (a = dLetter (base+r) i ∧ u = U.parent i) ∨
          (a = supply base (U.child i) ∧ u = (S.band (U.parent i)).port) := by
  rw [← port_opening h]
  have side (i : Fin r) :
      let c := U.newCut base i
      ((a = c.fst ∧ u = c.lo) ∨ (a = c.snd ∧ u = c.hi)) ↔
        (a = dLetter (base+r) i ∧ u = U.parent i) ∨
          (a = supply base (U.child i) ∧ u = (S.band (U.parent i)).port) := by
    have e := Band.endpoints (fw:=S.forward) (b:=S.band (U.parent i))
      (a:=dLetter (base+r) i) (e:=supply base (U.child i)) (x:=a) (u:=u)
    rw [S.root _ (U.mem roots i)] at e
    exact e
  constructor
  · rintro ⟨c,hc,he⟩
    rcases List.mem_append.mp (L.cuts.mem_iff.mp hc) with orig | pc
    · exact Or.inl ⟨c,orig,he⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp pc
    exact Or.inr ⟨i,(side i).mp he⟩
  · rintro (⟨c,hc,he⟩ | ⟨i,hi⟩)
    · exact ⟨c,L.cuts.mem_iff.mpr (List.mem_append_left _ hc),he⟩
    · exact ⟨_,L.mem.mpr (Or.inr ⟨i,rfl⟩),(side i).mpr hi⟩

theorem exposed (roots : ∀ i, pos i ∈ B.roots) (h : Exposed cs pos base) :
    Exposed ds U.parent (base+r) := by
  refine ⟨U.distinct,?_⟩
  intro a u hg
  rw [L.port_decomposition roots h]
  refine ⟨?_, fun ⟨i,ha,hu⟩ => Or.inr ⟨i,Or.inl ⟨ha,hu⟩⟩⟩
  rintro ((⟨lt,_⟩ | ⟨i,rfl,_⟩) | ⟨i,hp | ⟨rfl,_⟩⟩)
  · omega
  · exact (not_lt.mpr hg (supply_lt _ _)).elim
  · exact ⟨i,hp⟩
  · exact (not_lt.mpr hg (supply_lt _ _)).elim

theorem original (roots : ∀ i, pos i ∈ B.roots) (h : Exposed cs pos base)
    {a : ℕ} (lt : a < base) (u : ℕ) : port ds a u ↔ port cs a u := by
  rw [L.port_decomposition roots h]
  refine ⟨?_,fun p => Or.inl (Or.inl ⟨lt,p⟩)⟩
  rintro ((⟨_,p⟩ | ⟨i,rfl,_⟩) | ⟨i,⟨rfl,_⟩ | ⟨rfl,_⟩⟩)
  · exact p
  · exact (not_lt.mpr (supply_bound _ _) lt).elim
  · exact (not_lt.mpr ((Nat.le_add_right _ _).trans (d_bound _ _)) lt).elim
  · exact (not_lt.mpr (supply_bound _ _) lt).elim

theorem cable (roots : ∀ i, pos i ∈ B.roots) (h : Exposed cs pos base) (i : Fin r) :
    port ds (supply base (U.child i)) (pos (U.child i)) ∧
    port ds (supply base (U.child i)) (S.band (U.parent i)).port := by
  rw [L.port_decomposition roots h,L.port_decomposition roots h]
  exact ⟨Or.inl (Or.inr ⟨_,rfl,rfl⟩),Or.inr ⟨i,Or.inr ⟨rfl,rfl⟩⟩⟩

theorem keep_of {i : ℕ} (old : keep cs i)
    (fresh : ∀ j, ¬ Restore.Cross (S.band (U.parent j)).root (S.band (U.parent j)).port i) :
    keep ds i := by
  intro c hc
  rcases L.mem.mp hc with ⟨a,ha,rfl⟩ | ⟨j,rfl⟩
  · exact old a ha
  have dis := fresh j
  unfold Restore.Cross at dis
  unfold newCut
  cases S.forward <;> simp [Band.gap] <;> omega

theorem keep_ends {i : ℕ} (old : ∀ c ∈ cs, i ≠ c.lo ∧ i ≠ c.hi)
    (fresh : ∀ j, i ≠ (S.band (U.parent j)).root ∧ i ≠ (S.band (U.parent j)).port) :
    ∀ c ∈ ds, i ≠ c.lo ∧ i ≠ c.hi := by
  intro c hc
  rcases L.mem.mp hc with ⟨a,ha,rfl⟩ | ⟨j,rfl⟩
  · exact old a ha
  · have h := fresh j
    unfold newCut
    cases S.forward <;> simp [Band.gap,h]

end LaysOut

end LargeTransversals.Upper.Poly.Solo.Picked

end

end

section

noncomputable section

/-!
# Inductive bounds for inserting a generation

The total number of remaining substitutions is included in the cut count.
Exceptional sites stay fixed. All newly inserted ends are outside the
next older reservation. The set of coordinates for a label comprises the
bands and older footprints of its fixed parent options.
-/

namespace LargeTransversals.Upper.Poly.Solo

open Finset Search Inherit Splice

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base j : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Way t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Picked S pos E}

theorem Way.region_sub (S : Way t D M d cap A B) (E : Finset V) :
    region A E ⊆ region B E := sdiff_subset_sdiff S.inheritReserve (Subset.refl _)

def Way.allSites (S : Way t D M d cap A B) (T : ℕ → Finset ℕ)
    (x : ℕ) : Finset ℕ :=
  univ.biUnion fun k => (S.options k x).biUnion fun p => (S.band p).cuts ∪ T p

theorem Way.allSites_bound (S : Way t D M d cap A B) {T : ℕ → Finset ℕ}
    (h : ∀ x ∈ A.roots, (T x).card ≤ footprintBound M j) (x : ℕ) (hx : x ∈ B.roots) :
    (S.allSites T x).card ≤ footprintBound M (j+1) := by
  unfold allSites
  rw [footprintBound]
  refine (card_biUnion_le_card_mul _ _ (choices M * (3 + footprintBound M j)) ?_).trans ?_
  · intro k _
    refine (card_biUnion_le_card_mul _ _ (3 + footprintBound M j) ?_).trans ?_
    · intro p hp
      exact (card_union_le _ _).trans (Nat.add_le_add (S.band p).cuts_le
        (h _ (S.sampled (S.supplies k x hx hp))))
    · exact Nat.mul_le_mul_right _ (S.number k x hx)
  · rw [card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ S.few_slots

namespace Picked

variable (U : Picked S pos E)

/-- Only bands actually chosen in this generation. -/
def bands := univ.image fun i => S.band (U.parent i)

theorem mem_bands {b : Band} : b ∈ U.bands ↔ ∃ i, S.band (U.parent i) = b := by
  simp only [bands,mem_image,mem_univ,true_and]

theorem bands_le : U.bands.card ≤ r := by
  exact card_image_le.trans (by rw [card_univ,Fintype.card_fin])

theorem bounded (roots : ∀ i, pos i ∈ B.roots) (i : Fin r) :
    S.area (U.parent i) ⊆ region B E := by
  intro x hx
  exact mem_sdiff.mpr ⟨S.enlarge _ (U.mem roots i) hx,disjoint_left.mp (U.clear i) hx⟩

theorem record (roots : ∀ i, pos i ∈ B.roots) (i : Fin r) :
    ∃ W, Registered t (S.band (U.parent i)) (S.area (U.parent i) \ A.tail (U.parent i))
      (pos (U.child i)) cap W := by
  obtain ⟨k,hk⟩ := U.eligible i
  exact S.history k _ (roots _) _ hk

theorem footprint (T : ℕ → Finset ℕ) (i : Fin r) :
    (S.band (U.parent i)).cuts ∪ T (U.parent i) ⊆ sitesFor (S.allSites T) pos := by
  obtain ⟨k,hk⟩ := U.eligible i
  intro x hx
  exact mem_biUnion.mpr ⟨U.child i,mem_univ _,mem_biUnion.mpr
    ⟨k,mem_univ _,mem_biUnion.mpr ⟨U.parent i,hk,hx⟩⟩⟩

theorem select {T : ℕ → Finset ℕ} {older : Finset Band}
    (roots : ∀ i, pos i ∈ B.roots)
    (old : Selected t A E (sitesFor T U.parent) older) :
    Selected t B E (sitesFor (S.allSites T) pos) (U.bands ∪ older) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b hb
    rcases mem_union.mp hb with new | prior
    · obtain ⟨i,rfl⟩ := U.mem_bands.mp new
      exact S.fixed _ (U.mem roots i)
    · exact S.inheritAnchors (old.sub prior)
  · intro b hb
    rcases mem_union.mp hb with new | prior
    · obtain ⟨i,rfl⟩ := U.mem_bands.mp new
      exact S.length _ (U.mem roots i)
    · exact old.bound _ prior
  · intro b hb x hx
    rcases mem_union.mp hb with new | prior
    · obtain ⟨i,rfl⟩ := U.mem_bands.mp new
      exact U.footprint T i (mem_union_left _ hx)
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp (old.coordinates _ prior hx)
      exact U.footprint T i (mem_union_right _ hi)
  · intro b hb
    rcases mem_union.mp hb with new | prior
    · obtain ⟨i,rfl⟩ := U.mem_bands.mp new
      exact (S.held _ (U.mem roots i)).trans (U.bounded roots i)
    · exact (old.clean b prior).trans (S.region_sub E)
  · intro b hb
    rcases mem_union.mp hb with new | prior
    · obtain ⟨i,rfl⟩ := U.mem_bands.mp new
      exact ⟨_,S.aligned _ (U.mem roots i)⟩
    · exact old.aligned _ prior

theorem LaysOut.earlier {U : Picked S pos E} (L : U.LaysOut base cs ds)
    (h : Request t M d (j+1) B pos cs E base) :
    Request t M d j A U.parent ds E (base+r) := by
  refine ⟨h.arity,fun i => S.sampled (U.mem h.roots i),U.order,L.layout,
    L.exposed h.roots h.exposed,?_,L.narrow h.roots h.narrow,h.few,?_⟩
  · rw [L.length]
    have small := h.small
    have hr := h.arity
    omega
  · intro c hc
    rcases L.mem.mp hc with ⟨e,he,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨fun h' => (h.free _ he).1 (S.region_sub _ h'),
        fun h' => (h.free _ he).2 (S.region_sub _ h')⟩
    · have sep := disjoint_left.mp (S.away _ (U.mem h.roots i))
      have outside (x : ℕ) (hx : x ∈ (S.band (U.parent i)).points) :
          t.p.getVert x ∉ region A E :=
        fun ha => sep (S.in_area (U.mem h.roots i) hx) (mem_union_left _ (mem_sdiff.mp ha).1)
      have w := U.extent h.roots base i
      exact ⟨outside _ (mem_Icc.mpr ⟨w.1,w.2.1.le.trans w.2.2⟩),
        outside _ (mem_Icc.mpr ⟨w.1.trans w.2.1.le,w.2.2⟩)⟩

end Picked
end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

/-!
# Noninterference at a selected earlier root

The old ordinary ranges need unchanged incidences at their surviving
positions only. The whole issuing interval must retain its old edges.
Both follow from owner exclusion and the placement of the parent bands.
-/

namespace LargeTransversals.Upper.Poly.Solo.Picked

open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base j : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Way t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Picked S pos E}
    {coords : Finset ℕ} {selected : Finset Band}
    {i k : Fin r} {x : ℕ}

/-- A position in the chosen region cannot be on an even earlier band. -/
theorem older_clear (roots : ∀ i, pos i ∈ B.roots)
    (sites : Selected t A E coords selected)
    (mem : t.p.getVert x ∈ S.area (U.parent i)) :
    ∀ b ∈ selected, ¬ Between b.root b.port x := by
  intro b hb hx
  exact Finset.disjoint_left.mp (S.away _ (U.mem roots i)) mem
    (mem_union_left _ (mem_sdiff.mp (sites.covers hb hx)).1)

/-- A position of one selected parent that lies in a selected band must
lie in its own band. -/
theorem same_parent (roots : ∀ i, pos i ∈ B.roots)
    (mem : t.p.getVert x ∈ S.area (U.parent i))
    (band : x ∈ (S.band (U.parent k)).points) : i = k := by
  by_contra ne
  have sep := S.separate _ (U.mem roots i) _ (U.mem roots k) (U.distinct.ne ne)
  exact Finset.disjoint_left.mp sep mem (S.in_area (U.mem roots k) band)

namespace LaysOut

variable (L : U.LaysOut base cs ds)
include L

theorem slot_clear (req : Request t M d j B pos cs E base)
    (mem : t.p.getVert x ∈ S.area (U.parent i))
    (off : x ∉ (S.band (U.parent i)).points) :
    ∀ c ∈ ds, x ≠ c.lo ∧ x ≠ c.hi := by
  apply L.keep_ends
  · intro c hc
    have hr := U.bounded req.roots i mem
    exact ⟨fun e => (req.free c hc).1 (e ▸ hr),fun e => (req.free c hc).2 (e ▸ hr)⟩
  · intro k
    have out : x ∉ (S.band (U.parent k)).points := by
      intro hx
      obtain rfl := same_parent req.roots mem hx
      exact off hx
    have cuts := (S.aligned _ (U.mem req.roots k)).cuts
    exact ⟨fun e => out (cuts (by simp [Band.cuts,e])),
      fun e => out (cuts (by simp [Band.cuts,e]))⟩

theorem trim_clear (roots : ∀ i, pos i ∈ B.roots)
    {y : ℕ} (hy : Between (S.band (U.parent i)).port (S.band (U.parent i)).last y)
    (hx : Cross (S.band (U.parent i)).port y x) :
    keep ds x := by
  have dir := S.aligned _ (U.mem roots i)
  have inside := dir.trim_range hy hx
  have mem := S.in_area (U.mem roots i)
    (mem_Icc.mpr ⟨inside.1,inside.2.le⟩)
  apply L.keep_of
  · intro c hc
    have gap := L.spare i c hc
    omega
  · intro k cut
    have band := (S.aligned _ (U.mem roots k)).inside ⟨cut.1,cut.2.le⟩
    obtain rfl := same_parent roots mem band
    exact dir.no_trim hy hx cut

end LaysOut

/-- Distinct earlier jobs have disjoint support even when the tops of
their trees are not used in the selected backward traces. -/
theorem jobs_apart (roots : ∀ i, pos i ∈ B.roots)
    (W : Fin r → Work (t.p.map (embed G)))
    (reg : ∀ i, Registered t (S.band (U.parent i))
      (S.area (U.parent i) \ A.tail (U.parent i)) (pos (U.child i)) cap (W i))
    (base : ℕ) (ne : i ≠ k) :
    Batch.Apart t (supply base (U.child i)+1,W i) (supply base (U.child k)+1,W k) := by
  have sep := Finset.disjoint_left.mp
    (S.separate _ (U.mem roots i) _ (U.mem roots k) (U.distinct.ne ne))
  refine ⟨?_,?_,?_⟩
  · exact fun e => ne (U.child.injective (supply_inj base r (Nat.add_right_cancel e)))
  · apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨x,hx,_,rfl⟩ := (reg i).exterior _ hu
    obtain ⟨y,hy,_,e⟩ := (reg k).exterior _ hv
    obtain rfl := Sum.inl.inj e
    exact sep (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  · intro y hy hk
    have hm := (mem_sdiff.mp ((reg k).rail _ hk).2).1
    rcases hy with ha | he
    · exact sep (mem_sdiff.mp ((reg i).rail _ ha).2).1 hm
    · have he' := he.trans (reg i).stop
      exact B.free _ (roots (U.child i)) (S.enlarge _ (U.mem roots k) (he' ▸ hm))

end LargeTransversals.Upper.Poly.Solo.Picked

end

end

section

noncomputable section

/-!
# Replaying a single earlier generation

All cuts have already been selected when the newest histories are
resolved. The returned circuit still exposes exactly one marker for
each pending parent connection. A parent's ordinary ranges can have
been completely removed, while its initial trim stays intact.
-/

namespace LargeTransversals.Upper.Poly.Solo.Picked.LaysOut

open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap j r base : ℕ}
    {A B : Frame z.t} {pos : Fin r → ℕ} {cs ds : List Cut}
    {S : Way z.t z.d.support.toFinset M z.d.length cap A B}
    {E : Finset V} {U : Picked S pos E}
    {coords : Finset ℕ} {older : Finset Band}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {spent : ℕ}

variable (L : U.LaysOut base cs ds)
include L

theorem ready (req : Request z.t M z.d.length (j+1) B pos cs E base)
    (stage : Stage z j cap (base+r) A U.parent ds E coords older p)
    (after : AfterAt base z.t B E (U.bands ∪ older) p q spent)
    (i : Fin r) {W : Work (z.t.p.map (embed G))}
    (reg : Registered z.t (S.band (U.parent i))
      (S.area (U.parent i) \ A.tail (U.parent i)) (pos (U.child i)) cap W) :
    Batch.Ready z.t q (supply base (U.child i)+1,W) := by
  have m := supply_bound base (U.child i)
  have cable := L.cable req.roots req.exposed i
  have marker (x : ℕ) (hx : port ds (supply base (U.child i)) x) :
      s((z.t.p.map (embed G)).getVert x,.inr (supply base (U.child i)+1)) ∈ q.edges := by
    rw [Walk.getVert_map,embed_apply]
    exact after.retained _ (Nat.lt_succ_of_le m) _ (stage.current _ (supply_lt _ _) _ hx)
      (by simp)
  refine ⟨Nat.succ_pos _,?_,?_,marker _ (reg.port.symm ▸ cable.2),
    marker _ (reg.stop.symm ▸ cable.1),?_,?_,?_⟩
  · intro x hx
    obtain ⟨v,_,_,e⟩ := reg.exterior x hx
    exact ⟨v,e⟩
  · intro x hx
    obtain ⟨v,_,hv,e⟩ := reg.exterior x hx
    exact outside_of_real ⟨v,hv,e⟩
  · intro y hy x hl hr
    have hx : Cross (S.band (U.parent i)).port y x := by
      rw [← reg.port]
      exact ⟨hl,hr⟩
    have here := (S.aligned _ (U.mem req.roots i)).trim_range (reg.start _ hy) hx
    rw [rail_edge_eq]
    apply after.keep _ (mem_union_left _ (U.mem_bands.mpr ⟨i,rfl⟩)) _ here.1 here.2
    apply stage.rails _ (here.2.trans_le (S.length _ (U.mem req.roots i)))
      (L.trim_clear req.roots (reg.start _ hy) hx)
    intro b hb hc
    have mem := (mem_sdiff.mp (reg.rail x (Or.inl ⟨_,hy,hl,hr.le⟩)).2).1
    exact older_clear req.roots stage.sites mem b hb ⟨hc.1,hc.2.le⟩
  · intro slot x range
    have hi := in_range_le range
    have mem := (mem_sdiff.mp (reg.rail _ (Or.inr ⟨slot,range⟩)).2).1
    apply after.sound _ hi (U.bounded req.roots i mem)
    apply stage.sound _ hi (L.slot_clear req mem (reg.slots slot x range))
    intro b hb
    have no := older_clear req.roots stage.sites mem b hb
    unfold Between at no
    omega
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨w,hw,off,rfl⟩ := reg.exterior _ hx
    obtain ⟨area,notTail⟩ := mem_sdiff.mp hw
    have seen := after.clear _ (U.bounded req.roots i area) off (List.mem_toFinset.mp hx')
    have dis := Finset.disjoint_left.mp (S.away _ (U.mem req.roots i)) area
    rcases stage.outside _ off seen with hd | ⟨k,hk⟩ | ha
    · exact dis (mem_union_right _ (List.mem_toFinset.mpr hd))
    · by_cases eq : i = k
      · exact notTail (eq.symm ▸ hk)
      · have sep := S.separate _ (U.mem req.roots i) _ (U.mem req.roots k) (U.distinct.ne eq)
        exact Finset.disjoint_left.mp sep area (S.links _ (U.mem req.roots k) hk)
    · exact dis (mem_union_left _ (mem_sdiff.mp ha).1)

theorem pending (req : Request z.t M z.d.length (j+1) B pos cs E base)
    (stage : Stage z j cap (base+r) A U.parent ds E coords older p)
    (after : AfterAt base z.t B E (U.bands ∪ older) p q spent) :
    ∃ jobs, Batch.CurrentAt (base+r) z.t A E jobs q ∧
      (jobs.map (Batch.cost z.t)).sum ≤ r*cap := by
  choose W reg using U.record req.roots
  let f (i : Fin r) : Batch.Job z.t := (supply base (U.child i)+1,W i)
  let jobs := List.ofFn f
  have member (b : Batch.Job z.t) (hb : b ∈ jobs) : ∃ i, f i = b := List.mem_ofFn.mp hb
  refine ⟨jobs,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold jobs
    rw [List.pairwise_ofFn]
    exact fun _ _ h => jobs_apart req.roots W reg base h.ne
  · intro b hb
    obtain ⟨i,rfl⟩ := member b hb
    exact L.ready req stage after _ (reg i)
  · intro b hb
    obtain ⟨i,rfl⟩ := member b hb
    exact supply_lt base (U.child i)
  · intro m posm le hm
    have big := ((after.markers m hm).resolve_left (Nat.ne_of_gt posm)).1
    let i : Fin r := ⟨m-base-1,by omega⟩
    refine ⟨f (U.child.symm i),List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
    change m = supply base (U.child (U.child.symm i)) + 1
    rw [U.child.apply_symm_apply,supply]
    dsimp only [i]
    omega
  · intro b hb y _ hy
    obtain ⟨i,rfl⟩ := member b hb
    have old := (mem_sdiff.mp hy).1
    constructor
    · intro on
      have a := (mem_sdiff.mp ((reg i).rail _ on).2).1
      exact Finset.disjoint_left.mp (S.away _ (U.mem req.roots i)) a (mem_union_left _ old)
    · intro e
      have eq := e.trans (reg i).stop
      exact B.free _ (req.roots _) (S.inheritReserve (eq ▸ old))
  · intro b hb y hy _ h
    obtain ⟨i,rfl⟩ := member b hb
    obtain ⟨w,hw,_,e⟩ := (reg i).exterior _ h
    obtain rfl := Sum.inl.inj e
    exact Finset.disjoint_left.mp (S.away _ (U.mem req.roots i)) (mem_sdiff.mp hw).1
      (mem_union_left _ (mem_sdiff.mp hy).1)
  · have len : jobs.length = r := List.length_ofFn
    exact (GateUse.loss_le z.t jobs (cap:=cap) (by
      intro b hb
      obtain ⟨i,rfl⟩ := member b hb
      exact (reg i).short)).trans (by rw [len])

end LargeTransversals.Upper.Poly.Solo.Picked.LaysOut

end

end

section

noncomputable section

/-!
# Ascending by one fixed-width layer

After resolving the exposed current joins, recover the selected parent
histories with one batch of at most six jobs. The previous stage can use
the resulting circuit because all older bands and markers are retained.
-/

namespace LargeTransversals.Upper.Poly.Solo

open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap j r base : ℕ}
    {A B : Frame z.t} {pos : Fin r → ℕ} {cs ds : List Cut}
    {S : Way z.t z.d.support.toFinset M z.d.length cap A B}
    {E : Finset V} {U : Picked S pos E}
    {T : ℕ → Finset ℕ} {older : Finset Band}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {spent : ℕ}

/-- The newest resolution preserves every point needed by older levels. -/
theorem previous
    (h : AfterAt base z.t B E (U.bands ∪ older) p q spent) :
    AfterAt base z.t A E older p q spent := by
  refine ⟨h.cycle,h.left,h.right,h.markers,h.retained,?_,?_,?_,h.cost⟩
  · exact fun i hi mem => h.sound i hi (S.region_sub _ mem)
  · exact fun b hb => h.keep b (mem_union_right _ hb)
  · exact fun x mem => h.clear x (S.region_sub _ mem)

/-- Supply all facts visible to the newer layer, including a continuation
that replays precisely the selected histories before calling the older one. -/
theorem Picked.LaysOut.advance (L : U.LaysOut base cs ds)
    (req : Request z.t M z.d.length (j+1) B pos cs E base)
    (stage : Stage z j cap (base+r) A U.parent ds E (sitesFor T U.parent) older p) :
    Stage z (j+1) cap base B pos cs E (sitesFor (S.allSites T) pos) (U.bands ∪ older) p := by
  have six : r ≤ 6 := by have := req.arity; omega
  have add : 6*(j+1)*cap = 6*j*cap + 6*cap := by rw [Nat.mul_succ,Nat.add_mul]
  have charged := L.loss req.roots
  have extra := Nat.mul_le_mul_right cap six
  have gain := stage.gain
  refine ⟨U.select req.roots stage.sites,?_,stage.cycle,stage.left,stage.right,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (card_union_le _ _).trans (by
      have b := U.bands_le
      have c := stage.few
      omega)
  · intro d hd y hy
    exact stage.current d (hd.trans_le (Nat.le_add_right _ _)) y
      ((L.original req.roots req.exposed hd y).mpr hy)
  · intro d hd mem
    obtain ⟨x,hx⟩ := stage.markers _ (hd.trans_le (Nat.le_add_right _ _)) mem
    exact ⟨x,(L.original req.roots req.exposed hd x).mp hx⟩
  · intro x nx hx
    rcases stage.outside _ nx hx with on | ⟨i,hi⟩ | old
    · exact Or.inl on
    · exact Or.inr (Or.inr (U.bounded req.roots i (S.links _ (U.mem req.roots i) hi)))
    · exact Or.inr (Or.inr (S.region_sub _ old))
  · intro i hi old avoid
    exact stage.rails i hi
      (L.keep_of old (fun k => avoid _ (mem_union_left _ (U.mem_bands.mpr ⟨k,rfl⟩))))
      (fun b hb => avoid _ (mem_union_right _ hb))
  · intro i hi ends avoid
    exact stage.sound i hi
      (L.keep_ends ends (fun k => avoid _ (mem_union_left _ (U.mem_bands.mpr ⟨k,rfl⟩))))
      (fun b hb => avoid _ (mem_union_right _ hb))
  · omega
  · intro v q spent bill after
    obtain ⟨jobs,cur,small⟩ := L.pending req stage after
    have twice : 12*(j+1)*cap = 12*j*cap + 12*cap := by rw [Nat.mul_succ,Nat.add_mul]
    have half : 6*j*cap ≤ 12*j*cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have cost := after.cost
    obtain ⟨w,c,replayed⟩ := cur.replay stage.sites after.cycle after.left after.right (by omega)
    exact stage.exclude (by omega) ((previous after).compose replayed (Nat.le_add_right _ _))

end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

/-!
# Following the sole ancestral group of a panel

A selected parent determines the older frame, regardless of its column.
Inside an actual column distinct candidates have disjoint areas. Thus a
hundred exceptional vertices cannot exclude all 120 candidates.
-/

namespace LargeTransversals.Upper.Poly.Solo
open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j r base : ℕ} {fr : Frame z.t} {A : Panel j}
    {pos : Fin r → ℕ} {cs ds : List Cut} {E : Finset V}

variable (L : Ladder z M cap j fr A.group) (g : ℕ)

/-- Restrict to the group reached after following n parent pointers. -/
def side (n : ℕ) : Frame z.t :=
  groupFrame (L.frame n) (L.grp n) (L.ancestor n g)

theorem side_zero : side L g 0 = groupFrame fr A.group g := by
  rw [side,L.top,L.groups]
  rfl

theorem side_end : Ground z (side L g j) :=
  ⟨fun _ hy => L.bottomFrame.roots _ (mem_filter.mp hy).1⟩

theorem side_roots (n : ℕ) : (side L g n).roots = L.fiber n (L.ancestor n g) := rfl

/-- Region and history data for one step along the chosen group. -/
def way (depth : j ≤ M) (l : Fin j) :
    Way z.t z.d.support.toFinset M z.d.length cap (side L g (l.val+1)) (side L g l.val) where
  forward := decide (l.val+1 = j)
  pool := (L.layer l).pool.filter (fun p => L.grp (l.val+1) p = L.ancestor (l.val+1) g)
  options i y := univ.image ((L.layer l).option y i)
  band := (L.layer l).band
  area := (L.layer l).area
  sampled := by
    intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(L.layer l).sampled h,e⟩
  supplies := by
    intro i y hy p hp
    obtain ⟨h,e⟩ := mem_filter.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨(L.layer l).supplies y h i u,?_⟩
    rw [(L.layer l).same y h i u,L.ancestor_succ,e]
  few_slots := by
    have jm : 0 < M := ((Nat.zero_le l.val).trans_lt l.isLt).trans_le depth
    unfold slotCount width allowance
    omega
  number := by
    intro i y _
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
    have jm : 0 < M := ((Nat.zero_le l.val).trans_lt l.isLt).trans_le depth
    unfold copies choices allowance
    omega
  apart p hp q hq := (L.layer l).apart p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  root p hp := (L.layer l).root p (mem_filter.mp hp).1
  aligned p hp := (L.layer l).aligned p (mem_filter.mp hp).1
  length p hp := (L.layer l).length p (mem_filter.mp hp).1
  narrow p hp := (L.layer l).narrow p (mem_filter.mp hp).1
  short p hp := (L.layer l).short p (mem_filter.mp hp).1
  held p hp := (L.layer l).held p (mem_filter.mp hp).1
  links p hp := (L.layer l).links p (mem_filter.mp hp).1
  away p hp := (L.layer l).away p (mem_filter.mp hp).1
  separate p hp q hq := (L.layer l).separate p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  inheritReserve := (L.layer l).inheritReserve
  inheritAnchors := (L.layer l).inheritAnchors
  enlarge p hp := (L.layer l).enlarge p (mem_filter.mp hp).1
  fixed p hp := (L.layer l).fixed p (mem_filter.mp hp).1
  history := by
    intro i y hy p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact (L.layer l).history y (mem_filter.mp hy).1 i u

variable {L g} {depth : j ≤ M} {l : Fin j} {i i' : Fin (slotCount M)}
  {y y' p p' : ℕ}

theorem allowed (hy : y ∈ (side L g l.val).roots)
    (h : p ∈ (way L g depth l).options i y) : p ∈ L.options l g i := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact L.mem_poolAt.mpr ⟨y,hy,u,rfl⟩

theorem available (hy : y ∈ (side L g l.val).roots) (i : Fin (slotCount M))
    (few : E.card ≤ 100) :
    ∃ p ∈ (way L g depth l).options i y, Disjoint ((way L g depth l).area p) E := by
  let S := L.layer l
  let U := (way L g depth l).options i y
  have count : U.card = copies M := by
    change (univ.image (S.option y i)).card = _
    rw [card_image_of_injective _ (S.inside _ (mem_filter.mp hy).1 _),card_univ,Fintype.card_fin]
  have small := S.forbidden_bound E
  have many := copies_many M
  obtain ⟨p,hp,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.forbidden E).card < U.card by omega)
  have live : p ∈ S.pool := (mem_filter.mp ((way L g depth l).supplies i y hy hp)).1
  exact ⟨p,hp,by_contra fun bad => out (mem_filter.mpr ⟨live,bad⟩)⟩

theorem options_before (hy : y ∈ (side L g l.val).roots)
    (hy' : y' ∈ (side L g l.val).roots) (lt : i < i')
    (h : p ∈ (way L g depth l).options i y) (h' : p' ∈ (way L g depth l).options i' y') :
    p < p' ∧ (if (L.layer l).up (L.ancestor l.val g) then
      (side L g (l.val+1)).rank p < (side L g (l.val+1)).rank p'
      else (side L g (l.val+1)).rank p' < (side L g (l.val+1)).rank p) := by
  obtain ⟨a,e⟩ := mem_filter.mp hy
  obtain ⟨b,f⟩ := mem_filter.mp hy'
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  obtain ⟨v,_,rfl⟩ := mem_image.mp h'
  have same := e.trans f.symm
  have order := (L.layer l).oriented y a y' b same i i' lt u v
  rw [e] at order
  exact ⟨(L.layer l).ordered y a y' b same i i' lt u v,order⟩

end LargeTransversals.Upper.Poly.Solo

end

end

section

namespace LargeTransversals.Upper.Poly

open Search Splice

/-- A monotone rank order, in either orientation, suffices for one
role. The matrix used in the word lemma is formal. Every column has
a constant rank, so the lemma's selected indices can be forgotten. -/
theorem solo_permute {r : ℕ} {w : Splice.Word ℕ} {e d : Fin r → ℕ}
    (hr : 0 < r) (even : Even r) (opened : Subst.OpenWord w e)
    (paired : Splice.PairCount (List.ofFn d)) (fresh : ∀ i, d i ∉ Splice.letters w)
    (up : Bool) :
    ∃ π ρ : Equiv.Perm (Fin r), (∀ i j, ρ i < ρ j ↔ if up then i < j else j < i) ∧
      Splice.Circuit (w ++ Subst.insertions e d π ρ) := by
  let x (i : Fin (Ramsey.matrixBound r)) (_ : Fin r) := if up then i else i.rev
  have sep : ∀ i j, i ≠ j → ∀ a b, x i a ≠ x j b := by
    intro i j ne a b
    unfold x
    split
    · exact ne
    · exact fun h => ne (by simpa only [Fin.rev_rev] using congrArg Fin.rev h)
  obtain ⟨s,π,ρ,mono,rank,circuit⟩ :=
    Subst.substitution hr even opened paired fresh le_rfl x sep
  refine ⟨π,ρ,?_,circuit⟩
  intro i j
  rw [rank]
  unfold x
  split
  · exact mono.lt_iff_lt
  · rw [Fin.rev_lt_rev]
    exact mono.lt_iff_lt

end LargeTransversals.Upper.Poly

end

section

noncomputable section

/-!
# Transporting the formal circuit to actual columns

The relative order on the cycle is fixed at every step. Read the free
strip in the direction of its cuts, combining that orientation with the
rank orientation. Only after the matching has been assigned is a real
parent chosen at each column.
-/

namespace LargeTransversals.Upper.Poly.Solo
open SimpleGraph Finset Search Inherit Splice Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j r base : ℕ} {fr : Frame z.t} {A : Panel j}
    {pos : Fin r → ℕ} {cs ds : List Cut} {E : Finset V}

private theorem orient {fw up : Bool} {p q x y : ℕ}
    (h : if fw then p < q ∧ (if up then x < y else y < x)
         else q < p ∧ (if up then y < x else x < y)) :
    (if fw then p < q else q < p) ∧ (if fw == up then x < y else y < x) := by
  cases fw <;> cases up <;> exact h

private theorem in_rank (x : Fin r → ℕ) {up : Bool} {ρ : Equiv.Perm (Fin r)}
    (along : ∀ i j, i < j → if up then x i < x j else x j < x i)
    (rank : ∀ i j, ρ i < ρ j ↔ if up then i < j else j < i) :
    StrictMono (fun i => x (ρ.symm i)) := by
  intro i j ij
  have h := (rank (ρ.symm i) (ρ.symm j)).mp (by simpa only [ρ.apply_symm_apply] using ij)
  cases up
  · exact along _ _ h
  exact along _ _ h

/-- Choose parents after the geometry of the strip, and hence its
position in the cyclic cut list, has already been determined. -/
theorem insert_layer (L : Ladder z M cap j fr A.group) (g : ℕ)
    (depth : j ≤ M) (l : Fin j)
    (arity : r = 2 ∨ r = 4 ∨ r = 6) (roots : ∀ i, pos i ∈ (side L g l.val).roots)
    (layout : Splice.Layout z.t.p.length cs) (ends : Exposed cs pos base)
    (few : E.card ≤ 100)
    (ix : Fin 6 → Fin (slotCount M)) (left right : List Cut)
    (inc : StrictMono ix) (split : cs = left ++ right)
    (low : ∀ c ∈ left, ∀ i, ∀ p ∈ L.options l g (ix i), c.hi < ((L.layer l).band p).lo)
    (high : ∀ c ∈ right, ∀ i, ∀ p ∈ L.options l g (ix i), ((L.layer l).band p).hi < c.lo) :
    ∃ (U : Picked (way L g depth l) pos E) (ds : List Cut), U.LaysOut base cs ds := by
  let S := way L g depth l
  have hr : 0 < r := by omega
  have six : r ≤ 6 := by omega
  have even : Even r := by rcases arity with rfl | rfl | rfl <;> decide
  let head := cutWord (left.map (unpair pos base))
  let tail := cutWord (right.map (unpair pos base))
  let w := reading S.forward (tail ++ head)
  have opened : Subst.OpenWord w (supply (r := r) base) := by
    have pair : Subst.OpenWord (head ++ tail) (supply (r := r) base) := by
      have p := open_word layout ends
      rw [split,List.map_append,cutWord_append] at p
      exact p
    exact reading_open pair _
  have fresh (i : Fin r) : dLetter (base+r) i ∉ letters w := by
    have no := fresh_detour ends i
    rw [split,List.map_append,cutWord_append] at no
    intro h
    have h' : dLetter (base+r) i ∈ letters (tail ++ head) := reading_mem.mp h
    have perm : (tail ++ head).Perm (head ++ tail) := List.perm_append_comm
    exact no (((perm.map Prod.fst).append (perm.map Prod.snd)).mem_iff.mp h')
  let up := (L.layer l).up (L.ancestor l.val g)
  obtain ⟨π,ρ,rank,one⟩ := solo_permute hr even opened
    (Subst.dLetter_count arity _) fresh (S.forward == up)
  let id₆ (i : Fin r) := (along S.forward i).castLE six
  choose pick used clean using fun i : Fin r =>
    available (depth := depth) (l := l) (roots (π i)) (ix (id₆ i)) few
  let x (i : Fin r) := (side L g (l.val+1)).rank (pick i)
  have monotone (i j : Fin r) (ij : i < j) :
      (if S.forward then pick i < pick j else pick j < pick i) ∧
        (if S.forward == up then x i < x j else x j < x i) := by
    apply orient
    split
    next fwd =>
      have lt : id₆ i < id₆ j := by simp only [id₆,along,fwd,ite_true]; exact ij
      exact options_before (roots (π i)) (roots (π j)) (inc lt) (used i) (used j)
    next rev =>
      have lt : id₆ j < id₆ i := by
        simp only [id₆,along,rev]
        exact Fin.rev_lt_rev.mpr ij
      exact options_before (roots (π j)) (roots (π i)) (inc lt) (used j) (used i)
  let U : Picked S pos E := {
    parent i := pick (ρ.symm i)
    child := ρ.symm.trans π
    eligible i := ⟨ix (id₆ (ρ.symm i)),used (ρ.symm i)⟩
    order := in_rank x (fun i j h => (monotone i j h).2) rank
    clear i := clean (ρ.symm i) }
  have parent (i : Fin r) : U.parent (ρ i) = pick i := by
    change pick (ρ.symm (ρ i)) = _
    rw [ρ.symm_apply_apply]
  have child : ρ.trans U.child = π := by
    ext i : 1
    change π (ρ.symm (ρ i)) = _
    rw [ρ.symm_apply_apply]
  have member (i : Fin r) : U.parent i ∈ L.options l g (ix (id₆ (ρ.symm i))) :=
    allowed (roots (π (ρ.symm i))) (used (ρ.symm i))
  refine ⟨U,U.place roots layout left right split ρ ?_ ?_ ?_ ?_⟩
  · intro i j ij
    rw [parent,parent]
    exact (monotone i j ij).1
  · exact fun c hc i => low c hc _ _ (member i)
  · exact fun c hc i => high c hc _ _ (member i)
  · rw [child]
    exact one

end LargeTransversals.Upper.Poly.Solo

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly

open Finset Search Inherit Splice

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

/-! ## A single strip of six columns avoiding the original cuts

There are twenty-four disjoint blocks of six columns. A short cut cannot
straddle two different blocks, even when all the possible bands of each
column are retained.
-/

namespace SoloStrip

def place (M : ℕ) (r : Fin 24) (i : Fin 6) : Fin (slotCount M) :=
  ⟨6*r.val + i.val,by unfold slotCount; omega⟩

theorem inc (M : ℕ) (r : Fin 24) : StrictMono (place M r) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem next (M : ℕ) {r t : Fin 24} (lt : r < t) (i k : Fin 6) :
    place M r i < place M t k := by
  simp only [place,Fin.mk_lt_mk]
  omega

variable (L : Ladder z M cap j fr group) (g : ℕ) (l : Fin j)

/-- The entire cut lies on a single side of the six selected columns. -/
def Clear (r : Fin 24) (c : Cut) : Prop :=
  (∀ i, ∀ p ∈ L.options l g (place M r i), c.hi < ((L.layer l).band p).lo) ∨
  (∀ i, ∀ p ∈ L.options l g (place M r i), ((L.layer l).band p).hi < c.lo)

theorem short_separates {i k : Fin (slotCount M)} (lt : i < k) {p q : ℕ}
    (hp : p ∈ L.options l g i) (hq : q ∈ L.options l g k) {c : Cut}
    (short : 50 * (c.hi - c.lo) ≤ z.d.length)
    (touch : c.lo ≤ ((L.layer l).band p).hi) :
    c.hi < ((L.layer l).band q).lo := by
  have gap := L.before l g lt hp hq
  have bounds₁ := ((L.layer l).band p).bounds
  have bounds₂ := ((L.layer l).band q).bounds
  have pm := L.eligible hp
  have qm := L.eligible hq
  rw [(L.layer l).root p pm] at bounds₁
  rw [(L.layer l).root q qm] at bounds₂
  have order : p < q := bounds₁.2.trans_lt (gap.trans_le bounds₂.1)
  have apart := (L.layer l).apart p pm q qm order.ne
  rw [Nat.dist_eq_sub_of_le order.le] at apart
  have narrow₁ := (L.layer l).narrow p pm
  have narrow₂ := (L.layer l).narrow q qm
  omega

theorem one {r t : Fin 24} (lt : r < t) {c : Cut}
    (short : 50*(c.hi-c.lo) ≤ z.d.length) :
    Clear L g l r c ∨ Clear L g l t c := by
  by_cases h : ∀ i, ∀ p ∈ L.options l g (place M r i), ((L.layer l).band p).hi < c.lo
  · exact Or.inl (Or.inr h)
  push Not at h
  obtain ⟨i,p,hp,hit⟩ := h
  exact Or.inr (Or.inl (fun k _ hq =>
    short_separates L g l (next M lt i k) hp hq short hit))

theorem free (initial : List Cut) (small : initial.length ≤ 20)
    (short : ∀ c ∈ initial, 50*(c.hi-c.lo) ≤ z.d.length) :
    ∃ r : Fin 24, ∀ c ∈ initial, Clear L g l r c := by
  classical
  let bad (c : Cut) := univ.filter fun r => ¬Clear L g l r c
  have count (c) (hc : c ∈ initial.toFinset) : (bad c).card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr t ht
    have nr := (mem_filter.mp hr).2
    have nt := (mem_filter.mp ht).2
    have width := short c (List.mem_toFinset.mp hc)
    rcases lt_trichotomy r t with lt | eq | lt
    · exact ((one L g l lt width).elim nr nt).elim
    · exact eq
    · exact ((one L g l lt width).elim nt nr).elim
  have avoid : ¬(univ : Finset (Fin 24)) ⊆ initial.toFinset.biUnion bad := by
    intro full
    have bound := (card_le_card full).trans
      (card_biUnion_le_card_mul initial.toFinset bad 1 count)
    rw [card_univ,Fintype.card_fin,mul_one] at bound
    have lim := List.toFinset_card_le initial
    omega
  obtain ⟨r,_,good⟩ := not_subset.mp avoid
  refine ⟨r,fun c hc => ?_⟩
  by_contra hit
  exact good (mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr hc,
    mem_filter.mpr ⟨mem_univ _,hit⟩⟩)

end SoloStrip

end LargeTransversals.Upper.Poly

end

end
