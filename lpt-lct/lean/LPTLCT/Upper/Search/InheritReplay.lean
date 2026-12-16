module

public import LPTLCT.Upper.Search.SubstMove
public import LPTLCT.Upper.Search.IntactCheckpoint

@[expose] public section

section

noncomputable section

/-!
# A single substitution in an arbitrarily oriented rail

The list before the intact rail is the head of the physical cut order.
Move it to the end, use one of the two directions, splice in the new
parent cuts and return to the original order. The earlier detour order
is a separate, strictly ordered coordinate.
-/

namespace LargeTransversals.Upper.Search.Inherit

open Splice Finset

variable {α : Type*} {n r base : ℕ}

def along (forward : Bool) (i : Fin n) : Fin n := if forward then i else i.rev

def reading (forward : Bool) (w : Word α) := if forward then w else back w

def inOrder (forward : Bool) (xs : List α) := if forward then xs else xs.reverse

theorem along_inj (fw : Bool) : Function.Injective (along (n:=n) fw) := by
  intro i j e
  cases fw with
  | true => exact e
  | false =>
    change i.rev = j.rev at e
    simpa only [Fin.rev_rev] using congrArg Fin.rev e

theorem reading_mem {w : Word α} {a : α} {fw : Bool} :
    a ∈ letters (reading fw w) ↔ a ∈ letters w := by
  cases fw <;> simp [reading,letters_back]

theorem reading_open [DecidableEq α] {w v : Word α} {e : Fin r → α}
    (h : Subst.OpenWord (w ++ v) e) (fw : Bool) :
    Subst.OpenWord (reading fw (v ++ w)) e := by
  cases fw
  · exact h.turn.back
  · exact h.turn

theorem reading_close [DecidableEq α] {fw : Bool} {w v u : Word α}
    (h : Circuit (reading fw (v ++ w) ++ u)) :
    Circuit (w ++ reading fw u ++ v) := by
  cases fw
  · have p := h.back
    simp only [reading,Bool.false_eq_true,ite_false,back_append,back_back] at p ⊢
    rw [← List.append_assoc] at p
    rw [List.append_assoc]
    exact p.turn
  · change Circuit (v ++ w ++ u) at h
    rw [List.append_assoc] at h
    exact h.turn

theorem perm_inOrder (fw : Bool) (l : List α) : (inOrder fw l).Perm l := by
  cases fw
  · exact List.reverse_perm _
  · exact List.Perm.refl _

theorem pairwise_inOrder {R : α → α → Prop} {l : Fin r → α} {fw : Bool}
    (h : ∀ i j, i < j → if fw then R (l i) (l j) else R (l j) (l i)) :
    (inOrder fw (List.ofFn l)).Pairwise R := by
  cases fw with
  | false =>
    rw [inOrder,ite_eq_right (by decide),List.pairwise_reverse,List.pairwise_ofFn]
    exact fun i j hij => h i j hij
  | true =>
    rw [inOrder,ite_eq_left rfl,List.pairwise_ofFn]
    exact fun i j hij => h i j hij

theorem mem_inOrder {x : α} {fw : Bool} {f : Fin r → α} :
    x ∈ inOrder fw (List.ofFn f) ↔ ∃ i, f i = x :=
  (perm_inOrder _ _).mem_iff.trans List.mem_ofFn

theorem cutWord_append (cs ds : List Cut) :
    cutWord (cs ++ ds) = cutWord cs ++ cutWord ds := List.map_append

theorem cutWord_inOrder (fw : Bool) (b : Fin r → Band) (e d : Fin r → ℕ)
    (π ρ : Equiv.Perm (Fin r)) :
    cutWord (inOrder fw (List.ofFn fun i => (b i).gap fw (d (ρ i)) (e (π i)))) =
      reading fw (Subst.insertions e d π ρ) := by
  cases fw with
  | true =>
    simp only [cutWord,inOrder,ite_true,reading,Subst.insertions,List.map_ofFn]
    rfl
  | false =>
    simp only [cutWord,inOrder,Bool.false_eq_true,ite_false,reading,back,
      Subst.insertions,List.map_reverse,List.map_ofFn]
    rfl

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs : List Cut}

/-- One chosen parent per exposed end. They are indexed in their new
detour order. The child permutation remembers the old indexing. -/
structure Parents (S : Step t D M d cap A B) (pos : Fin r → ℕ) (E : Finset V) where
  parent : Fin r → ℕ
  child : Equiv.Perm (Fin r)
  eligible : ∀ i, ∃ j, parent i ∈ S.options j (pos (child i))
  order : StrictMono (fun i => A.rank (parent i))
  clear : ∀ i, Disjoint (S.area (parent i)) E

namespace Parents

variable (U : Parents S pos E)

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

end Parents

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Inserting the chosen parent cuts at physical coordinates
-/

namespace LargeTransversals.Upper.Search.Inherit

open Splice Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut}

namespace Parents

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

variable (U : Parents S pos E)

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

variable {U : Parents S pos E}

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
end Parents

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# The parent selection theorem

Choose all candidates on one uncut rail before invoking the order
substitution. Every chosen earlier root avoids all exceptional sites.
-/

namespace LargeTransversals.Upper.Search.Inherit

open Splice Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut}

theorem Step.lift (S : Step t D M d cap A B) (hd : 0 < d)
    (arity : r = 2 ∨ r = 4 ∨ r = 6)
    (roots : ∀ i, pos i ∈ B.roots)
    (layout : Splice.Layout t.p.length cs) (ends : Exposed cs pos base)
    (few : E.card ≤ allowance M) (count : cs.length ≤ allowance M)
    (short : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d) :
    ∃ (U : Parents S pos E) (ds : List Cut), U.LaysOut base cs ds := by
  have hr : 0 < r := by omega
  have six : r ≤ 6 := by omega
  obtain ⟨C⟩ := S.candidates (roots:=roots) hd hr six few count layout.geometry short
  let l := cutWord (C.head.map (unpair pos base))
  let u := cutWord (C.tail.map (unpair pos base))
  let word := reading S.forward (u ++ l)
  have pair : Subst.OpenWord (l ++ u) (supply (r:=r) base) := by
    have p := open_word layout ends
    rw [C.split,List.map_append,cutWord_append] at p
    exact p
  have opened : Subst.OpenWord word (supply (r:=r) base) := reading_open pair S.forward
  have fresh (i : Fin r) : dLetter (base+r) i ∉ letters word := by
    have no := fresh_detour ends i
    rw [C.split,List.map_append,cutWord_append] at no
    intro h
    have h' : dLetter (base+r) i ∈ letters (u ++ l) := reading_mem.mp h
    have perm : (u ++ l).Perm (l ++ u) := List.perm_append_comm
    exact no (((perm.map Prod.fst).append (perm.map Prod.snd)).mem_iff.mp h')
  let pick (i : Fin blockCount.val) (a : Fin r) := C.chosen (along S.forward i) a
  let x (i : Fin blockCount.val) (a : Fin r) := A.rank (pick i a).val
  have sep (i j : Fin blockCount.val) (ne : i ≠ j) (a b : Fin r) : x i a ≠ x j b := by
    intro eq
    have val := A.distinct (S.sampled (pick i a).property)
      (S.sampled (pick j b).property) eq
    have ij := C.distinct (a₁ := (along S.forward i,a)) (a₂ := (along S.forward j,b))
      (Subtype.ext val)
    exact ne (along_inj _ (congrArg Prod.fst ij))
  have even : Even r := by rcases arity with rfl | rfl | rfl <;> decide
  have room := (Ramsey.matrixBound_mono six).trans blockCount.property
  obtain ⟨s,π,ρ,mono,rank,one⟩ := Subst.substitution hr even opened
    (Subst.dLetter_count arity _) fresh room x sep
  let U : Parents S pos E := {
    parent := fun i => (pick (s (ρ.symm i)) (π (ρ.symm i))).val
    child := ρ.symm.trans π
    eligible := fun i => ⟨_,S.slot_mem (C.eligible (along S.forward (s (ρ.symm i)))
      (π (ρ.symm i)))⟩
    order := by
      intro i j hij
      apply (rank (ρ.symm i) (ρ.symm j)).mp
      rwa [ρ.apply_symm_apply,ρ.apply_symm_apply]
    clear := fun i => S.avoids (C.avoids (along S.forward (s (ρ.symm i))) (π (ρ.symm i)))
  }
  have simp_parent (i : Fin r) : U.parent (ρ i) = (pick (s i) (π i)).val := by
    change (pick (s (ρ.symm (ρ i))) (π (ρ.symm (ρ i)))).val = _
    rw [ρ.symm_apply_apply]
  have simp_child : ρ.trans U.child = π := by
    ext i : 1
    change π (ρ.symm (ρ i)) = π i
    rw [ρ.symm_apply_apply]
  refine ⟨U,U.place roots layout C.head C.tail C.split ρ ?_ ?_ ?_ ?_⟩
  · intro i j hij
    rw [simp_parent,simp_parent]
    unfold pick along
    split
    · exact C.ordered (mono hij) _ _
    · exact C.ordered (Fin.rev_lt_rev.mpr (mono hij)) _ _
  · intro c hc i
    exact C.before c hc (along S.forward (s (ρ.symm i))) (π (ρ.symm i))
  · intro c hc i
    exact C.after c hc (along S.forward (s (ρ.symm i))) (π (ρ.symm i))
  · rw [simp_child]
    exact one

end LargeTransversals.Upper.Search.Inherit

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

namespace LargeTransversals.Upper.Search.Inherit.Parents

open Splice Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Parents S pos E}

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

end LargeTransversals.Upper.Search.Inherit.Parents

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

namespace LargeTransversals.Upper.Search.Inherit

open Splice Finset

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base j : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Parents S pos E}

structure Request (t : Track G P σ) (M d j : ℕ) (A : Frame t) {r : ℕ}
    (pos : Fin r → ℕ) (cs : List Cut) (E : Finset V) (base : ℕ) : Prop where
  arity : r = 2 ∨ r = 4 ∨ r = 6
  roots : ∀ i, pos i ∈ A.roots
  order : StrictMono (fun i => A.rank (pos i))
  layout : Splice.Layout t.p.length cs
  exposed : Exposed cs pos base
  small : cs.length + 6*j ≤ allowance M
  narrow : ∀ c ∈ cs, 50 * (c.hi - c.lo) ≤ d
  few : E.card ≤ allowance M
  free : ∀ c ∈ cs, t.p.getVert c.lo ∉ region A E ∧ t.p.getVert c.hi ∉ region A E

theorem Test.request (h : Test t d A pos cs E) (depth : j ≤ M) :
    Request t M d j A pos cs E 12 := by
  refine ⟨h.arity,h.roots,h.order,h.layout,h.exposed,?_,h.narrow,?_,?_⟩
  · have bound := h.small
    unfold allowance
    omega
  · have bound := h.few
    unfold allowance
    omega
  · intro c hc
    obtain ⟨l,r⟩ := h.cover c hc
    exact ⟨fun h => (mem_sdiff.mp h).2 l,fun h => (mem_sdiff.mp h).2 r⟩

theorem Step.region_sub (S : Step t D M d cap A B) (E : Finset V) :
    region A E ⊆ region B E := sdiff_subset_sdiff S.inheritReserve (Subset.refl _)

def sitesFor (T : ℕ → Finset ℕ) (pos : Fin r → ℕ) :=
  univ.biUnion fun i => T (pos i)

def Step.allSites (S : Step t D M d cap A B) (T : ℕ → Finset ℕ)
    (x : ℕ) : Finset ℕ :=
  univ.biUnion fun k => (S.options k x).biUnion fun p => (S.band p).cuts ∪ T p

theorem Band.cuts_le (b : Band) : b.cuts.card ≤ 3 := by
  apply (card_insert_le _ _).trans
  have h := card_insert_le b.port {b.last}
  rw [card_singleton] at h
  exact Nat.succ_le_succ h

theorem Step.allSites_bound (S : Step t D M d cap A B) {T : ℕ → Finset ℕ}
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
    · rw [S.number k x hx]
  · rw [card_univ,Fintype.card_fin]

namespace Parents

variable (U : Parents S pos E)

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

theorem LaysOut.earlier {U : Parents S pos E} (L : U.LaysOut base cs ds)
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

end Parents
end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# A stage of the recursive construction

The variable cutoff separates the current markers from those introduced
by recursion. A stage first provides the actual circuit, before any
new history is inspected. The exclusion clause then accommodates *any*
resolution that preserves the stated older incidences.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap j r base : ℕ}
    {A : Frame z.t} {pos : Fin r → ℕ} {cs : List Cut}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band}
    {u : V ⊕ ℕ} {p : (Over G).Walk u u}

/-- The stronger form of a trial with an arbitrary marker threshold. -/
structure Stage (z : Arms G F X σ a) (j cap base : ℕ) (A : Frame z.t)
    (pos : Fin r → ℕ) (cs : List Cut) (E : Finset V) (coords : Finset ℕ)
    (selected : Finset Band) {u : V ⊕ ℕ} (p : (Over G).Walk u u) : Prop where
  sites : Selected z.t A E coords selected
  few : selected.card ≤ 6*j
  cycle : p.IsCycle
  left : s(.inl z.t.x,.inr 0) ∈ p.edges
  right : s(.inl z.t.y,.inr 0) ∈ p.edges
  current : ∀ a < base, ∀ x, port cs a x → s(.inl (z.t.p.getVert x),.inr (a+1)) ∈ p.edges
  markers : ∀ a < base, .inr (a+1) ∈ p.support → ∃ x, port cs a x
  outside : ∀ x, x ∉ z.P → .inl x ∈ p.support →
    x ∈ z.d.support ∨ (∃ i, x ∈ A.tail (pos i)) ∨ x ∈ region A E
  rails : ∀ i < z.t.p.length, keep cs i →
    (∀ b ∈ selected, ¬ Cross b.root b.port i) → Splice.railEdge z.t i ∈ p.edges
  sound : ∀ i ≤ z.t.p.length, (∀ c ∈ cs, i ≠ c.lo ∧ i ≠ c.hi) →
    (∀ b ∈ selected, i ≠ b.root ∧ i ≠ b.port) →
    Sound (z.t.p.map (embed G)) p i
  gain : z.t.p.length + 2 + z.d.length ≤
    p.length + (z.hi-z.lo) + loss cs + 6*j*cap
  exclude : ∀ {v : V ⊕ ℕ} {q : (Over G).Walk v v} {spent : ℕ},
    (z.hi-z.lo) + loss cs + 12*j*cap + spent + σ < z.d.length →
    AfterAt base z.t A E selected p q spent → False

/-- Every request at this depth can be answered, using only coordinates
in the previously registered finite footprints. -/
def Stages (z : Arms G F X σ a) (M cap j : ℕ) (A : Frame z.t) : Prop :=
  ∃ T : ℕ → Finset ℕ,
    (∀ x ∈ A.roots, (T x).card ≤ footprintBound M j) ∧
    ∀ {r base : ℕ} {pos : Fin r → ℕ} {cs : List Cut} {E : Finset V},
      Request z.t M z.d.length j A pos cs E base →
      ∃ (selected : Finset Band) (u : V ⊕ ℕ) (p : (Over G).Walk u u),
        Stage z j cap base A pos cs E (sitesFor T pos) selected p

theorem Stage.top (h : Stage z j cap 12 A pos cs E coords selected p) (hj : j ≤ M) :
    Trial z M cap A pos cs E coords selected p := by
  refine ⟨h.sites,h.few.trans (Nat.mul_le_mul_left 6 hj),h.cycle,h.left,h.right,
    h.current,h.markers,h.outside,h.rails,h.sound,?_,?_⟩
  · exact h.gain.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right cap (Nat.mul_le_mul_left 6 hj)) _)
  · intro v q spent cost ans
    have budget := Nat.mul_le_mul_right cap (Nat.mul_le_mul_left 12 hj)
    exact h.exclude (by omega) ans.at_twelve

theorem Stages.realization (h : Stages z M cap j A) (hj : j ≤ M) : Realization z M cap j A := by
  obtain ⟨T,bound,all⟩ := h
  refine ⟨T,bound,?_⟩
  intro r pos cs E test
  obtain ⟨s,v,p,trial⟩ := all (test.request hj)
  exact ⟨s,v,p,trial.top hj⟩

/-- With actual original roots, use the arc order on the cycle and the
full physical links. No unresolved markers remain after the cutoff. -/
theorem Ground.stages (h : Ground z A) (M cap : ℕ) : Stages z M cap 0 A := by
  refine ⟨fun _ => ∅,fun _ _ => le_rfl,?_⟩
  intro r base pos cs E req
  choose f eq rank verts using fun i => h.roots _ (req.roots i)
  have ep : z.rootPos ∘ f = pos := funext eq
  have order : StrictMono (fun i => z.d.tail.support.idxOf (z.links.link (f i)).x) := by
    intro i j lt
    dsimp only
    rw [← rank i,← rank j]
    exact req.order lt
  obtain ⟨u,c,real⟩ := Splice.provision z f cs base req.layout (ep.symm ▸ req.exposed)
    req.arity order
  refine ⟨∅,u,c,⟨empty_subset _,?_,?_,?_,?_⟩,by simp,real.cycle,real.left,real.right,
    real.ordinary,?_,?_,fun i hi keep _ => real.rails i hi keep,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro a ha hx
    rcases real.markers _ hx with zero | ⟨b,_,e,ex⟩
    · omega
    · exact Nat.succ.inj e ▸ ex
  · intro x nx hx
    rcases real.outside _ nx hx with on | ⟨i,hi⟩
    · exact Or.inl on
    have mem := verts i hi
    rw [mem_union,mem_union] at mem
    rcases mem with (px | dx) | tx
    · exact (nx px).elim
    · exact Or.inl (List.mem_toFinset.mp dx)
    · exact Or.inr (Or.inl ⟨i,tx⟩)
  · intro i hi ends _
    apply real.sound i hi
    rintro a ⟨d,hd,⟨_,e⟩ | ⟨_,e⟩⟩
    · exact (ends d hd).1 e
    · exact (ends d hd).2 e
  · simpa using real.gain
  · intro v q spent bill after
    have only (m : ℕ) (hm : Sum.inr m ∈ q.support) : m = 0 := by
      rcases after.markers m hm with e | ⟨lt,old⟩
      · exact e
      rcases real.markers m old with e | ⟨b,hb,e,_⟩ <;> omega
    have bound := track_bound req.layout.distinct after.cycle after.left after.right only
    have cost := after.cost
    have gain := real.gain
    omega

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Integrity of an immediate parent

A fixed gap at the parent meets its issuing interval only at the
port. Another gap has neither endpoint in this parent's region, so
it cannot take just a part of that interval. The same argument for a
recorded slot leaves both the intact and wholly deleted cases open.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ cap r : ℕ}
variable {t : Track G P σ} {A : Frame t} {S : Supply t A D cap}
    {cs : List Cut} {uses : List Gate} {g : Gate} {pos : Fin r → ℕ}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band}
    {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {W : Work (t.p.map (embed G))}

theorem Band.Directed.trim_range {b : Band} {fw : Bool} (h : b.Directed fw)
    {x i : ℕ} (hx : Between b.port b.last x) (hi : Cross b.port x i) :
    b.lo ≤ i ∧ i < b.hi := by
  unfold Between at hx
  unfold Cross at hi
  cases fw <;> simp [Directed] at h <;> unfold Band.lo Band.hi <;> omega

theorem Band.Directed.inside {b : Band} {fw : Bool} (h : b.Directed fw)
    {x : ℕ} (hx : Between b.root b.port x) : x ∈ b.points := by
  unfold Between at hx
  rw [points,mem_Icc,lo,hi]
  cases fw <;> simp [Directed] at h <;> omega

theorem in_range_le {j : W.Index} {i : ℕ} (h : Clock.InRange (W.file.book.tags j) i) :
    i ≤ t.p.length := by
  obtain ⟨_,_,x,hx,_,hi⟩ := h
  exact hi.trans ((W.file.tag_le j x hx).trans (by rw [Walk.length_map]))

theorem outside_of_real {x : V ⊕ ℕ} (ex : ∃ w : V, w ∉ P ∧ x = .inl w) :
    x ∉ (t.p.map (embed G)).support := by
  obtain ⟨w,hw,rfl⟩ := ex
  rw [Walk.support_map]
  intro h
  obtain ⟨v,hv,e⟩ := List.mem_map.mp h
  obtain rfl := Sum.inl.inj e
  exact hw (t.verts.le (List.mem_toFinset.mpr hv))

namespace GateUse

theorem pool (h : GateUse S cs g) : g.parent ∈ S.pool := S.options _ h.valid

theorem shielded (hg : g ∈ uses) {x : V} (h : x ∈ S.area g.parent) :
    x ∈ shield S E uses := mem_union_right _ (mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,h⟩)

theorem no_cut (h : GateUse S cs g) (layout : Splice.Layout t.p.length cs)
    {x i : ℕ} (hx : Between (S.band g.parent).port (S.band g.parent).last x)
    (hi : Cross (S.band g.parent).port x i) : keep cs i := by
  obtain ⟨_,dir⟩ := S.aligned _ h.pool
  have low := dir.trim_range hx hi
  obtain ⟨c,hc,lc,rc,out⟩ := h.own
  intro e he
  by_cases same : e = c
  · subst e
    have dis := dir.no_trim hx hi
    rw [S.root g.parent h.pool] at dis
    unfold Cross at dis
    omega
  obtain ⟨a,b⟩ := out e he same
  have al := layout.alive_port h.start e he
  have hp := mem_Icc.mp (dir.cuts (show (S.band g.parent).port ∈ (S.band g.parent).cuts
    from by simp [Band.cuts]))
  have out' (j : ℕ) (hj : t.p.getVert j ∉ S.area g.parent) :
      j < (S.band g.parent).lo ∨ (S.band g.parent).hi < j := by
    by_contra! inband
    exact hj (S.held g.parent h.pool (t.mem_span.mpr ⟨j,inband.1,inband.2,rfl⟩))
  have a' := out' _ a
  have b' := out' _ b
  omega

theorem clear_ends (h : GateUse S cs g) {i : ℕ}
    (mem : t.p.getVert i ∈ S.area g.parent)
    (off : i ∉ (S.band g.parent).points) :
    ∀ c ∈ cs, i ≠ c.lo ∧ i ≠ c.hi := by
  obtain ⟨_,dir⟩ := S.aligned _ h.pool
  obtain ⟨c,_,lc,rc,out⟩ := h.own
  intro e he
  by_cases same : e = c
  · subst e
    have dis : ¬ Between (S.band g.parent).root (S.band g.parent).port i :=
      fun hi => off (dir.inside hi)
    rw [S.root g.parent h.pool] at dis
    unfold Between at dis
    omega
  · obtain ⟨a,b⟩ := out e he same
    exact ⟨fun eq => a (eq ▸ mem), fun eq => b (eq ▸ mem)⟩

theorem outside_older (h : GateUse S cs g) (sites : Selected t A E coords selected)
    {i : ℕ} (mem : t.p.getVert i ∈ S.area g.parent) :
    ∀ b ∈ selected, ¬ Between b.root b.port i := by
  intro b hb hi
  exact disjoint_left.mp (S.away g.parent h.pool) mem
    (mem_union_right _ (mem_sdiff.mp (sites.covers hb hi)).1)

theorem supply_apart {f : Gate} {U : Work (t.p.map (embed G))}
    (h : GateUse S cs g) (k : GateUse S cs f)
    (r : Registered t (S.band g.parent) (S.area g.parent) g.gate cap W)
    (s : Registered t (S.band f.parent) (S.area f.parent) f.gate cap U)
    (ne : g.letter ≠ f.letter ∧ g.parent ≠ f.parent) :
    Batch.Apart t (g.letter+1,W) (f.letter+1,U) := by
  have different := disjoint_left.mp (S.separate _ h.pool _ k.pool ne.2)
  refine ⟨by exact fun e => ne.1 (Nat.add_right_cancel e),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz gz
    obtain ⟨x,hx,_,rfl⟩ := r.exterior _ hz
    obtain ⟨y,hy,_,e⟩ := s.exterior _ gz
    exact different hx ((Sum.inl.inj e).symm ▸ hy)
  · intro i hi h'
    have mem := (s.rail i h').2
    rcases hi with hi | hi
    · exact different (r.rail i hi).2 mem
    · have e := hi.trans r.stop
      exact (S.free _ _ h.valid).2 _ k.pool (e ▸ mem)

theorem loss_le (t : Track G P σ) (jobs : Batch t)
    (h : ∀ j ∈ jobs, Batch.cost t j ≤ cap) :
    (jobs.map (Batch.cost t)).sum ≤ jobs.length*cap := by
  have sub : ∀ x ∈ jobs.map (Batch.cost t), x ≤ cap := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact h j hj
  simpa using! List.sum_le_length_nsmul _ cap sub

end GateUse

end LargeTransversals.Upper.Search.Inherit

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

namespace LargeTransversals.Upper.Search.Inherit.Parents

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ M d cap r base j : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}
    {S : Step t D M d cap A B} {pos : Fin r → ℕ}
    {cs ds : List Cut} {U : Parents S pos E}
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

end LargeTransversals.Upper.Search.Inherit.Parents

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

namespace LargeTransversals.Upper.Search.Inherit.Parents.LaysOut

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {M cap j r base : ℕ}
    {A B : Frame z.t} {pos : Fin r → ℕ} {cs ds : List Cut}
    {S : Step z.t z.d.support.toFinset M z.d.length cap A B}
    {E : Finset V} {U : Parents S pos E}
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

end LargeTransversals.Upper.Search.Inherit.Parents.LaysOut

end

end
