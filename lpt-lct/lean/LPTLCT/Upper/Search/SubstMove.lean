module

public import LPTLCT.Upper.Search.InheritSupply
public import Mathlib.Data.List.OfFn

@[expose] public section

section

/-!
# Substitution at a rail

Insert one earlier cut for each exposed end, using a single intact rail.
The inherited pairing is connected to the new detours by the adjacent
exchange argument. No step increases the number of exposed ends.
-/

namespace LargeTransversals.Upper.Search.Subst

open Splice List

variable {α : Type*} {t : ℕ}

theorem insertion_left (e d : Fin t → α) (p r : Equiv.Perm (Fin t)) :
    (insertions e d p r).map Prod.fst = ofFn (d ∘ r) := by
  rw [insertions,map_ofFn]
  rfl

theorem insertion_right (e d : Fin t → α) (p r : Equiv.Perm (Fin t)) :
    (insertions e d p r).map Prod.snd = ofFn (e ∘ p) := by
  rw [insertions,map_ofFn]
  rfl

theorem insertion_letters (w : Word α) (e d : Fin t → α) (p r : Equiv.Perm (Fin t)) :
    (letters (w ++ insertions e d p r)).Perm ((letters w ++ ofFn e) ++ ofFn d) := by
  apply (letters_append_perm _ _).trans
  rw [append_assoc]
  apply (Perm.refl _).append
  rw [letters,insertion_left,insertion_right]
  exact perm_append_comm.trans ((permuted_list e p).append (permuted_list d r))

private theorem inserted_pairs [DecidableEq α] {w : Word α} {e d : Fin t → α}
    (hw : OpenWord w e) (hd : PairCount (ofFn d)) (fresh : ∀ i, d i ∉ letters w)
    (p r : Equiv.Perm (Fin t)) : PairCount (letters (w ++ insertions e d p r)) := by
  intro x hx
  have perm := insertion_letters w e d p r
  rw [perm.count_eq, count_append]
  by_cases hx' : x ∈ ofFn d
  · obtain ⟨i,rfl⟩ := mem_ofFn.mp hx'
    have no : d i ∉ letters w ++ ofFn e := by
      intro h
      rcases mem_append.mp h with h | h
      · exact fresh i h
      obtain ⟨j,hj⟩ := mem_ofFn.mp h
      exact fresh i (hj ▸ hw.mem j)
    rw [count_eq_zero_of_not_mem no, hd _ (mem_ofFn.mpr ⟨i,rfl⟩)]
  · rw [count_eq_zero_of_not_mem hx',
      hw.paired _ ((mem_append.mp (perm.mem_iff.mp hx)).resolve_right hx')]

private theorem between (a b : α) {f : α → Bool} {E D : Fin (t+1) → α}
    (h : Plain ((a :: ofFn E).zip (ofFn D ++ [b])) f) :
    f a = f (D 0) ∧ (∀ i : Fin t, f (E i.castSucc) = f (D i.succ)) ∧
      f (E (Fin.last t)) = f b := by
  have eq := h.maps
  rw [map_fst_zip (by simp), map_snd_zip (by simp), map_cons,
    map_append, map_ofFn, map_ofFn, ofFn_succ' (f ∘ E), concat_eq_append,
    ofFn_succ (f := f ∘ D), cons_append, cons.injEq] at eq
  obtain ⟨inside,last⟩ := append_inj eq.2 (by simp)
  exact ⟨eq.1,fun i => congrFun (ofFn_injective inside) i,(cons.inj last).1⟩

private theorem inherited {u : Word α} {a b : α} {w : Word α}
    {e d : Fin (t+1) → α} {p r : Equiv.Perm (Fin (t+1))}
    (opening : Rails w = u ++ [(a,b)])
    (first : component u (e (p (Fin.last t))) = component u a)
    {f : α → Bool} (inside : Plain u f)
    (along : Plain ((a :: ofFn (e ∘ p)).zip (ofFn (d ∘ r) ++ [b])) f) :
    Plain (Rails w) f ∧ f a = f b ∧
      ∀ i, f (e (p i)) = f (d (r (finRotate _ i))) := by
  obtain ⟨start,middle,last⟩ := between a b along
  have lead := inside.equal first
  have join : f a = f b := lead.symm.trans last
  refine ⟨?_,join,?_⟩
  · rw [opening]
    intro z hz
    rcases mem_append.mp hz with hz | hz
    · exact inside z hz
    · obtain rfl := mem_singleton.mp hz
      exact join
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [finRotate_last]
      exact lead.trans start
    | cast i =>
      have next : finRotate _ i.castSucc = i.succ := finRotate_of_lt i.isLt
      rw [next]
      exact middle i

private theorem finalize {w : Word α} [DecidableEq α] {e d : Fin (t+1) → α}
    (hw : OpenWord w e) (p r : Equiv.Perm (Fin (t+1)))
    {a b : α} {u : Word α} (opening : Rails w = u ++ [(a,b)])
    (after : Rails (w ++ insertions e d p r) =
      u ++ (a :: ofFn (e ∘ p)).zip (ofFn (d ∘ r) ++ [b]))
    (first : component u (e (p (Fin.last t))) = component u a)
    (one : ∀ f, Compatible (previous (component (Rails w) ∘ e) p) (d ∘ r) f →
      ∀ i l, f i = f l) :
    Connected (Rails (w ++ insertions e d p r)) := by
  apply (connected_iff _).mpr
  intro f color
  rw [after] at color
  have hi : Plain u f := fun _ h => color _ (mem_append.mpr (Or.inl h))
  have ha : Plain ((a :: ofFn (e ∘ p)).zip (ofFn (d ∘ r) ++ [b])) f :=
    fun _ h => color _ (mem_append.mpr (Or.inr h))
  obtain ⟨old,_,relation⟩ := inherited opening first hi ha
  let g (i) := f (d (r i))
  have pal (i) : f (e (p ((finRotate _).symm i))) = g i := by
    have h := relation ((finRotate _).symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h
  have eq : ∀ i j, g i = g j := by
    apply one
    constructor
    · intro i j h
      rw [← pal, ← pal]
      exact old.equal h
    · exact fun _ _ h => congrArg f h
  have known (i) : f (e i) = g 0 := by
    have h := (relation (p.symm i)).trans (eq _ 0)
    rw [p.apply_symm_apply] at h
    exact h
  have fixed (x) (hx : x ∈ letters (Rails (w ++ insertions e d p r))) : f x = g 0 := by
    have mem := (insertion_letters w e d p r).mem_iff.mp ((rails_perm_letters _).mem_iff.mp hx)
    rcases mem_append.mp mem with h | h
    · rcases mem_append.mp h with h | h
      · exact (hw.determined old (fun i j => (known i).trans (known j).symm)
          x h _ (hw.mem 0)).trans (known 0)
      obtain ⟨i,rfl⟩ := mem_ofFn.mp h
      exact known i
    · obtain ⟨i,rfl⟩ := mem_ofFn.mp h
      have h := eq (r.symm i) 0
      simpa only [g, r.apply_symm_apply] using h
  exact fun x hx y hy => (fixed x hx).trans (fixed y hy).symm

/-- Substitution at a rail for every positive even number of exposed ends. -/
theorem substitution : Substitution := by
  classical
  intro t N α β _ _ w e d pos ht hw hd fresh room x sep
  cases t with
  | zero => omega
  | succ t =>
    have non : w ≠ [] := by
      intro h
      have := hw.mem 0
      simp [h,letters] at this
    obtain ⟨u,a,b,opening,rest⟩ := split_rail non
    obtain ⟨first,reach⟩ := hw.end_at_opening pos opening
    obtain ⟨s,mono,hom⟩ := Ramsey.matrix room x
    have homog : Homogeneous (fun i => x (s i)) :=
      ⟨fun _ _ ne => sep _ _ (mono.injective.ne ne),hom⟩
    obtain ⟨p,r,rank,last,one⟩ := arrange homog ht hw.even_components
      (balanced_of_even (evenList_of_paired hd)) first
    refine ⟨s,p,r,mono,rank,inserted_pairs hw hd fresh p r,?_⟩
    have after := rest (insertions e d p r)
    rw [insertion_left, insertion_right] at after
    exact finalize hw p r opening after (by rw [last]; exact reach) one

end LargeTransversals.Upper.Search.Subst

end

section

/-!
# Moving the intact rail and naming the new detours

The cut list may be started at any point and read in either direction.
The labels for consecutive pairs rotated one place are precisely the
extreme pair and the consecutive interior pairs.
-/

namespace LargeTransversals.Upper.Search.Subst

open Splice List

variable {α : Type*} {t : ℕ} {w v : Word α} {e : Fin t → α}

/-- The extreme pair and the consecutive interior pairs, in rank order. -/
theorem dLetter_count (ht : t = 2 ∨ t = 4 ∨ t = 6) (base : ℕ) :
    PairCount (List.ofFn (Splice.dLetter base (r := t))) := by
  let key (i : Fin t) := ((i.val + 1) / 2) % (t / 2)
  have paired : PairCount (ofFn key) := by
    unfold PairCount
    dsimp only [key]
    rcases ht with rfl | rfl | rfl <;> decide
  let shift (x : ℕ) := base + x
  have inj : Function.Injective shift := fun _ _ h => Nat.add_left_cancel h
  change PairCount (ofFn (shift ∘ key))
  rw [← map_ofFn]
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  rw [count_map_of_injective _ _ inj]
  exact paired a ha

namespace OpenWord

variable [DecidableEq α]

private theorem transfer (hw : OpenWord w e) (perm : (letters v).Perm (letters w))
    (ok : ∀ q : α → α, Circuit (w.map (Prod.map q q)) → Circuit (v.map (Prod.map q q))) :
    OpenWord v e := by
  obtain ⟨q,hq,fiber⟩ := hw.closed
  exact ⟨hw.distinct,fun i => (perm.count_eq _).trans (hw.once i),
    q,ok q hq,fun _ ha _ hb => fiber _ (perm.mem_iff.mp ha) _ (perm.mem_iff.mp hb)⟩

theorem turn (hw : OpenWord (w ++ v) e) : OpenWord (v ++ w) e := by
  apply hw.transfer
  · simpa only [List.rotate_append_length_eq] using letters_rotate (w ++ v) w.length
  · intro q h
    rw [map_append] at h ⊢
    exact h.turn

theorem back (hw : OpenWord w e) : OpenWord (Splice.back w) e := by
  apply hw.transfer
  · rw [letters_back]
    exact reverse_perm _
  · intro q h
    have heq : (Splice.back w).map (Prod.map q q) =
        Splice.back (w.map (Prod.map q q)) := by
      simp only [Splice.back, map_map, map_reverse]
      rfl
    rw [heq]
    exact h.back

end OpenWord

end LargeTransversals.Upper.Search.Subst

end
