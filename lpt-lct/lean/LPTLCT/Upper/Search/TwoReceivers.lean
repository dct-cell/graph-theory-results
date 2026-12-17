module

public import LPTLCT.Upper.Search.PatternTable

/-!
# Two receivers force one circuit

An increasing pair in a column suffices. Otherwise choose four rows
alternately in the two columns. The two comparisons of consecutive
detour ranks agree, so the outside pairing on the cycle joins the two
open tracks. The possible orders are the six shuffles of two ordered
pairs and their reversals.
-/

@[expose] public section
namespace LargeTransversals.Upper.Search.Pattern

/-- Only the order of the detour ends on the old cycle varies. -/
private abbrev Verified (z : Plan) : Prop :=
  (z.chosen.length = 2 ∨ z.chosen.length = 4) ∧
  z.chosen.Pairwise (fun a b => a.1 < b.1) ∧ z.parents = z.chosen ∧
  z.detours.Perm z.chosen ∧ (endsOf z.receivers).Perm z.chosen ∧
  (z.receivers.all fun q => q.1.2 == q.2.2) = true ∧
  z.receivers.Pairwise (fun a b => a.1.2 < b.1.2) ∧
  check (z.word .initial) 4 = true

variable {y t d : Matrix}

private theorem certify (arr : Layout.initial.Arranged y y t) (z : Plan)
    (test : Verified z)
    (sorted : z.detours.Pairwise (fun a b => atEntry d a < atEntry d b))
    (forward : ∀ q ∈ z.receivers, atEntry t q.1 < atEntry t q.2) :
    ∃ p : Plan, p.Good .initial y y d t := by
  obtain ⟨size,rows,eq,rank,receive,same,blocks,circuit⟩ := test
  simp only [List.all_eq_true,beq_iff_eq] at same
  have v : z.Valid :=
    ⟨size.imp_right Or.inl,rows,by rw [eq],rank,receive,same,blocks⟩
  have order : z.parents.Pairwise (fun a b => atEntry y a < atEntry y b) := by
    rw [eq]
    exact rows.imp fun h => arr.gates _ _ h _ _
  exact ⟨z,v,order,sorted,forward,v.ordered arr order,check_sound circuit⟩

private def pair (a : Fin 2) (forward : Bool) : Plan :=
  let p : Entry := (0,a)
  let q : Entry := (1,a)
  ⟨[p,q],[p,q],if forward then [p,q] else [q,p],[(p,q)]⟩

private instance (z : Plan) : Decidable (Verified z) := by unfold Verified; infer_instance

private theorem pair_check (a : Fin 2) (b : Bool) : Verified (pair a b) := by
  have test : ∀ a : Fin 2, ∀ b, Verified (pair a b) := by decide
  exact test a b

private theorem increasing (arr : Layout.initial.Arranged y y t) (a : Fin 2)
    (inc : t 0 a < t 1 a) (ne : d 0 a ≠ d 1 a) :
    ∃ p : Plan, p.Good .initial y y d t := by
  rcases lt_or_gt_of_ne ne with h|h
  · apply certify arr _ (pair_check a true) <;> simp [pair,atEntry,inc,h]
  · apply certify arr _ (pair_check a false) <;> simp [pair,atEntry,inc,h]

private abbrev a₀ : Entry := (0,0)
private abbrev a₁ : Entry := (1,1)
private abbrev a₂ : Entry := (2,0)
private abbrev a₃ : Entry := (3,1)

private def four (l : List Entry) : Plan :=
  let chosen := [a₀,a₁,a₂,a₃]
  ⟨chosen,chosen,l,[(a₂,a₀),(a₃,a₁)]⟩

private def shuffles (a b c d : Entry) : List (List Entry) :=
  [[a,b,c,d],[a,c,b,d],[a,c,d,b],[c,d,a,b],[c,a,d,b],[c,a,b,d]]

private def orders : List (List Entry) :=
  shuffles a₀ a₁ a₂ a₃ ++ shuffles a₁ a₀ a₃ a₂

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem four_check : ∀ l ∈ orders, Verified (four l) := by
  have h : (orders.all fun l => decide (Verified (four l))) = true := by decide
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

private theorem shuffle {a b c e : Entry}
    (ab : atEntry d a < atEntry d b) (ce : atEntry d c < atEntry d e)
    (ac : atEntry d a ≠ atEntry d c) (ae : atEntry d a ≠ atEntry d e)
    (bc : atEntry d b ≠ atEntry d c) (be : atEntry d b ≠ atEntry d e) :
    ∃ l ∈ shuffles a b c e, l.Pairwise (fun x y => atEntry d x < atEntry d y) := by
  simp [shuffles,List.pairwise_cons]
  omega

private theorem alternating (arr : Layout.initial.Arranged y y t)
    (left : t 2 0 < t 0 0) (right : t 3 1 < t 1 1)
    (ne : ∀ i j, i < j → ∀ a b, d i a ≠ d j b)
    (agree : d 0 0 < d 1 1 ↔ d 2 0 < d 3 1) :
    ∃ p : Plan, p.Good .initial y y d t := by
  have ok : ∃ l ∈ orders, l.Pairwise (fun a b => atEntry d a < atEntry d b) := by
    rcases lt_or_gt_of_ne (ne 0 1 (by decide) 0 1) with h|h
    · obtain ⟨l,hl,hs⟩ := shuffle (d := d) (a := a₀) (b := a₁) (c := a₂) (e := a₃)
        h (agree.mp h) (ne 0 2 (by decide) 0 0) (ne 0 3 (by decide) 0 1)
        (ne 1 2 (by decide) 1 0) (ne 1 3 (by decide) 1 1)
      exact ⟨l,List.mem_append_left _ hl,hs⟩
    · have hh := ne 2 3 (by decide) 0 1
      obtain ⟨l,hl,hs⟩ := shuffle (d := d) (a := a₁) (b := a₀) (c := a₃) (e := a₂)
        h (show d 3 1 < d 2 0 by omega) (ne 1 3 (by decide) 1 1) (ne 1 2 (by decide) 1 0)
        (ne 0 3 (by decide) 0 1) (ne 0 2 (by decide) 0 0)
      exact ⟨l,List.mem_append_right _ hl,hs⟩
  obtain ⟨l,hl,hs⟩ := ok
  refine certify arr _ (four_check l hl) hs ?_
  simp [four,atEntry,a₀,a₁,a₂,a₃,left,right]

theorem two_receivers (arr : Layout.initial.Arranged y y t)
    (ne : ∀ i j, i < j → ∀ a b, d i a ≠ d j b)
    (cases : (∃ a, t 0 a < t 1 a) ∨
      (t 2 0 < t 0 0 ∧ t 3 1 < t 1 1 ∧ (d 0 0 < d 1 1 ↔ d 2 0 < d 3 1))) :
    ∃ p : Plan, p.Good .initial y y d t := by
  rcases cases with ⟨a,h⟩|⟨h,k,eq⟩
  · exact increasing arr a h (ne 0 1 (by decide) a a)
  · exact alternating arr h k ne eq

end LargeTransversals.Upper.Search.Pattern
