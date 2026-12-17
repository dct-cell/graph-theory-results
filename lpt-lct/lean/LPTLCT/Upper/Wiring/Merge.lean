module

public import LPTLCT.Upper.Wiring.Pair

@[expose] public section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## Switching colors at the optional gaps

The rail adjacency makes the two lists of endpoint colors permutations.
A discrepancy at a gate can therefore not occur in just one direction.
-/

private theorem monotone_counts {A B : ι → Bool} (L : List ι)
    (subset : ∀ x ∈ L, A x = true → B x = true) :
    L.countP A ≤ L.countP B ∧
    (L.countP B ≤ L.countP A → ∀ x ∈ L, B x = true → A x = true) := by
  induction L with
  | nil => simp
  | cons v tail ih =>
    obtain ⟨le,eq⟩ := ih (fun x h => subset x (mem_cons.mpr (Or.inr h)))
    have hh := subset v (mem_cons_self ..)
    rw [countP_cons,countP_cons]
    have point : A v = true → B v = true := hh
    constructor
    · cases av : A v <;> cases bv : B v <;> simp [av,bv] at point ⊢ <;> omega
    · intro bound x hx h
      rcases mem_cons.mp hx with rfl | ht
      · by_contra no
        simp only [h,ite_true,no,ite_false] at bound
        omega
      · apply eq _ x ht h
        cases av : A v <;> cases bv : B v <;> simp [av,bv] at point bound <;> omega

private theorem counts_eq {L : List ι} {w : ι → ℕ × ℕ} {f : ℕ → Bool}
    (hf : Plain (Rails (L.map w)) f) (c : Bool) :
    L.countP (fun x => f (w x).2 == c) = L.countP (fun x => f (w x).1 == c) := by
  have he := hf.maps
  unfold Rails at he
  rw [map_fst_zip (by simp),map_snd_zip (by simp)] at he
  have h := congrArg (fun xs : List Bool => xs.countP (fun y => y == c)) he
  simp only [countP_map,(rotate_perm _ _).countP_eq] at h
  exact h

theorem slot_color {j t : ℕ} {f : ℕ → Bool} {c : Bool → Bool} (h : AtBank t f c j)
    (r : Rank t) (π : Step j t) (l : Fin j) (b : Bool) (i : Fin t) :
    f (slotWord r π l b i).2 = c b := by
  unfold slotWord
  split
  · exact h ⟨l.val+1,by assumption⟩ b i
  · exact h l b ((π l b).symm i)

private theorem common_color {j t : ℕ} (hj : 0 < j)
    (O : Order j t) (r : Rank t) (w : Step j t × Flips t)
    (f : ℕ → Bool) (c : Bool → Bool)
    (hf : Plain (Rails (O.line.map (trial O r w))) f)
    (same : ∀ a b, Switch O a b → f a = f b) (bank : AtBank t f c j)
    (eq : c false = c true) :
    ∀ x ∈ O.line, f (trial O r w x).2 = c false := by
  have role (b : Bool) : c b = c false := by cases b <;> simp [eq]
  have gate (b : Bool) (i : Fin t) :
      f (trial O r w (.gate b i)).2 = c false :=
    (bank ⟨0,hj⟩ b i).trans (role b)
  have slot (l : Fin j) (b : Bool) (i : Fin t) :
      f (trial O r w (.slot l b i)).2 = c false :=
    (slot_color bank r w.1 l b i).trans (role b)
  let a := fun x => f (trial O r w x).2 == c false
  let b := fun x => f (trial O r w x).1 == c false
  have sub : ∀ x ∈ O.line, b x = true → a x = true := by
    intro x hx hp
    apply beq_iff_eq.mpr
    cases x with
    | gate e i => exact gate e i
    | slot l e i => exact slot l e i
    | gap i =>
      have he : O.has i = true := (O.mem _).mp hx
      have ht : f (trial O r w (.gap i)).2 = f (trial O r w (.gap i)).1 :=
        same _ _ (Or.inr ⟨i,!(w.2 i),w.2 i,he,rfl,rfl⟩)
      exact ht.trans (beq_iff_eq.mp hp)
  have le : O.line.countP a ≤ O.line.countP b := (counts_eq hf (c false)).le
  have rev := (monotone_counts O.line sub).2 le
  intro x _
  cases x with
  | gate e i => exact gate e i
  | slot l e i => exact slot l e i
  | gap i =>
    have he := rev (.gate (!(w.2 i)) i) ((O.mem _).mpr trivial)
      (beq_iff_eq.mpr (gate _ _))
    exact beq_iff_eq.mp he

/-- When the rails allow a nonconstant coloring, the assigned role
colors must differ. -/
theorem distinctRoles : DistinctRoles := by
  intro j t hj _ O r w f c hf same bank split eq
  have all := constantOfSnd hf (c false) (common_color hj O r w f c hf same bank eq)
  obtain ⟨x,hx,y,hy,ne⟩ := split
  exact ne ((all x hx).trans (all y hy).symm)

end LargeTransversals.Upper.Search.Wiring
