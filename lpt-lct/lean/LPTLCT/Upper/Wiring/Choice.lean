module

public import LPTLCT.Upper.Wiring.Merge

@[expose] public section

section

namespace LargeTransversals.Upper.Search.Wiring

open Splice Subst List

variable {ι Ω : Type*}

/-!
## The fixed-order pair of terminal gaps

The arc between the two gaps identifies the two free colors. The two
consecutive gates of each role then transmit that color to its parents.
-/

variable {j : ℕ}

private theorem common_free {f : ℕ → Bool} (a : Assign)
    (same : ∀ u v, TerminalSwitch j u v → f u = f v)
    (cross : f (2 * (a true 0).val + 1) = f (2 * (a false 1).val)) :
    ∀ (b : Bool) (i : Fin 2),
      f (2*i.val + b.toNat) = f (2 * (a false 1).val) := by
  intro b i
  have part (h : Fin 2) : f (2*i.val + b.toNat) = f (2*h.val + b.toNat) :=
    same _ _ (Or.inr ⟨b,i,h,rfl,rfl⟩)
  cases b
  · exact part (a false 1)
  · exact (part (a true 0)).trans cross

/-- At positive depth each bank also takes this common color, by the
rail between its two top gates. -/
theorem force_dual (anc : AncestorColor) (hj : 0 < j) (O : Order j 2)
    (ho : O.Terminals) (r : Rank 2) : Forced O.line (dual j r) (TerminalSwitch j) := by
  rintro ⟨π,a⟩ f hf same
  have freeEq := common_free a same (infix_color hf ho.2.1)
  obtain ⟨c,bank⟩ := anc hj (by decide) O r π _ (fun _ _ _ => rfl) f hf
    (fun _ _ hab => same _ _ (Or.inl hab))
  let col := f (2 * (a false 1).val)
  have role (b : Bool) : c b = col := by
    obtain ⟨i,h,_,pair⟩ := ho.2.2 b
    have middle : f (parentLetter 0 b i) = f (2*h.val + b.toNat) := infix_color hf pair
    exact (bank ⟨0,hj⟩ b i).symm.trans (middle.trans (freeEq b h))
  have snd : ∀ x ∈ O.line, f (dual j r (π,a) x).2 = col := by
    intro x _
    cases x with
    | gate b i => exact (bank ⟨0,hj⟩ b i).trans (role b)
    | slot l b i => exact (slot_color bank r π l b i).trans (role b)
    | gap i => exact freeEq true (a true i)
  have all := constantOfSnd hf col snd
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

/-- At depth zero the gate positives already carry free letters, so
there is no ancestor step. -/
theorem force_root (O : Order 0 2) (ho : O.Terminals) (r : Rank 2) :
    Forced O.line (rootWord r) (TerminalSwitch 0) := by
  intro a f hf same
  have freeEq := common_free a same (infix_color hf ho.2.1)
  let col := f (2 * (a false 1).val)
  have snd : ∀ x ∈ O.line, f (rootWord r a x).2 = col := by
    intro x _
    cases x with
    | gate b i => exact freeEq b i
    | slot l _ _ => exact Fin.elim0 l
    | gap i => exact freeEq true (a true i)
  have all := constantOfSnd hf col snd
  exact fun x hx y hy => (all x hx).trans (all y hy).symm

end LargeTransversals.Upper.Search.Wiring

end

section

/-! # The two colors of the ancestor banks -/

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical

variable {j t : ℕ}

theorem ofFn_infix_pair {ι : Type*} (g : Fin t → ι)
    (i q : Fin t) (ord : q.val = i.val+1) : List.IsInfix [g i,g q] (List.ofFn g) := by
  rw [List.infix_iff_getElem?]
  refine ⟨i.val,by simp; omega,?_⟩
  intro n hn
  simp only [List.length_cons,List.length_nil] at hn
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn]
  interval_cases n
  · simp only [List.getElem_cons_zero,Nat.zero_add]
  · simp only [List.getElem_cons_succ,List.getElem_cons_zero]
    exact congrArg (fun a => some (g a)) (Fin.ext (by dsimp; omega))

theorem slot_color_pair {O : Order j t} {r : Rank t} {π : Step j t}
    {w : Index j t → ℕ × ℕ} {f : ℕ → Bool}
    (hf : Plain (Rails (O.line.map w)) f)
    (sub : ∀ l b i, w (.slot l b i) = slotWord r π l b i)
    (l : Fin j) (b : Bool) (i q : Fin t) (ord : q.val = i.val+1) :
    f (slotWord r π l b i).2 = f (slotWord r π l b q).1 := by
  have adj := (ofFn_infix_pair (Index.slot l b) i q ord).trans (O.strip l b)
  simpa only [sub] using infix_color hf adj

/-- Along a non-root block the first positive port and the next negative
port meet by one rail. The two banks on opposite sides therefore have
the same color. -/
theorem ancestorColor : AncestorColor := by
  intro j t hj ht O r π w sub f hf bank
  let i₀ : Fin t := ⟨0,by omega⟩
  let i₁ : Fin t := ⟨1,by omega⟩
  let c : Bool → Bool := fun b => f (parentLetter 0 b i₀)
  have all : ∀ n : ℕ, n < j → ∀ b (i : Fin t), f (parentLetter n b i) = c b := by
    intro n
    induction n with
    | zero =>
      intro _ b i
      exact bank _ _ ⟨⟨0,hj⟩,b,i,i₀,rfl,rfl⟩
    | succ n ih =>
      intro hn b i
      let l : Fin j := ⟨n,by omega⟩
      have link := slot_color_pair hf sub l b i₀ i₁ rfl
      have h : l.val+1 < j := hn
      simp only [slotWord,h,ite_true] at link
      exact (bank _ _ ⟨⟨n+1,hn⟩,b,i,i₀,rfl,rfl⟩).trans
        (link.trans (ih (by omega) b _))
  exact ⟨c,fun l => all l.val l.isLt⟩

/-- Every non-gap positive incidence carries its own role color. -/
theorem role_positive (hj : 0 < j) {O : Order j t} {r : Rank t}
    {w : Step j t × Flips t} {f : ℕ → Bool} {c : Bool → Bool}
    (banks : AtBank t f c j) {a : Index j t} {b : Bool}
    (h : a.role = some b) : f (trial O r w a).2 = c b := by
  cases a with
  | gate u i =>
    obtain rfl : u = b := Option.some.inj h
    exact banks ⟨0,hj⟩ u i
  | slot l u i =>
    obtain rfl : u = b := Option.some.inj h
    simp only [trial,word,slotWord]
    split
    next h => exact banks ⟨l.val+1,h⟩ u i
    next _ => exact banks l u _
  | gap => cases h

/-- A gap transmits a color unchanged. -/
theorem neutral_gap {O : Order j t} {r : Rank t}
    {w : Step j t × Flips t} {f : ℕ → Bool}
    (sw : ∀ a b, Switch O a b → f a = f b) {z : Index j t}
    (mem : z ∈ O.line) (h : z.role = none) :
    f (trial O r w z).1 = f (trial O r w z).2 := by
  cases z with
  | gate => cases h
  | slot => cases h
  | gap i =>
    have on : O.has i = true := (O.mem _).mp mem
    exact sw _ _ (Or.inr ⟨i,w.2 i,!(w.2 i),on,rfl,rfl⟩)

end LargeTransversals.Upper.Search.Wiring

end

section

/-! # The exceptional root color after a string of gaps -/

namespace LargeTransversals.Upper.Search.Wiring
open Splice Subst List
open scoped Classical

variable {j t : ℕ}

/-- Collapse any run of intermediate cuts whose two ports agree. -/
theorem rails_skip {ι : Type*} {w : ι → ℕ × ℕ} {f : ℕ → Bool}
    {a b : ι} {middle tail : List ι}
    (hf : Plain (Rails (((a :: middle) ++ b :: tail).map w)) f)
    (skip : ∀ z ∈ middle, f (w z).1 = f (w z).2) :
    f (w a).2 = f (w b).1 := by
  induction middle generalizing a tail with
  | nil => exact infix_color hf ⟨[],tail,rfl⟩
  | cons z middle ih =>
    have first : f (w a).2 = f (w z).1 :=
      infix_color hf ⟨[],middle ++ b :: tail,rfl⟩
    have rot : Plain (Rails (((z :: middle) ++ b :: (tail ++ [a])).map w)) f := by
      have same : Plain (Rails (([a] ++ ((z :: middle) ++ b :: tail)).map w)) f := hf
      simpa only [List.append_assoc,List.cons_append] using color_rotate same
    exact first.trans ((skip _ List.mem_cons_self).trans
      (ih rot (fun u hu => skip _ (List.mem_cons_of_mem _ hu))))

theorem Before.color (hj : 0 < j) {O : Order j t} {r : Rank t}
    {w : Step j t × Flips t} {f : ℕ → Bool} {c : Bool → Bool}
    {x : Index j t} {b : Bool} (h : Before O x b)
    (hf : Plain (Rails (O.line.map (trial O r w))) f)
    (sw : ∀ a b, Switch O a b → f a = f b) (banks : AtBank t f c j) :
    f (trial O r w x).1 = c b := by
  obtain ⟨left,right,pre,post,y,line,eq,role,none⟩ := h
  have post_mem : ∀ z ∈ post, z ∈ O.line := by
    intro z hz
    have middle : z ∈ right ++ left := by
      rw [eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
    rw [line]
    rcases List.mem_append.mp middle with h | h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · exact List.mem_append_left _ h
  have target : f (trial O r w y).2 = c b := role_positive hj banks role
  rw [line] at hf
  have rot := color_rotate hf
  rw [List.cons_append,eq,← List.cons_append] at rot
  have final : Plain (Rails (((y :: post) ++ x :: pre).map (trial O r w))) f :=
    color_rotate rot
  have equal := rails_skip final (fun z hz => neutral_gap sw (post_mem z hz) (none z hz))
  exact equal.symm.trans target

/-- Every root slot except the first inherits the positive color of
the preceding slot in the same role. The first sees the previous role
in the cyclic order with gaps suppressed. -/
theorem rootColor : RootColor := by
  intro j t hj ht O r w f c hf sw banks p prev b i
  have last : ¬ (bot hj).val+1 < j := by unfold bot; dsimp; omega
  by_cases first : i.val = 0
  · rw [ite_eq_left first]
    have eq : i = ⟨0,ht⟩ := Fin.ext first
    obtain h := (prev b).color hj hf sw banks
    rw [eq]
    simpa only [rootIndex,trial,word,slotWord,ite_eq_right last] using h
  · rw [ite_eq_right first]
    let a : Fin t := ⟨i.val-1,by omega⟩
    have ord : i.val = a.val+1 := by unfold a; dsimp; omega
    have link := slot_color_pair (π := w.1) (r := r) hf (fun _ _ _ => rfl)
      (bot hj) b a i ord
    simp only [slotWord,ite_eq_right last] at link
    exact link.symm.trans (banks (bot hj) b ((w.1 (bot hj) b).symm a))

end LargeTransversals.Upper.Search.Wiring

end
