module

public import LPTLCT.Upper.Search.CountSelect

@[expose] public section

noncomputable section

/-!
# The clearance charges in the finite search budget

The first estimate concerns every label, even a retired one. For the
second estimate take just the incidences not already covered by a common
terminal or by a protected prefix. A nonstopping contact is an actual
endpoint of some occupied range of a different label.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset SimpleGraph Grow _root_.LargeTransversals.Upper.Search.Count

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {pool : Finset ℕ} {d i x : ℕ}

theorem private_cost {Q : Points} (budget : Budget C F B r)
    (labels : ∀ e ∈ Q, e.1 ∈ C.labels) : cost Q B.walls ≤ r.obstacles := by
  have sub : Q.image Prod.fst ⊆ C.labels := by
    intro a ha
    obtain ⟨e,h,rfl⟩ := mem_image.mp ha
    exact labels _ h
  exact (sum_le_sum_of_subset sub).trans budget.obstacles

theorem slots_rate (budget : Budget C F B r) (test : Tests A B r) :
    A.slots.card ≤ r.slots := by
  have bd : ∀ e ∈ A.points, e.2 ≤ t.p.length ∧ e.2 ∉ B.walls e.1 := by
    rintro ⟨a,y⟩ h
    obtain ⟨ha,hy⟩ := State.mem_points.mp h
    obtain ⟨le,hv,_,eq⟩ := State.mem_coords.mp hy
    have free := (test.safe.valid _ hv).2.2.1.2
    rw [eq] at free
    exact ⟨le,fun w => free (budget.forbidden _ ha _ w)⟩
  have fee : cost A.points B.walls ≤ r.obstacles := by
    apply private_cost budget
    rintro ⟨a,y⟩ h
    exact (State.mem_points.mp h).1
  have h := slots_le budget.convex bd (fun _ _ _ => State.points_unique)
    test.split test.safe.noTriple
  rw [pairs_slots,pairs_occupied] at h
  exact h.trans (Nat.add_le_add
    (Nat.add_le_add test.occupied (card_biUnion_le.trans budget.obstacles))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.add_le_add test.occupied fee))
      (Nat.add_le_add_right (Nat.log_mono_right budget.length) 1)))

theorem endpoint_of_no_bracket {W : Finset ℕ} (hx : x ∈ W)
    (bare : ∀ l ∈ W, ∀ u ∈ W, l < x → x < u → False) :
    x = Clock.low W ∨ x = Clock.high W := by
  have ne : W.Nonempty := ⟨x,hx⟩
  rw [Clock.low, Clock.high, dite_eq_left ne, dite_eq_left ne]
  rcases (min'_le W _ hx).eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr ((le_max' W _ hx).eq_or_lt.resolve_right
    (bare _ (min'_mem W ne) _ (max'_mem W ne) h))

omit [Fintype V] in
theorem contact_on_tip (test : Tests A B r) (hd : d < C.T) (hc : (i,x) ∈ A.contacts d)
    (hn : t.p.getVert x ∉ C.stop) :
    x ∈ C.labels.biUnion (tips A.points C.slot) := by
  obtain ⟨le,_,alt⟩ := (State.mem_contacts.mp hc).2
  have owned := (alt.resolve_left hn).1
  obtain ⟨outside,bare⟩ := test.safe.contact_tip d hd i x hc hn
  let a := A.owner (t.p.getVert x)
  have ha : a ∈ C.labels := (test.safe.valid _ owned).1
  have tag : x ∈ A.tags a (C.slot x) :=
    State.mem_tags.mpr ⟨State.mem_coords.mpr ⟨le,owned,outside,rfl⟩,rfl⟩
  have tip := endpoint_of_no_bracket tag bare
  have mem : (a,C.slot x) ∈ pairs A.points C.slot := by
    rw [pairs_slots]
    exact State.mem_slots.mpr ⟨ha,_,tag⟩
  refine mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
    ⟨(a,C.slot x),mem_filter.mpr ⟨mem,rfl⟩,?_⟩⟩
  simpa only [mem_insert,mem_singleton,fiber_points A ha] using tip

theorem contact_off_own_tips (budget : Budget C F B r) (test : Tests A B r)
    (hc : (i,x) ∈ A.contacts d) : x ∉ extend A.points C.slot B.walls i := by
  obtain ⟨active,_,⟨_,offer⟩,alt⟩ := State.mem_contacts.mp hc
  have label := (State.mem_active.mp active).1
  have clean : x ∉ B.walls i :=
    fun w => offer.2.2.2.2.2 (budget.forbidden i label x w)
  rw [mem_extend_points A label]
  rintro (h | ⟨s,hs,e⟩)
  · exact clean h
  have mem : x ∈ A.tags i s := by
    rcases e with e | e
    · rw [e, Clock.low, dite_eq_left hs]
      exact min'_mem _ _
    · rw [e, Clock.high, dite_eq_left hs]
      exact max'_mem _ _
  obtain ⟨_,owned,_,eq⟩ := State.mem_coords.mp (State.mem_tags.mp mem).1
  exact (alt.resolve_left (test.safe.valid _ owned).2.1).2 eq

theorem ordinary_positions (budget : Budget C F B r) (test : Tests A B r)
    (hd : d < C.T) (pool : Finset ℕ) :
    ((others (A.contacts d) C.block B pool).image Prod.snd).card ≤ r.wall + 2 * r.slots := by
  have sub : (others (A.contacts d) C.block B pool).image Prod.snd ⊆
      stopped C B ∪ C.labels.biUnion (tips A.points C.slot) := by
    intro x hx
    obtain ⟨⟨i,y⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h,_,b⟩ := mem_filter.mp hy
    by_cases hn : t.p.getVert y ∈ C.stop
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Iic.mpr (State.mem_contacts.mp h).2.1,hn,b⟩)
    · exact mem_union_right _ (contact_on_tip test hd h hn)
  have count := all_tips_le A.points C.slot C.labels
  rw [pairs_slots] at count
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add budget.walls (count.trans (Nat.mul_le_mul_left 2 (slots_rate budget test)))))

theorem ordinary_rate (budget : Budget C F B r) (test : Tests A B r) (hd : d < C.T)
    (cap : Capture (A.contacts d) C.block B r pool) :
    (others (A.contacts d) C.block B pool).card ≤ r.ordinary := by
  let Q := others (A.contacts d) C.block B pool
  have sub : Q ⊆ A.contacts d := filter_subset _ _
  have bd : ∀ e ∈ Q, e.2 ≤ t.p.length ∧ e.2 ∉ extend A.points C.slot B.walls e.1 := by
    rintro ⟨a,y⟩ h
    exact ⟨(State.mem_contacts.mp (sub h)).2.1,contact_off_own_tips budget test (sub h)⟩
  have fee : cost Q B.walls ≤ r.obstacles := by
    apply private_cost budget
    rintro ⟨a,y⟩ h
    exact (State.mem_active.mp (State.mem_contacts.mp (sub h)).1).1
  have extended := cost_extend A.points Q C.slot B.walls
  rw [pairs_slots] at extended
  have charged := extended.trans (Nat.add_le_add fee (Nat.mul_le_mul_left 2
    (slots_rate budget test)))
  exact (contacts_le budget.convex bd ((test.safe.noDouble d hd).subset sub)).trans
    (Nat.add_le_add (ordinary_positions budget test hd pool)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add cap.others charged))
        (Nat.add_le_add_right (Nat.log_mono_right budget.length) 1)))

end LargeTransversals.Upper.Search.Clear

end
