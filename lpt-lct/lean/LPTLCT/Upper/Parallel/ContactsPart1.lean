module

public import LPTLCT.Upper.Parallel.Panels
public import LPTLCT.Upper.Sectors.TerminalPart2

@[expose] public section

section

noncomputable section

/-!
# Contact tests within the active groups of a panel

The same physical labels and contacts are tested in all panels. The
two groups of a matching must be compatible in a single fixed panel.
-/

namespace LargeTransversals.Upper.Poly.Contacts

open Finset Cube
variable {k j : ℕ} {α : Type*}

def atPanel (A : Panel j) (E : Terminal.Table) : Terminal.Table := by
  classical
  exact E.filter (fun e => A.Active (A.group e.1))

def total (A : Atlas k j) (E : Terminal.Table) : ℕ :=
  ∑ w, (Terminal.cells (atPanel (A w) E) (A w).group).card

def NoMatch (A : Panel j) (R : α → ℕ → Prop) (r : ℕ) : Prop :=
  ∀ a b, a ≠ b → A.Compatible a b → ∀ (x : Fin r → α) (i l : Fin r → ℕ),
    Function.Injective x → Function.Injective i → Function.Injective l →
      (∀ t, R (x t) (i t) ∧ R (x t) (l t) ∧ A.group (i t) = a ∧ A.group (l t) = b) → False

structure Controlled (A : Panel j) (R : α → ℕ → Prop) (r : ℕ) : Prop where
  same : ∀ x i l, R x i → R x l → A.group i = A.group l → A.Active (A.group i) → i = l
  small : NoMatch A R r

variable {A : Panel j} {E F : Terminal.Table} {i x : ℕ} {e : ℕ × ℕ}

theorem mem_atPanel : e ∈ atPanel A E ↔ e ∈ E ∧ A.Active (A.group e.1) := by
  classical
  exact mem_filter

theorem atPanel_sub (A : Panel j) (E : Terminal.Table) : atPanel A E ⊆ E :=
  fun _ h => (mem_atPanel.mp h).1

theorem atPanel_mono (A : Panel j) (h : E ⊆ F) : atPanel A E ⊆ atPanel A F :=
  fun _ m => mem_atPanel.mpr ((mem_atPanel.mp m).imp_left fun e => h e)

end LargeTransversals.Upper.Poly.Contacts

end

end

section

noncomputable section

/-!
# One maximal matching for a compatible pair in a single panel

Only the two groups of this test can supply its triples. This permits
using the ordinary matching cover without requiring compatibility of
any other groups in the panel.
-/

namespace LargeTransversals.Upper.Poly.Contacts
open Finset Search Cube

variable {α : Type*} {k j r : ℕ} {R : α → ℕ → Prop} {A : Panel j}
    {P : Atlas k j} {Y L : Finset ℕ}

theorem panel_pos (k : ℕ) : 0 < panels k :=
  panels_pos k

theorem exists_pass {f : Index k → Prop} (few : 8*Atlas.errors k f ≤ panels k) :
    ∃ w, ¬ f w := by
  classical
  by_contra! all
  have eq : Atlas.errors k f = panels k := by
    rw [Atlas.errors,filter_eq_self.mpr (fun w _ => all w),card_univ,Fintype.card_fin]
  have := panel_pos k
  omega

theorem active (pl : Atlas.Plenty P Y) {i : ℕ} (hi : i ∈ Y) :
    ∃ w, (P w).Active ((P w).group i) := by
  obtain ⟨w,good⟩ := exists_pass (pl.many i hi)
  exact ⟨w,not_not.mp good⟩

theorem together (pl : Atlas.Plenty P Y) {i l : ℕ} (hi : i ∈ Y) (hl : l ∈ Y)
    (ne : i ≠ l) : ∃ w, (P w).Good i l := by
  obtain ⟨w,good⟩ := exists_pass (pl.pairs i hi l hl ne)
  exact ⟨w,not_not.mp good⟩

theorem restrict (pl : Atlas.Plenty P Y) (sub : L ⊆ Y) : Atlas.Plenty P L :=
  ⟨fun _ m => pl.many _ (sub m),fun _ m _ n => pl.pairs _ (sub m) _ (sub n)⟩

theorem size_mono (P : Atlas k j) (sub : L ⊆ Y) : Atlas.size P L ≤ Atlas.size P Y :=
  sum_le_sum fun w _ => card_le_card (image_mono (P w).group sub)

theorem size_sq (P : Atlas k j) (Y : Finset ℕ) :
    (∑ w, (Y.image (P w).group).card ^ 2) ≤ (Atlas.size P Y)^2 := by
  rw [pow_two,Atlas.size, sum_mul]
  apply sum_le_sum
  intro w _
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (single_le_sum (f := fun w => (Y.image (P w).group).card)
    (fun _ _ => Nat.zero_le _) (mem_univ w))

theorem NoMatch.local_pair (no : NoMatch A R r) (pos : 0 < r)
    {a b : ℕ} (ok : A.Compatible a b) :
    Bisect.NoMatching (fun x i => R x i ∧ (A.group i = a ∨ A.group i = b)) A.group r := by
  intro u v ne x i l hx hi hl data
  let z : Fin r := ⟨0,pos⟩
  have ug : u = a ∨ u = b := (data z).2.2.1 ▸ (data z).1.2
  have vg : v = a ∨ v = b := (data z).2.2.2 ▸ (data z).2.1.2
  have compatible : A.Compatible u v := by
    rcases ug with e | e <;> rcases vg with f | f
    · exact (ne (e.trans f.symm)).elim
    · rwa [e,f]
    · rw [e,f]; exact ok.symm
    · exact (ne (e.trans f.symm)).elim
  exact no u v ne compatible x i l hx hi hl
    (fun t => ⟨(data t).1.1,(data t).2.1.1,(data t).2.2⟩)

variable [DecidableEq α]

theorem NoMatch.pair_cover (no : NoMatch A R r) (pos : 0 < r)
    (Y : Finset ℕ) (sites : Finset α) (a b : ℕ) :
    ∃ D ⊆ Y, ∃ B ⊆ sites, D.card ≤ 2*r ∧ B.card ≤ r ∧
      ∀ x ∈ sites, ∀ i ∈ Y, ∀ l ∈ Y, R x i → R x l →
        A.group i = a → A.group l = b → a ≠ b → A.Compatible a b →
        i ∉ D → l ∉ D → x ∈ B := by
  by_cases ok : A.Compatible a b
  · obtain ⟨D,sub,B,small,d,b',hit⟩ := (no.local_pair pos ok).cover Y sites a b
    exact ⟨D,sub,B,small,d,b',fun x hx i hi l hl ri rl e f ne _ =>
      hit x hx i hi l hl ⟨ri,Or.inl e⟩ ⟨rl,Or.inr f⟩ e f ne⟩
  · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp,by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ bad => False.elim (ok bad)⟩

/-- Incompatible pairs contribute empty covers. A site outside the
exceptional set cannot serve two different labels of a compatible pair. -/
theorem Controlled.cover (c : Controlled A R r) (pos : 0 < r)
    (Y : Finset ℕ) (sites : Finset α) :
    ∃ D ⊆ Y, ∃ B ⊆ sites, D.card ≤ 2*r*(Y.image A.group).card^2 ∧
      B.card ≤ r*(Y.image A.group).card^2 ∧
      ∀ x ∈ sites, ∀ i ∈ Y, ∀ l ∈ Y, R x i → R x l →
        A.Good i l → i ∉ D → l ∉ D → x ∉ B → i = l := by
  choose del dl exc ex rate using c.small.pair_cover pos Y sites
  let groups := Y.image A.group
  let pairs := groups ×ˢ groups
  let D := pairs.biUnion (fun p => del p.1 p.2)
  let B := pairs.biUnion (fun p => exc p.1 p.2)
  have pairs_eq : pairs.card = groups.card^2 := by rw [pow_two]; exact card_product _ _
  refine ⟨D,?_,B,?_,?_,?_,?_⟩
  · intro i h
    obtain ⟨p,_,m⟩ := mem_biUnion.mp h
    exact dl _ _ m
  · intro x h
    obtain ⟨p,_,m⟩ := mem_biUnion.mp h
    exact ex _ _ m
  · have le : D.card ≤ pairs.card*(2*r) :=
      card_biUnion_le_card_mul _ _ _ (fun p _ => (rate p.1 p.2).1)
    rw [pairs_eq,Nat.mul_comm] at le
    exact le
  · have le : B.card ≤ pairs.card*r :=
      card_biUnion_le_card_mul _ _ _ (fun p _ => (rate p.1 p.2).2.1)
    rw [pairs_eq,Nat.mul_comm] at le
    exact le
  · intro x hx i hi l hl ri rl ok idel ldel ordinary
    by_cases same : A.group i = A.group l
    · exact c.same x i l ri rl same ok.1
    have mem : (A.group i,A.group l) ∈ pairs :=
      mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hl⟩
    have miss : ∀ y, y ∉ D → y ∉ del (A.group i) (A.group l) :=
      fun _ m bad => m (mem_biUnion.mpr ⟨_,mem,bad⟩)
    exact False.elim (ordinary (mem_biUnion.mpr ⟨_,mem,
      (rate _ _).2.2 x hx i hi l hl ri rl rfl rfl same ok (miss _ idel) (miss _ ldel)⟩))

end LargeTransversals.Upper.Poly.Contacts

end

end

section

noncomputable section

/-!
# A common cover across the panels

Choose all matchings on the original contacts. Only after their union
is fixed do we allow an arbitrary subtable. At an ordinary site it
suffices to choose one good panel for the two proposed labels. At an
exceptional site count all active memberships.
-/

namespace LargeTransversals.Upper.Poly.Contacts
open Finset

variable {α : Type*} [DecidableEq α] {k j s r : ℕ} {R : α → ℕ → Prop}
    {P : Atlas k j} {Y : Finset ℕ}

/-- At each exceptional site we count at most the total number of groups.
No choice of a distinguished membership is needed. -/
theorem count_exceptional (pl : Atlas.Plenty P Y) (ctrl : ∀ w, Controlled (P w) R r)
    (B : Finset α) (M : Finset (ℕ × α))
    (test : ∀ e ∈ M, e.1 ∈ Y ∧ e.2 ∈ B ∧ R e.2 e.1) :
    M.card ≤ B.card * Atlas.size P Y := by
  classical
  let activeSet (w : Index k) := M.filter (fun p => (P w).Active ((P w).group p.1))
  have cover : M ⊆ univ.biUnion activeSet := by
    intro e he
    obtain ⟨w,hw⟩ := active pl (test e he).1
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨he,hw⟩⟩
  have per : ∀ w, (activeSet w).card ≤ B.card * (Y.image (P w).group).card := by
    intro w
    rw [← card_product]
    refine card_le_card_of_injOn (fun p : ℕ × α => (p.2,(P w).group p.1)) ?_ ?_
    · intro p hp
      obtain ⟨mem,loc,_⟩ := test p (mem_filter.mp hp).1
      exact mem_product.mpr ⟨loc,mem_image_of_mem _ mem⟩
    · rintro ⟨i,x⟩ h ⟨l,y⟩ h' e
      obtain ⟨eq,grp⟩ := Prod.mk.inj e
      change x = y at eq
      subst y
      obtain ⟨hi,ha⟩ := mem_filter.mp h
      exact Prod.ext ((ctrl w).same x i l (test _ hi).2.2
        (test _ (mem_filter.mp h').1).2.2 grp ha) rfl
  rw [Atlas.size,mul_sum]
  exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun w _ => per w))

theorem covers_le (size : Atlas.size P Y ≤ s) (f : Index k → Finset α) (a : ℕ)
    (small : ∀ w, (f w).card ≤ a*(Y.image (P w).group).card^2) :
    (univ.biUnion f).card ≤ a*s^2 := by
  refine card_biUnion_le.trans ((sum_le_sum (fun w _ => small w)).trans ?_)
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ ((size_sq P Y).trans (Nat.pow_le_pow_left size 2))

/-- A single set of exceptional labels works for all subtables of
the incidences at these sites. -/
theorem prune (pl : Atlas.Plenty P Y) (size : Atlas.size P Y ≤ s)
    (sites : Finset α) (pos : 0 < r) (ctrl : ∀ w, Controlled (P w) R r) :
    ∃ D ⊆ Y, D.card ≤ 2*r*s^2 ∧
      ∀ M : Finset (ℕ × α), (∀ e ∈ M, e.1 ∈ Y ∧ e.1 ∉ D ∧ e.2 ∈ sites ∧ R e.2 e.1) →
        M.card ≤ (M.image Prod.snd).card + r*s^3 := by
  classical
  choose del sub exc _ plan using fun w => (ctrl w).cover pos Y sites
  let D := univ.biUnion del
  let B := univ.biUnion exc
  have dc : D.card ≤ 2*r*s^2 := covers_le size del _ (fun w => (plan w).1)
  have bc : B.card ≤ r*s^2 := covers_le size exc _ (fun w => (plan w).2.1)
  have ds : D ⊆ Y := by
    intro i hi
    obtain ⟨w,_,h⟩ := mem_biUnion.mp hi
    exact sub w h
  refine ⟨D,ds,dc,?_⟩
  intro M test
  have single : ∀ x, x ∉ B → ∀ i l, (i,x) ∈ M → (l,x) ∈ M → i = l := by
    intro x hx i l hi hl
    obtain ⟨iy,di,mem,ri⟩ := test _ hi
    obtain ⟨ly,dl,_,rl⟩ := test _ hl
    by_contra ne
    obtain ⟨w,ok⟩ := together pl iy ly ne
    exact ne ((plan w).2.2 x mem i iy l ly ri rl ok
      (fun h => di (mem_biUnion.mpr ⟨w,mem_univ _,h⟩))
      (fun h => dl (mem_biUnion.mpr ⟨w,mem_univ _,h⟩))
      (fun h => hx (mem_biUnion.mpr ⟨w,mem_univ _,h⟩)))
  let bad := fun e : ℕ × α => e.2 ∈ B
  have one : (M.filter (fun e => ¬bad e)).card ≤ (M.image Prod.snd).card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
    · rintro ⟨i,x⟩ hi ⟨l,y⟩ hl eq
      change x = y at eq
      subst y
      exact Prod.ext (single x (mem_filter.mp hi).2 i l
        (mem_filter.mp hi).1 (mem_filter.mp hl).1) rfl
  have many : (M.filter bad).card ≤ r*s^3 := by
    have charge := count_exceptional pl ctrl B (M.filter bad) (fun e h => by
      obtain ⟨he,mem⟩ := mem_filter.mp h
      exact ⟨(test _ he).1,mem,(test _ he).2.2.2⟩)
    exact charge.trans ((Nat.mul_le_mul bc size).trans_eq (by ring))
  have bound := Nat.add_le_add many one
  rw [card_filter_add_card_filter_not, Nat.add_comm (r*s^3)] at bound
  exact bound

end LargeTransversals.Upper.Poly.Contacts

end

end
