module

public import LPTLCT.Lower.Crossings

@[expose] public section

section

namespace LargeTransversals.Gadget
open Finset SimpleGraph
open scoped Sym2

/-!
## The twenty original vertices of a pair block

Each side is numbered along u₁,…,u₅,v₅,…,v₁, starting at zero.
Edges 0 through 8 are the path edges, 9 closes the path, 10 and 11
are the chords, and 12 goes to the opposite side. The Boolean in a
port is false for the first visit and true for the second visit.
-/

open Wire
abbrev Node := Bool × Fin 10
abbrev Edge := Bool × Fin 13
abbrev Visit := Bool × Bool

def inPort (p : Visit) : Node := (p.1,if p.2 then 6 else 8)
def outPort (p : Visit) : Node := (p.1,if p.2 then 3 else 1)
def src (a : Edge) : Node := (a.1,
  match a.2 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7
  | 8 => 8 | 9 => 0 | 10 => 2 | 11 => 4 | _ => 0)
def dst (a : Edge) : Node := (if a.2 = 12 then !a.1 else a.1,
  match a.2 with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6 | 6 => 7 | 7 => 8
  | 8 => 9 | 9 => 9 | 10 => 5 | 11 => 7 | _ => 9)
def shade (u : Node) : Bool := decide (u.2.val % 2 = 0)
def heavy (a : Edge) : Bool := decide (a.2.val ≤ 8 ∧ a.2.val % 2 = 0)
def special : Edge := (false,4)
def seamEdge : Edge := (false,0)

theorem proper : ∀ a, shade (src a) ≠ shade (dst a) := by decide
lemma ends_ne (a : Edge) : src a ≠ dst a := fun e => proper a (congrArg shade e)
theorem ports : ∀ p, shade (inPort p) = true ∧ shade (outPort p) = false := by decide
theorem in_inj : Function.Injective inPort := by
  intro p q
  exact (by decide : ∀ p q, inPort p = inPort q → p = q) p q
theorem out_inj : Function.Injective outPort := by
  intro p q
  exact (by decide : ∀ p q, outPort p = outPort q → p = q) p q
theorem in_ne_out : ∀ p q, inPort p ≠ outPort q := by decide

/-- All original vertices receive an ordinary, unsplit piece. -/
theorem adjacent : ∀ u : Node, ∃ a : Edge, a ≠ special ∧ (src a = u ∨ dst a = u) := by
  decide

theorem mate : ∀ u : Node, ∃ a : Edge, heavy a ∧ (src a = u ∨ dst a = u) := by
  decide

lemma count_heavy : (univ.filter (fun a => heavy a = true)).card = 10 := by decide
lemma count_light : (univ.filter (fun a => heavy a = false)).card = 16 := by decide
lemma heavy_special : heavy special = true := by decide
lemma heavy_seam : heavy seamEdge = true := by decide
lemma seam_ne : seamEdge ≠ special := by decide

def inside (w : Edge → ℕ) (u : Node) : ℕ :=
  ∑ e : Edge, w e * (atom (src e) u + atom (dst e) u)

def portsAt (i o : Visit → ℕ) (u : Node) : ℕ :=
  ∑ p : Visit, (i p * atom (inPort p) u + o p * atom (outPort p) u)

theorem inside_sum (w : Edge → ℕ) :
    (∑ u, inside w u) = 2 * ∑ e, w e := by
  unfold inside
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← mul_sum,sum_add_distrib]
  simp [atom,mul_comm]

theorem ports_sum (i o : Visit → ℕ) :
    (∑ u, portsAt i o u) = ∑ p, (i p + o p) := by
  unfold portsAt
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  simp [atom]

def live (a : Bool → Bool) : Bool := a false || a true
def crosses (a : Bool → Bool) (merge : Bool) : Bool := merge || (a false != a true)

/-- The hub switch is used only when both rows are live. -/
def picked (a : Bool → Bool) (merge : Bool) (e : Edge) : Bool :=
  if heavy e then live a else
  match e.2 with
  | 9 => a e.1 && !crosses a merge
  | 10 | 11 => a e.1
  | 12 => live a && crosses a merge
  | _ => live a && !a e.1

def active (a : Bool → Bool) (p : Visit) := (a p.1).toNat

theorem pattern (a : Bool → Bool) (merge : Bool) (v : Node) :
    inside (fun e => (picked a merge e).toNat) v + portsAt (active a) (active a) v =
      2*(live a).toNat := by
  have h : ∀ x y b : Bool, ∀ v : Node,
      let t := fun j : Bool => if j then y else x
      inside (fun e => (picked t b e).toNat) v + portsAt (active t) (active t) v =
        2*(live t).toNat := by
    set_option maxHeartbeats 4000000 in decide +kernel
  have eq : (fun j : Bool => if j then a true else a false) = a := by funext j; cases j <;> rfl
  exact eq ▸ h (a false) (a true) merge v

def nLive (a : Bool → Bool) := (a false).toNat + (a true).toNat

theorem port_total (a : Bool → Bool) :
    (∑ p : Visit, (active a p + active a p)) = 4 * nLive a := by
  simp [Fintype.sum_prod_type,active,nLive]
  omega

theorem count_chosen (a : Bool → Bool) (merge : Bool) :
    (∑ e : Edge, (picked a merge e).toNat) + 2*nLive a = 20*(live a).toNat := by
  have h := sum_congr (s₁:=univ) rfl (fun v _ => pattern a merge v)
  rw [sum_add_distrib,inside_sum,ports_sum,port_total,sum_const,card_univ,smul_eq_mul] at h
  rw [show Fintype.card Node = 20 by decide] at h
  omega

end LargeTransversals.Gadget

end

section

namespace LargeTransversals.Gadget
open Finset SimpleGraph
open scoped Sym2

/-! ## The two local through paths and the exchange of two tours -/

def Coupling (a : Bool → Bool) (m : Bool) : Prop := m = true → ∀ b, a b = true

def exitAt (m : Bool) (p : Visit) : Visit :=
  (if m && !p.2 then !p.1 else p.1, p.2)

def Follows (a : Bool → Bool) (m : Bool) (P : Node → Prop) : Prop :=
  ∀ e : Edge, picked a m e = true → (P (src e) ↔ P (dst e))

variable {a : Bool → Bool} {m b : Bool} {P : Node → Prop}

lemma other (h : live a = true) (off : a b = false) : a (!b) = true := by
  cases b <;> simp_all [live]

lemma aLive (h : a b = true) : live a = true := by
  cases b <;> simp [live,h]

lemma Follows.matches (p : Follows a m P) (on : live a = true) (e : Edge)
    (big : heavy e = true) : P (src e) ↔ P (dst e) :=
  p _ (by simp [picked,big,on])

lemma Follows.chord (p : Follows a m P) (on : a b = true) :
    (P (b,6) ↔ P (b,7)) ∧ (P (b,7) ↔ P (b,4)) ∧ (P (b,4) ↔ P (b,5)) ∧
    (P (b,5) ↔ P (b,2)) ∧ (P (b,2) ↔ P (b,3)) := by
  have h := p.matches (aLive on)
  exact ⟨h (b,6) (by cases b <;> decide),(p (b,11) on).symm,h (b,4) (by cases b <;> decide),(p (b,10) on).symm,h (b,2) (by cases b <;> decide)⟩

lemma Follows.unselected (p : Follows a m P) (liveA : live a = true)
    (off : a b = false) (i : Fin 10) : P (b,0) ↔ P (b,i) := by
  have h := p.matches liveA
  have extra : (live a && !a b) = true := by simp [liveA,off]
  have c₁ : P (b,0) ↔ P (b,1) := h (b,0) (by cases b <;> decide)
  have c₂ : P (b,0) ↔ P (b,2) := c₁.trans (p (b,1) extra)
  have c₃ : P (b,0) ↔ P (b,3) := c₂.trans (h (b,2) (by cases b <;> decide))
  have c₄ : P (b,0) ↔ P (b,4) := c₃.trans (p (b,3) (by
    unfold picked
    rw [ite_eq_right (by cases b <;> decide)]
    exact extra))
  have c₅ : P (b,0) ↔ P (b,5) := c₄.trans (h (b,4) (by cases b <;> decide))
  have c₆ : P (b,0) ↔ P (b,6) := c₅.trans (p (b,5) (by
    unfold picked
    rw [ite_eq_right (by cases b <;> decide)]
    exact extra))
  have c₇ : P (b,0) ↔ P (b,7) := c₆.trans (h (b,6) (by cases b <;> decide))
  have c₈ : P (b,0) ↔ P (b,8) := c₇.trans (p (b,7) (by
    unfold picked
    rw [ite_eq_right (by cases b <;> decide)]
    exact extra))
  have c₉ : P (b,0) ↔ P (b,9) := c₈.trans (h (b,8) (by cases b <;> decide))
  fin_cases i <;> first | exact Iff.rfl | assumption

lemma Follows.crossEdge (p : Follows a m P) (on : live a = true)
    (cross : crosses a m = true) (b : Bool) : P (b,0) ↔ P (!b,9) :=
  p (b,12) (show (live a && crosses a m) = true by simp [on,cross])

lemma Follows.firstPass (p : Follows a m P) (on : a b = true) :
    P (b,8) ↔ P ((if m then !b else b),1) := by
  have h := aLive on
  have prem : P (b,8) ↔ P (b,9) := p.matches h (b,8) (by cases b <;> decide)
  have last (i : Bool) : P (i,0) ↔ P (i,1) := p.matches h (i,0) (by cases i <;> decide)
  by_cases merge : m = true
  · rw [ite_eq_left merge]
    have mid := p.crossEdge h (by simp [crosses,merge]) (!b)
    rw [Bool.not_not] at mid
    exact prem.trans (mid.symm.trans (last _))
  rw [ite_eq_right merge]
  by_cases on' : a (!b) = true
  · have noCross : crosses a m = false := by
      cases b <;> simp_all [crosses]
    have mid : P (b,0) ↔ P (b,9) := p (b,9)
      (show (a b && !crosses a m) = true by simp [on,noCross])
    exact prem.trans (mid.symm.trans (last _))
  have yes : crosses a m = true := by cases b <;> simp_all [crosses]
  have mid := p.crossEdge h yes (!b)
  rw [Bool.not_not] at mid
  exact prem.trans (mid.symm.trans
    ((p.unselected h (Bool.eq_false_iff.mpr on') 9).trans
      ((p.crossEdge h yes b).symm.trans (last _))))

theorem Follows.visit (p : Follows a m P) (w : Visit) (on : a w.1 = true) :
    P (inPort w) ↔ P (outPort (exitAt m w)) := by
  rcases w with ⟨b,_|_⟩
  · simpa [inPort,outPort,exitAt] using p.firstPass (b:=b) on
  · obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := p.chord on
    simpa [inPort,outPort,exitAt] using c₁.trans (c₂.trans (c₃.trans (c₄.trans c₅)))

theorem Follows.cover (p : Follows a m P) (liveA : live a = true)
    (both : Coupling a m)
    (hit : ∀ w : Visit, a w.1 = true → P (inPort w)) : ∀ u, P u := by
  rintro ⟨b,i⟩
  have arrive (c : Bool) (hc : a c = true) : P (c,8) := hit (c,false) hc
  by_cases on : a b = true
  · have h₁ : P (b,1) := by
      by_cases hm : m = true
      · have x := both hm (!b)
        simpa [hm] using (p.firstPass x).mp (arrive _ x)
      simpa [hm] using (p.firstPass on).mp (arrive _ on)
    have h₀ : P (b,0) := (p.matches liveA (b,0) (by cases b <;> decide)).mpr h₁
    have h₆ : P (b,6) := hit (b,true) on
    obtain ⟨c₁,c₂,c₃,c₄,c₅⟩ := p.chord on
    have h₇ := c₁.mp h₆
    have h₄ := c₂.mp h₇
    have h₅ := c₃.mp h₄
    have h₂ := c₄.mp h₅
    have h₃ := c₅.mp h₂
    have h₈ := arrive b on
    have h₉ : P (b,9) := (p.matches liveA (b,8) (by cases b <;> decide)).mp h₈
    fin_cases i <;> assumption
  have off := Bool.eq_false_iff.mpr on
  have active := other liveA off
  have h₉ : P (!b,9) := (p.matches liveA (!b,8) (by cases b <;> decide)).mp (arrive _ active)
  have cross : crosses a m = true := by cases b <;> simp_all [crosses]
  exact (p.unselected liveA off i).mp ((p.crossEdge liveA cross b).mpr h₉)

end LargeTransversals.Gadget

end

section

namespace LargeTransversals.Gadget
open Finset SimpleGraph
open scoped Sym2

/-! ## Decoding the four ports of an intact block -/

open Wire

def touches (u : Node) := univ.filter (fun e : Edge => src e = u ∨ dst e = u)

lemma by_edges (w : Edge → ℕ) (u : Node) : inside w u = ∑ e ∈ touches u, w e := by
  unfold inside touches
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  have ne := ends_ne e
  unfold atom
  by_cases h : src e = u
  · have hh : dst e ≠ u := fun h' => ne (h.trans h'.symm)
    simp [h,hh]
  simp [h]

private theorem tables : ∀ b : Bool,
    touches (b,1) = {(b,0),(b,1)} ∧
    touches (b,2) = {(b,1),(b,2),(b,10)} ∧
    touches (b,3) = {(b,2),(b,3)} ∧
    touches (b,4) = {(b,3),(b,4),(b,11)} ∧
    touches (b,5) = {(b,4),(b,5),(b,10)} ∧
    touches (b,6) = {(b,5),(b,6)} ∧
    touches (b,7) = {(b,6),(b,7),(b,11)} ∧
    touches (b,8) = {(b,7),(b,8)} := by decide +kernel

private theorem exposures (i o : Visit → ℕ) (b : Bool) :
    portsAt i o (b,1) = o (b,false) ∧
    portsAt i o (b,2) = 0 ∧ portsAt i o (b,3) = o (b,true) ∧
    portsAt i o (b,4) = 0 ∧ portsAt i o (b,5) = 0 ∧
    portsAt i o (b,6) = i (b,true) ∧ portsAt i o (b,7) = 0 ∧
    portsAt i o (b,8) = i (b,false) := by
  cases b <;> simp [portsAt,Fintype.sum_prod_type,atom,inPort,outPort]

/-- An active chord excludes the opposite middle edge: using both would
isolate a four-cycle together with the two matching edges. -/
theorem synchronized (w : Edge → ℕ) (i o : Visit → ℕ)
    (degree : ∀ v, inside w v + portsAt i o v = 2)
    (matching : ∀ e, heavy e → w e = 1)
    (noLoop : ∀ b, w (b,10)+w (b,3) ≤ 1 ∧ w (b,11)+w (b,5) ≤ 1)
    (b : Bool) :
    i (b,true) = i (b,false) ∧ o (b,true) = i (b,false) ∧ o (b,false) = i (b,false) := by
  obtain ⟨t₁,t₂,t₃,t₄,t₅,t₆,t₇,t₈⟩ := tables b
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈⟩ := exposures i o b
  have d₁ := degree (b,1)
  have d₂ := degree (b,2)
  have d₃ := degree (b,3)
  have d₄ := degree (b,4)
  have d₅ := degree (b,5)
  have d₆ := degree (b,6)
  have d₇ := degree (b,7)
  have d₈ := degree (b,8)
  rw [by_edges,t₁,s₁] at d₁
  rw [by_edges,t₂,s₂] at d₂
  rw [by_edges,t₃,s₃] at d₃
  rw [by_edges,t₄,s₄] at d₄
  rw [by_edges,t₅,s₅] at d₅
  rw [by_edges,t₆,s₆] at d₆
  rw [by_edges,t₇,s₇] at d₇
  rw [by_edges,t₈,s₈] at d₈
  simp at d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈
  have m₀ := matching (b,0) (by cases b <;> decide)
  have m₂ := matching (b,2) (by cases b <;> decide)
  have m₄ := matching (b,4) (by cases b <;> decide)
  have m₆ := matching (b,6) (by cases b <;> decide)
  have m₈ := matching (b,8) (by cases b <;> decide)
  have l := noLoop b
  have := Comparison.fourPorts (w (b,10)) (w (b,11)) (w (b,1)) (w (b,5))
    (w (b,7)) (w (b,3)) (by omega) (by omega) (by omega) (by omega) l.1 l.2
  omega

end LargeTransversals.Gadget

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Series composition. The internal positions of every piece are numbered
in order along the selected Hamilton path. -/

open Wire
variable {V J : Type*} [DecidableEq V]

lemma Wire.present_sum [Fintype J] (s : J → Finset V)
    (pair : ∀ i j, i ≠ j → Disjoint (s i) (s j)) (v : V) :
    present (univ.biUnion s) v = ∑ i, present (s i) v := by
  classical
  by_cases h : v ∈ univ.biUnion s
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [sum_eq_single i _ (by simp)]
    · simp [present,h,hi]
    · intro j _ ne
      have hj := disjoint_left.mp (pair i j ne.symm) hi
      simp [present,hj]
  have out : ∀ i, v ∉ s i := fun i hi => h (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  simp [present,h,out]

lemma Wire.present_map [Fintype J] (f : J → V) (inj : Function.Injective f) (v : V) :
    present (univ.image f) v = ∑ i, atom (f i) v := by
  have h := present_sum (fun i => ({f i} : Finset V)) (fun i j ne => by
    simp [inj.ne ne]) v
  simpa [biUnion_singleton] using h

lemma telescope {n : ℕ} (u : Fin (n+1) → ℕ) :
    (∑ i : Fin n, u i.succ) + u 0 = (∑ i : Fin n, u i.castSucc) + u (Fin.last n) := by
  rw [Nat.add_comm, ← Fin.sum_univ_succ,Fin.sum_univ_castSucc]

namespace Leg
variable [Fintype V] {G : SimpleGraph V} {n : ℕ} {U : Finset V}

def series (p : Fin (n+1) → V) (s : Fin n → Finset V)
    (l : ∀ i : Fin n, Leg G (p i.castSucc) (p i.succ) (s i))
    (cnt : ∀ v, present U v = ∑ i, present (s i) v) :
    Leg G (p 0) (p (Fin.last n)) U where
  a := ∑ i, (l i).a
  legal := many_legal fun i => (l i).legal
  row_eq v := by
    have h := sum_congr (s₁:=univ) rfl (fun i _ => (l i).row_eq v)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
    have t := telescope (fun i => atom (p i) v)
    rw [row_many,cnt]
    omega
  carry P h hx := by
    have run (i : Fin n) := (l i).carry P (mono_closed h (among (fun j => (l j).a) i))
    have all : ∀ j, P (p j) := by
      intro j
      induction j using Fin.induction with
      | zero => exact hx
      | succ i ih => exact (run i ih).1
    refine ⟨all _,?_⟩
    intro v hv
    have eq := cnt v
    by_contra bad
    have empty : ∀ i, v ∉ s i := fun i hi => bad ((run i (all _)).2 v hi)
    simp [present,hv,empty] at eq

def rail {x : V} (f : Fin n → V) (i : Fin (n+1)) : V := Fin.cases x f i

omit [Fintype V] [DecidableEq V] in
lemma rail_step {x : V} (f : Fin n → V)
    (enter : ∀ i : Fin n, i.val = 0 → G.Adj x (f i))
    (adj : ∀ i j : Fin n, i.val+1=j.val → G.Adj (f i) (f j)) (i : Fin n) :
    G.Adj (rail (x:=x) f i.castSucc) (f i) := by
  by_cases h : i.val = 0
  · have zero : i.castSucc = 0 := Fin.ext h
    rw [zero]
    exact enter i h
  let j : Fin n := ⟨i.val-1,by omega⟩
  have eq : i.castSucc = j.succ := Fin.ext (by simp [j]; omega)
  rw [eq]
  simpa [rail] using adj j i (by unfold j; simp; omega)

/-- Traversing a single piece. We retain a chosen edge in its interior. -/
theorem through {x : V} (f : Fin n → V) (inj : Function.Injective f)
    (enter : ∀ i : Fin n, i.val = 0 → G.Adj x (f i))
    (adj : ∀ i j : Fin n, i.val+1=j.val → G.Adj (f i) (f j))
    (z : Fin n) (last : z.val+1=n) :
    ∃ l : Leg G x (f z) (univ.image f),
      (∀ i : Fin n, i.val=0 → 0 < l.a x (f i)) ∧
      ∀ i j : Fin n, i.val+1=j.val → 0 < l.a (f i) (f j) := by
  let p := rail (x:=x) f
  have step (i : Fin n) : G.Adj (p i.castSucc) (p i.succ) := by
    simpa [p,rail] using rail_step f enter adj i
  let t (i : Fin n) := Leg.single (step i)
  have count : ∀ v, present (univ.image f) v =
      ∑ i : Fin n, present ({p i.succ} : Finset V) v := by
    intro v
    simpa [p,rail] using present_map f inj v
  let L := series p _ t count
  have used : ∀ i : Fin n, 0 < L.a (p i.castSucc) (p i.succ) := by
    intro i
    exact (bar_pos (p i.castSucc) (p i.succ)).trans_le (among (fun j => (t j).a) i _ _)
  have e : p (Fin.last n) = f z := by
    rw [show Fin.last n = z.succ from Fin.ext last.symm]
    simp [p,rail]
  let L' : Leg G x (f z) (univ.image f) :=
    ⟨L.a,L.legal,fun v => by rw [← e]; exact L.row_eq v,
      fun P h hx => ⟨e ▸ (L.carry P h hx).1,(L.carry P h hx).2⟩⟩
  have same : L'.a = L.a := rfl
  refine ⟨L',?_,?_⟩
  · intro i h
    rw [same]
    have step := used i
    rw [show i.castSucc = 0 from Fin.ext h] at step
    simpa [p,rail] using step
  intro i j eq
  rw [same]
  have step := used j
  rw [show j.castSucc = i.succ from Fin.ext eq.symm] at step
  simpa [p,rail] using step

end Leg
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Vertex sets and orders in a single ordinary block -/

open Comparison Wire Gadget
variable {V : Type} [DecidableEq V] {s : Scale}

/-- The interior of a matching edge. All ten interiors have this order,
including the one divided into several pieces. -/
def heavySize (s : Scale) := 2*s.a*s.D - s.D - 2
def sizeOfEdge (s : Scale) (e : Edge) := if heavy e then heavySize s else s.D

lemma heavySize_spec (s : Scale) : 10*(heavySize s + s.D + 2) = s.W := by
  have k : 2 ≤ s.a := by have := s.many; have := s.length_lower; omega
  have d := s.dpos
  have := Nat.mul_le_mul_right s.D k
  have eq : heavySize s + s.D + 2 = 2*s.a*s.D := by
    unfold heavySize
    rw [Nat.mul_assoc]
    omega
  rw [eq,Scale.W]
  ring

lemma heavySize_large (s : Scale) : s.D ≤ heavySize s := by
  have k : 2 ≤ s.a := by have := s.many; have := s.length_lower; omega
  have d := s.dpos
  have := Nat.mul_le_mul_right s.D k
  unfold heavySize
  rw [Nat.mul_assoc]
  omega

lemma edge_size_le (s : Scale) (e : Edge) : sizeOfEdge s e ≤ heavySize s := by
  unfold sizeOfEdge
  split
  · exact le_rfl
  exact heavySize_large s

structure Cell (s : Scale) (V : Type) where
  node : Node → V
  inj : Function.Injective node
  box : Edge → Finset V
  size : ∀ e, (box e).card = sizeOfEdge s e
  separate : ∀ i j, i ≠ j → Disjoint (box i) (box j)
  external : ∀ i e, node i ∉ box e
  mark : V
  marked : mark ∈ box special
  gap : Bool → V
  ends : ∀ b, gap b ∈ box seamEdge
  distinct : gap false ≠ gap true

namespace Cell
variable (c : Cell s V)

def old := univ.image c.node
def parts (S : Finset Edge) := S.biUnion c.box
def region := c.old ∪ c.parts univ

def token := s(c.node (src special),c.mark)
def joint := s(c.gap false,c.gap true)

lemma parts_mono {S T : Finset Edge} (sub : S ⊆ T) :
    c.parts S ⊆ c.parts T := biUnion_subset_biUnion_of_subset_left _ sub

lemma mem_old (x : V) : x ∈ c.old ↔ ∃ u, c.node u = x := by simp [old]
lemma node_old (i : Node) : c.node i ∈ c.old := mem_image_of_mem _ (mem_univ _)
lemma node_mem (i : Node) : c.node i ∈ c.region := mem_union_left _ (c.node_old i)
lemma mem_parts {x : V} {S : Finset Edge} : x ∈ c.parts S ↔ ∃ e ∈ S, x ∈ c.box e :=
  mem_biUnion

lemma node_out (i : Node) (S : Finset Edge) : c.node i ∉ c.parts S := by
  intro mem
  obtain ⟨e,_,h⟩ := c.mem_parts.mp mem
  exact c.external i e h

lemma body_free (S : Finset Edge) : Disjoint c.old (c.parts S) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := (c.mem_old x).mp hx
  exact c.node_out i S

lemma box_parts {e : Edge} {S : Finset Edge} (he : e ∈ S) : c.box e ⊆ c.parts S :=
  fun _ hx => c.mem_parts.mpr ⟨e,he,hx⟩

lemma box_region (e : Edge) : c.box e ⊆ c.region :=
  fun _ h => mem_union_right _ (c.box_parts (mem_univ _) h)

lemma gap_mem (b : Bool) : c.gap b ∈ c.region := c.box_region _ (c.ends b)

omit [DecidableEq V] in
lemma token_ne_joint : c.token ≠ c.joint := by
  intro eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact c.external _ _ (h.1.symm ▸ c.ends false)
  · exact c.external _ _ (h.1.symm ▸ c.ends true)

omit [DecidableEq V] in
lemma boxes_same {x : V} {e f : Edge} (a : x ∈ c.box e) (b : x ∈ c.box f) : e = f := by
  by_contra ne
  exact disjoint_left.mp (c.separate e f ne) a b

lemma part_test {x : V} {S : Finset Edge} {e : Edge} (h : x ∈ c.box e) :
    x ∈ c.parts S ↔ e ∈ S := by
  refine ⟨fun mem => ?_,fun he => c.box_parts he h⟩
  obtain ⟨f,hf,hx⟩ := c.mem_parts.mp mem
  rwa [c.boxes_same h hx]

lemma old_size : c.old.card = 20 := by
  rw [old,card_image_of_injective _ c.inj,card_univ]
  decide

lemma parts_size (S : Finset Edge) :
    (c.parts S).card = (S.filter (fun e => heavy e = true)).card * heavySize s +
      (S.filter (fun e => heavy e = false)).card * s.D := by
  have split := sum_filter_add_sum_filter_not S (fun e => heavy e = true) (fun e => sizeOfEdge s e)
  have pieces : (c.parts S).card = ∑ e ∈ S, sizeOfEdge s e := by
    rw [parts,card_biUnion (fun x _ y _ neq => c.separate x y neq)]
    exact sum_congr rfl (fun e _ => c.size e)
  rw [pieces,←split]
  apply congrArg₂ Nat.add
  · simp [sizeOfEdge,sum_ite_of_true (fun x hx => (mem_filter.mp hx).2)]
  · unfold sizeOfEdge
    rw [sum_ite_of_false (fun x hx => (mem_filter.mp hx).2)]
    simp

lemma region_size : c.region.card = s.W+6*s.D := by
  rw [region,card_union_of_disjoint (c.body_free _),c.old_size,c.parts_size,
    count_heavy,count_light]
  have := heavySize_spec s
  omega

lemma limited {S : Finset Edge} (big : ∀ e, heavy e → e ∈ S) :
    (c.old ∪ c.parts S).card + 20*s.D = s.W + S.card*s.D := by
  have h : S.filter (fun e => heavy e = true) =
      univ.filter (fun e => heavy e = true) := by
    ext e
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (big e)
  have total := card_filter_add_card_filter_not (s:=S) (fun e => heavy e = true)
  rw [h,count_heavy] at total
  simp only [Bool.not_eq_true] at total
  rw [card_union_of_disjoint (c.body_free _),c.old_size,c.parts_size,h,count_heavy]
  have eq := Nat.mul_le_mul_right s.D total.le
  have eq' := Nat.mul_le_mul_right s.D total.ge
  linarith only [eq,eq',heavySize_spec s]

end Cell
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## A chosen traversal of a block -/

open Comparison Wire Gadget

variable {V : Type} [DecidableEq V] {s : Scale} {G : SimpleGraph V}

namespace Cell
variable (c : Cell s V) (a : Bool → Bool) (m : Bool)

def collect : Finset Edge := univ.filter (fun e => picked a m e = true)
def used := if live a then c.old ∪ c.parts (collect a m) else ∅

lemma pack_heavy (on : live a = true) (e : Edge) (h : heavy e) :
    e ∈ collect a m := by simp [collect,picked,h,on]

lemma used_sub : c.used a m ⊆ c.region := by
  unfold used region
  split
  · exact union_subset_union Subset.rfl (c.parts_mono (subset_univ _))
  exact empty_subset _

lemma used_order (on : live a = true) :
    (c.used a m).card + 2*s.D*nLive a = s.W := by
  rw [used,ite_eq_left on]
  have count : (collect a m).card = ∑ e, (picked a m e).toNat := by
    simp [collect,Bool.toNat]
  have cnt := count_chosen a m
  rw [←count,on,Bool.toNat_true,mul_one] at cnt
  have size := c.limited (S:=collect a m) (pack_heavy a m on)
  linarith only [size,congrArg (fun y => y*s.D) cnt]

lemma node_used (u : Node) : c.node u ∈ c.used a m ↔ live a = true := by
  unfold used
  split
  · simp [c.node_old, *]
  · simp_all

lemma pick_live {e : Edge} (h : picked a m e = true) : live a = true := by
  by_contra off
  have f : ∀ b, a b = false := by
    intro b
    cases eq : a b
    · rfl
    exact (off (aLive eq)).elim
  unfold picked at h
  split at h
  · contradiction
  split at h <;> simp [off,f] at h

lemma box_used {e : Edge} {v : V} (mem : v ∈ c.box e) :
    v ∈ c.used a m ↔ picked a m e = true := by
  have out : v ∉ c.old := fun t => (disjoint_left.mp (c.body_free univ) t)
    (c.box_parts (mem_univ _) mem)
  by_cases on : live a = true
  · rw [used,ite_eq_left on,mem_union,c.part_test mem]
    simp [out,collect]
  rw [used,ite_eq_right on]
  exact iff_of_false (notMem_empty _) (mt (pick_live a m) on)

lemma in_used {e : Edge} (t : picked a m e = true) : c.box e ⊆ c.used a m :=
  fun _ h => (c.box_used a m h).mpr t

lemma gap_used (on : live a = true) (b : Bool) : c.gap b ∈ c.used a m :=
  c.in_used a m (mem_filter.mp (pack_heavy a m on _ heavy_seam)).2 (c.ends b)

end Cell

variable [Fintype V]

/-- A selected path through each replacement. In the large matching piece
adjacent to node zero, two consecutive vertices form the seam. -/
structure Cables (G : SimpleGraph V) (c : Cell s V) where
  span : ∀ e : Edge, Strand G (c.node (src e)) (c.node (dst e)) (c.box e)
  seam : 0 < (span seamEdge).a (c.gap false) (c.gap true)

namespace Cables
variable {c : Cell s V} (f : Cables G c) (a : Bool → Bool) (m : Bool)

def part (e : Edge) : Flux V := if picked a m e then (f.span e).a else 0
def flow := ∑ e, f.part a m e

theorem legal : Legal G (f.flow a m) := by
  apply many_legal
  intro i
  unfold part
  split
  · exact (f.span i).legal
  exact ⟨fun _ _ => rfl, fun _ _ h => False.elim ((Nat.lt_irrefl _) h)⟩

lemma flows (e : Edge) (t : picked a m e = true) (x y : V) :
    (f.span e).a x y ≤ f.flow a m x y := by
  have h := among (f.part a m) e x y
  rwa [show f.part a m e = _ from ite_eq_left t] at h

lemma joint_used (on : live a = true) : 0 < f.flow a m (c.gap false) (c.gap true) :=
  f.seam.trans_le (f.flows a m _ (mem_filter.mp (Cell.pack_heavy a m on _ heavy_seam)).2 _ _)

lemma part_row (e : Edge) (v : V) : row (f.part a m e) v =
    (picked a m e).toNat *
    (atom (c.node (src e)) v + atom (c.node (dst e)) v + 2*present (c.box e) v) := by
  cases h : picked a m e
  · simp [part,h,row]
  simp [part,h,(f.span e).row_eq]

lemma node_row (u : Node) :
    row (f.flow a m) (c.node u) = inside (fun e => (picked a m e).toNat) u := by
  rw [flow,row_many]
  unfold inside
  apply sum_congr rfl
  intro e _
  rw [part_row]
  simp [atom,present,c.inj.eq_iff,c.external]

lemma off_node (v : V) (out : v ∉ c.old) :
    row (f.flow a m) v = 2*present (c.used a m) v := by
  have ne (u : Node) : c.node u ≠ v := fun e => out ((c.mem_old v).mpr ⟨u,e⟩)
  have term (e : Edge) : row (f.part a m e) v = (picked a m e).toNat *
        (2 * present (c.box e) v) := by
    rw [part_row]
    simp [atom,ne]
  rw [flow,row_many]
  simp only [term]
  by_cases inBox : v ∈ c.parts univ
  · obtain ⟨e,_,mem⟩ := c.mem_parts.mp inBox
    rw [sum_eq_single e _ (by simp)]
    · simp [present,mem,c.box_used a m mem,Bool.toNat]
    · intro i _ hi
      have off : v ∉ c.box i := fun hx => hi (c.boxes_same hx mem)
      simp [present,off]
  have miss (i : Edge) : v ∉ c.box i := fun h => inBox (c.box_parts (mem_univ _) h)
  have off : v ∉ c.used a m :=
    fun h => inBox ((mem_union.mp (c.used_sub a m h)).resolve_left out)
  simp [present,miss,off]

lemma row_out {v : V} (outside : v ∉ c.region) : row (f.flow a m) v = 0 := by
  have old : v ∉ c.old := fun h => outside (mem_union_left _ h)
  rw [f.off_node a m v old]
  simp [present,mt (fun h => c.used_sub a m h) outside]

lemma follows (P : V → Prop) (h : ClosedBy (f.flow a m) P) :
    Follows a m (fun u => P (c.node u)) := by
  intro e he
  exact (f.span e).same P (mono_closed h (f.flows _ _ _ he))

lemma covers (P : V → Prop) (h : ClosedBy (f.flow a m) P)
    (merge : Coupling a m) (hit : ∀ p : Visit, a p.1 → P (c.node (inPort p))) :
    ∀ v ∈ c.used a m, P v := by
  intro v hv
  by_cases on : live a = true
  · have orig := (f.follows a m P h).cover on merge hit
    rw [Cell.used,ite_eq_left on] at hv
    rcases mem_union.mp hv with u | u
    · obtain ⟨w,rfl⟩ := (c.mem_old v).mp u
      exact orig w
    · obtain ⟨e,he,inside⟩ := c.mem_parts.mp u
      exact ((f.span e).carry P (mono_closed h
          (f.flows _ _ _ (mem_filter.mp he).2)) (orig _)).2 v inside
  simp [Cell.used,on] at hv

end Cables
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Cutting a cycle at a prescribed edge and adding two legs -/

open Wire Route
variable {V : Type*} [DecidableEq V] {x y u v : V} {a : Flux V} {G : SimpleGraph V}

def cutAt (a : Flux V) (x y : V) : Flux V := fun u v =>
  if s(x,y) = s(u,v) then 0 else a u v

lemma cut_legal (ok : Legal G a) (x y : V) : Legal G (cutAt a x y) := by
  constructor
  · intro i j
    unfold cutAt
    rw [@Sym2.eq_swap V i j,ok.flip i j]
  intro i j e
  unfold cutAt at e
  split at e
  · contradiction
  exact ok.2 i j e

lemma restore (ok : Legal G a) (seam : a x y = 1) :
    cutAt a x y + bar x y = a := by
  have ne := (ok.2 x y (by omega)).ne
  have rev := ok.flip y x
  funext i j
  change cutAt a x y i j + bar x y i j = a i j
  by_cases eq : s(x,y) = s(i,j)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [cutAt,bar,atom,ne,ne.symm,seam,rev]
  have zero := Nat.eq_zero_of_not_pos (mt bar_iff.mp eq)
  simp [zero,cutAt,eq]

variable [Fintype V] {U A B : Finset V}

lemma United.remove_seam (con : United a U) (ok : Legal G a)
    (bal : Balanced a U none) (seam : a x y = 1) :
    United (cutAt a x y) U := by
  intro P h
  have next {i j : V}
      (adj : (ok.graph.deleteEdges {s(x,y)}).Adj i j) : 0 < cutAt a x y i j := by
    obtain ⟨pos,ne⟩ := deleteEdges_adj.mp adj
    rw [cutAt,ite_eq_right (Ne.symm (show s(i,j) ≠ s(x,y) from ne))]
    exact pos
  have propagate {i j : V} (p : (ok.graph.deleteEdges {s(x,y)}).Reachable i j) :
      P i → P j := by
    obtain ⟨w⟩ := p
    induction w with
    | nil => exact id
    | cons e _ ih => exact ih ∘ h _ _ (next e)
  have detour := ok.detour bal seam
  apply con
  intro i j pos
  by_cases eq : s(x,y) = s(i,j)
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact propagate detour
    · exact propagate detour.symm
  exact h i j (by rw [LargeTransversals.cutAt,ite_eq_right eq]; exact pos)

lemma United.extend (con : United a U) (xU : x ∈ U) (l : Leg G x u A) :
    United (a + l.a) (U ∪ A) := by
  intro P h i hi j hj p
  obtain ⟨left,right⟩ := take_closed h
  have base : P x := by
    rcases mem_union.mp hi with h | h
    · exact con P left i h _ xU p
    · by_contra neg
      exact (l.carry _ (turn l.legal right) neg).2 i h p
  exact (mem_union.mp hj).elim (fun h => con P left _ xU j h base)
    ((l.carry P right base).2 j)

theorem path_by_opening (ok : Legal G a) (bal : Balanced a U none)
    (con : United a U) (seam : a x y = 1)
    (l : Leg G x u A) (r : Leg G y v B)
    (d₁ : Disjoint U A) (d₂ : Disjoint (U ∪ A) B) :
    ∃ Q, Route.Path G Q ∧ Q.verts = U ∪ A ∪ B := by
  have ix := bal.active (show 0 < a x y by omega)
  have iy := bal.active (show 0 < a y x by rw [ok.flip]; omega)
  have united := ((con.remove_seam ok bal seam).extend ix l).extend (mem_union_left _ iy) r
  have legal := add_legal (add_legal (cut_legal ok x y) l.legal) r.legal
  have balance : Balanced (cutAt a x y + l.a + r.a) (U ∪ A ∪ B) (some (u,v)) := by
    intro z
    have step := congrArg (fun b => row b z) (restore ok seam)
    change row (cutAt a x y + bar x y) z = row a z at step
    rw [row_add,row_bar] at step
    have orig : row a z = 2*present U z := by
      have h := bal z
      simp only [tip,add_zero] at h
      rw [h,present]; split <;> decide
    have endCount : (if z ∈ U ∪ A ∪ B then 2 else 0) = 2*present (U ∪ A ∪ B) z := by
      unfold present
      split <;> decide
    change row _ z + (atom u z + atom v z) = _
    rw [endCount,present_union d₂,present_union d₁,row_add,row_add]
    have := l.row_eq z
    have := r.row_eq z
    omega
  obtain ⟨Q,valid,support,_⟩ := united.path legal balance
  exact ⟨Q,valid,support⟩

end LargeTransversals

end
