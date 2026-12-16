module

public import LPTLCT.Lower.Assembly
public import LPTLCT.Lower.AdditionalLinks

@[expose] public section

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-! ## Tour coordinates and the geometric input for the candidates -/

variable {I : Type}

/-- The two copies in a pair block are numbered by Bool. -/
def sides (e : Aux.V I) : Bool ≃ {i : I // i ∈ e.val} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_bool,Fintype.card_coe,e.property])

def slot (i : I) (a : Aux.Visit i) : Gadget.Visit :=
  ((sides a.1.val).symm ⟨i,a.1.property⟩,a.2)

def index (v : Aux.V I) (p : Gadget.Visit) : I := (sides v p.1).val

def visit (v : Aux.V I) (p : Gadget.Visit) : Aux.Visit (index v p) :=
  (⟨v,(sides v p.1).property⟩,p.2)

@[simp] lemma slot_visit (v : Aux.V I) (p : Gadget.Visit) : slot (index v p) (visit v p) = p := by
  unfold slot visit index
  change ((sides v).symm (sides v p.1), p.2) = p
  rw [Equiv.symm_apply_apply]

@[simp] lemma index_slot (i : I) (a : Aux.Visit i) : index a.1.val (slot i a) = i := by
  unfold index slot
  exact congrArg Subtype.val ((sides a.1.val).apply_symm_apply ⟨i,a.1.property⟩)

lemma index_mem (v : Aux.V I) (p : Gadget.Visit) : index v p ∈ v.val :=
  (sides v p.1).property

variable {V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Physical realizations of the blocks, the prescribed seams and tails,
and the ordinary interblock tour edges. No global path, cycle, or
connectivity hypothesis on the assembled candidate is required. -/
structure Input (s : Scale) (G : SimpleGraph V) (L₀ : Labelling V I) where
  m : Fintype.card I = s.m
  P : Aux.Raw I s.r
  good : Aux.Good P s.len
  L : Plus.Locations I s.r s.k
  c : Aux.V I → Cell s V
  f : ∀ e, Cables G (c e)
  tail : Plus.Term s.k → Finset V
  size : ∀ t, (tail t).card = s.T
  endpt : Plus.Term s.k → V
  leg : ∀ t, Leg G ((c (L.anchor t.1)).gap t.2) (endpt t) (tail t)
  regionSep : ∀ e d, e ≠ d → Disjoint (c e).region (c d).region
  tailSep : ∀ t u, t ≠ u → Disjoint (tail t) (tail u)
  free : ∀ e t, Disjoint (c e).region (tail t)
  regionLabel : ∀ e, ∀ x ∈ (c e).region, L₀.lab x = e.val
  tailLabel : ∀ t, ∀ x ∈ tail t, L₀.lab x = (L.anchor t.1).val
  link : ∀ i (a : Aux.Visit i),
    G.Adj ((c a.1.val).node (outPort (slot i a)))
      ((c (P i none a).1.val).node (inPort (slot i (P i none a))))

end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-! ## The two descriptions of the visits and the chosen switches -/

variable {I : Type}

/-- The index of a visit and its position in an auxiliary row specify
exactly the same data as the pair block and one of its four visits. -/
def coordinates (I : Type) :
    (Σ i : I, Aux.Visit i) ≃ (Aux.V I × Gadget.Visit) :=
  Equiv.ofBijective (fun t => (t.2.1.val, slot t.1 t.2)) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have same : i = j := by
        have eq' := congrArg (fun p : Aux.V I × Gadget.Visit => index p.1 p.2) eq
        exact (index_slot i a).symm.trans (eq'.trans (index_slot j b))
      subst j
      obtain ⟨v,w⟩ := Prod.mk.inj eq
      have : a = b := Prod.ext (Subtype.ext v) (Prod.mk.inj w).2
      rw [this]
    · rintro ⟨e,p⟩
      exact ⟨⟨index e p,visit e p⟩,Prod.ext rfl (slot_visit _ _)⟩)

lemma coordinate_sum [Fintype I] [DecidableEq I] (f : Aux.V I → Gadget.Visit → ℕ) :
    (∑ i : I, ∑ a : Aux.Visit i, f a.1.val (slot i a)) =
      ∑ e : Aux.V I, ∑ p : Gadget.Visit, f e p := by
  have h := (coordinates I).sum_comp (fun v => f v.1 v.2)
  rw [Fintype.sum_sigma,Fintype.sum_prod_type] at h
  exact h

variable [DecidableEq I]

/-- The indices in X are the omitted rows. -/
def enabled (X : Finset I) (e : Aux.V I) (b : Bool) : Bool :=
  decide ((sides e b).val ∉ X)

/-- One switch per live non-hub row, at its common block with the hub. -/
def exchange (X : Finset I) (h : I) (e : Aux.V I) : Bool :=
  decide (h ∈ e.val ∧ ∀ b, enabled X e b = true)

lemma exchange_iff (X : Finset I) (h : I) (e : Aux.V I) :
    exchange X h e = true ↔ h ∈ e.val ∧ ∀ b, enabled X e b = true := by
  simp only [exchange,decide_eq_true_eq]

lemma coupling (X : Finset I) (h : I) (e : Aux.V I) :
    Coupling (enabled X e) (exchange X h e) := fun hm => ((exchange_iff _ _ _).mp hm).2

lemma enabled_iff (X : Finset I) (e : Aux.V I) (p : Gadget.Visit) :
    enabled X e p.1 = true ↔ index e p ∉ X := by
  simp [enabled,index]

@[simp] lemma enabled_slot (X : Finset I) (i : I) (a : Aux.Visit i) :
    enabled X a.1.val (slot i a).1 = true ↔ i ∉ X := by
  rw [enabled_iff,index_slot]

lemma live_iff (X : Finset I) (e : Aux.V I) :
    live (enabled X e) = true ↔ ¬ e.val ⊆ X := by
  constructor
  · intro on sub
    have off (b : Bool) : enabled X e b = false := by
      simp [enabled, sub (sides e b).property]
    simp [live,off] at on
  · intro nsub
    obtain ⟨i,hi,out⟩ := not_subset.mp nsub
    exact aLive ((enabled_slot X i (⟨e,hi⟩,false)).mpr out)

lemma live_count (X : Finset I) (e : Aux.V I) :
    nLive (enabled X e) = (e.val \ X).card := by
  have eq : ((univ : Finset Bool).filter (fun b => enabled X e b = true)).card =
      (e.val \ X).card := by
    apply card_bij (fun b _ => (sides e b).val)
    · intro b hb
      have on := (mem_filter.mp hb).2
      exact mem_sdiff.mpr ⟨(sides e b).property, of_decide_eq_true on⟩
    · intro a _ b _ eq
      exact (sides e).injective (Subtype.ext eq)
    · intro i hi
      obtain ⟨mem,out⟩ := mem_sdiff.mp hi
      obtain ⟨b,hb⟩ := (sides e).surjective ⟨i,mem⟩
      exact ⟨b,mem_filter.mpr ⟨mem_univ _,by simp [enabled,hb,out]⟩,congrArg Subtype.val hb⟩
  rw [← eq,card_filter,Fintype.sum_bool,add_comm]
  simp [nLive,Bool.toNat]

/-- If both i and h occur in a label, then they determine the label. -/
lemma pair_eq {e : Aux.V I} {i h : I} (ne : i ≠ h) (hi : i ∈ e.val) (hh : h ∈ e.val) :
    e.val = {i,h} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    rcases mem_insert.mp hj with rfl|only
    · exact hi
    rwa [mem_singleton.mp only]
  rw [e.property,card_pair ne]

/-- Every exchanged block has a unique distinguished visit on any
fixed non-hub row. -/
lemma single_switch {X : Finset I} {i h : I} (ne : i ≠ h)
    {a b : Aux.Visit i} (ea : exchange X h a.1.val = true) (va : a.2 = false)
    (eb : exchange X h b.1.val = true) (vb : b.2 = false) : a = b := by
  have ha := ((exchange_iff _ _ _).mp ea).1
  have hb := ((exchange_iff _ _ _).mp eb).1
  exact Prod.ext (Subtype.ext (Subtype.ext
    ((pair_eq ne a.1.property ha).trans (pair_eq ne b.1.property hb).symm))) (va.trans vb.symm)

end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-! ## The candidate edge collection and its local incidences -/

namespace Input

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {s : Scale} {G : SimpleGraph V} {L₀ : Labelling V I}

variable (u : Input s G L₀)

/-- Entrance and exit of a single visit in the prescribed row. -/
def arrival (i : I) (a : Aux.Visit i) : V :=
  (u.c a.1.val).node (inPort (slot i a))

def departure (i : I) (a : Aux.Visit i) : V :=
  (u.c a.1.val).node (outPort (slot i a))

def localPart (X : Finset I) (h : I) (e : Aux.V I) : Finset V :=
  (u.c e).used (enabled X e) (exchange X h e)

def stations (X : Finset I) (h : I) : Finset V :=
  univ.biUnion (u.localPart X h)

def internal (X : Finset I) (h : I) (e : Aux.V I) : Flux V :=
  (u.f e).flow (enabled X e) (exchange X h e)

def bridge (i : I) (a : Aux.Visit i) : Flux V :=
  bar (u.departure i a) (u.arrival i (u.P i none a))

def line (X : Finset I) (i : I) : Flux V :=
  if i ∈ X then 0 else ∑ a : Aux.Visit i, u.bridge i a

def tourFlow (X : Finset I) (h : I) : Flux V :=
  (∑ e, u.internal X h e) + ∑ i, u.line X i

variable (X : Finset I) (h : I)

lemma local_sub (e : Aux.V I) : u.localPart X h e ⊆ (u.c e).region :=
  (u.c e).used_sub _ _

lemma local_apart {e d : Aux.V I} (ne : e ≠ d) :
    Disjoint (u.localPart X h e) (u.localPart X h d) :=
  Disjoint.mono (u.local_sub X h e) (u.local_sub X h d) (u.regionSep e d ne)

lemma local_mem (e : Aux.V I) : u.localPart X h e ⊆ u.stations X h :=
  fun _ hx => mem_biUnion.mpr ⟨e,mem_univ _,hx⟩

lemma local_legal (e : Aux.V I) : Legal G (u.internal X h e) := (u.f e).legal _ _

lemma bridge_legal (i : I) (a : Aux.Visit i) : Legal G (u.bridge i a) :=
  bar_legal (u.link i a)

lemma line_legal (i : I) : Legal G (u.line X i) := by
  unfold line
  split
  · exact ⟨fun _ _ => rfl,fun _ _ h => (Nat.lt_irrefl _ h).elim⟩
  exact many_legal (u.bridge_legal i)

theorem legal : Legal G (u.tourFlow X h) :=
  add_legal (many_legal (u.local_legal X h)) (many_legal (u.line_legal X))

lemma contains_part (e : Aux.V I) (x y : V) :
    u.internal X h e x y ≤ u.tourFlow X h x y :=
  (among (u.internal X h) e x y).trans (Nat.le_add_right _ _)

lemma contains_bridge (i : I) (on : i ∉ X) (a : Aux.Visit i) :
    0 < u.tourFlow X h (u.departure i a) (u.arrival i (u.P i none a)) := by
  let x := u.departure i a
  let y := u.arrival i (u.P i none a)
  have pos : 0 < u.line X i x y := by
    rw [line,ite_eq_right on]
    exact (bar_pos _ _).trans_le (among (u.bridge i) a x y)
  exact (pos.trans_le (among (u.line X) i x y)).trans_le (Nat.le_add_left _ _)

lemma local_closed {Q : V → Prop} (closed : ClosedBy (u.tourFlow X h) Q) (e : Aux.V I) :
    ClosedBy (u.internal X h e) Q :=
  mono_closed closed (u.contains_part X h e)

lemma line_row (i : I) (v : V) :
    row (u.line X i) v =
    ∑ a : Aux.Visit i, (active (enabled X a.1.val) (slot i a) * atom (u.arrival i a) v +
       active (enabled X a.1.val) (slot i a) * atom (u.departure i a) v) := by
  by_cases off : i ∈ X
  · simp [line,off,active,Bool.toNat,row]
  rw [line,ite_eq_right off,row_many]
  have perm := Equiv.sum_comp (u.P i none) (fun a => atom (u.arrival i a) v)
  have on (a : Aux.Visit i) : active (enabled X a.1.val) (slot i a) = 1 := by
    rw [active,(enabled_slot _ _ _).mpr off]; rfl
  simp only [bridge,row_bar,on,one_mul,sum_add_distrib]
  rw [perm,add_comm]

/-- The external contribution at v from all the ports of e. -/
def portCount (e : Aux.V I) (v : V) : ℕ :=
  ∑ p : Gadget.Visit, (active (enabled X e) p * atom ((u.c e).node (inPort p)) v +
    active (enabled X e) p * atom ((u.c e).node (outPort p)) v)

lemma ports_total (v : V) :
    row (∑ i, u.line X i) v = ∑ e, u.portCount X e v := by
  rw [row_many]
  simp_rw [u.line_row]
  exact coordinate_sum (fun e p => active (enabled X e) p * atom ((u.c e).node (inPort p)) v +
    active (enabled X e) p * atom ((u.c e).node (outPort p)) v)

lemma local_degree (e : Aux.V I) (v : V) :
    row (u.internal X h e) v + u.portCount X e v = 2 * present (u.localPart X h e) v := by
  by_cases old : v ∈ (u.c e).old
  · obtain ⟨a,rfl⟩ := ((u.c e).mem_old _).mp old
    have ports : u.portCount X e ((u.c e).node a) =
        portsAt (active (enabled X e)) (active (enabled X e)) a := by
      simp only [portCount,portsAt,atom,(u.c e).inj.eq_iff]
    rw [internal, (u.f e).node_row, ports, pattern]
    simp [present,localPart,Cell.node_used,Bool.toNat]
  · have ne (a : Node) : (u.c e).node a ≠ v := fun eq =>
      old (((u.c e).mem_old _).mpr ⟨a,eq⟩)
    have ports : u.portCount X e v = 0 := by simp [portCount,atom,ne]
    rw [internal, (u.f e).off_node _ _ v old, ports, add_zero]
    rfl

theorem balanced : Balanced (u.tourFlow X h) (u.stations X h) none := by
  intro v
  rw [tourFlow,row_add,row_many,u.ports_total X,← sum_add_distrib]
  simp_rw [u.local_degree X h]
  simp only [tip,add_zero]
  by_cases hv : v ∈ u.stations X h
  · rw [ite_eq_left hv]
    obtain ⟨e,_,inside⟩ := mem_biUnion.mp hv
    rw [sum_eq_single e _ (by simp)]
    · simp [present,inside]
    · intro d _ ne
      have out := disjoint_left.mp (u.local_apart X h ne.symm) inside
      simp [present,out]
  · rw [ite_eq_right hv]
    apply sum_eq_zero
    intro e _
    have out : v ∉ u.localPart X h e := fun hh => hv (u.local_mem X h e hh)
    simp [present,out]

end Input
end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-!
## Connectivity step I: a permutation cannot have just one disagreement

For a predicate closed along every used edge, give each visit the
truth values at its entrance and exit. Along a non-hub row all but at
most one visit have equal values by the local paths. Since the tour
edges identify the two lists up to permutation, every value agrees.
This recovers agreement also on the hub side of each switch.
-/

lemma no_lone_break {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (A B : α → Prop) (track : ∀ x, B x ↔ A (p x))
    (unique : ∀ x y, ¬(A x ↔ B x) → ¬(A y ↔ B y) → x = y) :
    ∀ x, A x ↔ B x := by
  classical
  let wt (x : α) : ℕ := if A x then 1 else 0
  have same (x : α) : wt x = wt (p x) ↔ (A x ↔ B x) := by
    rw [track x]
    by_cases h : A x <;> by_cases h' : A (p x) <;> simp [wt,h,h']
  intro x
  by_contra fail
  have rest : (∑ y ∈ univ.erase x, wt y) = ∑ y ∈ univ.erase x, wt (p y) := by
    apply sum_congr rfl
    intro y hy
    apply (same y).mpr
    by_contra bad
    exact (mem_erase.mp hy).1 (unique y x bad fail)
  have count := (Equiv.sum_comp p wt).symm
  rw [← sum_erase_add _ wt (mem_univ x),
    ← sum_erase_add _ (fun z => wt (p z)) (mem_univ x), rest] at count
  exact fail ((same x).mp (Nat.add_left_cancel count))

lemma moved_slot : ∀ (m : Bool) (w : Gadget.Visit), exitAt m w ≠ w → m = true ∧ w.2 = false := by
  decide

lemma opposite_index {I : Type} (e : Aux.V I) (p : Gadget.Visit) :
    index e (!p.1,p.2) ≠ index e p := by
  intro eq
  have hx : (!p.1) = p.1 := (sides e).injective (Subtype.ext eq)
  cases hp : p.1 <;> simp [hp] at hx

namespace Input

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {s : Scale} {G : SimpleGraph V} {L₀ : Labelling V I}

variable (u : Input s G L₀) (X : Finset I) (h : I)
    (Q : V → Prop) (closed : ClosedBy (u.tourFlow X h) Q)
include closed

lemma across_edge (i : I) (on : i ∉ X) (a : Aux.Visit i) :
    Q (u.departure i a) ↔ Q (u.arrival i (u.P i none a)) :=
  across (u.legal X h) closed (u.contains_bridge X h i on a)

lemma across_cell (e : Aux.V I) (p : Gadget.Visit) (on : enabled X e p.1 = true) :
    Q ((u.c e).node (inPort p)) ↔
      Q ((u.c e).node (outPort (exitAt (exchange X h e) p))) :=
  ((u.f e).follows _ _ Q (u.local_closed X h closed e)).visit _ on

lemma nonhub_same (i : I) (on : i ∉ X) (ne : i ≠ h) :
    ∀ a, Q (u.arrival i a) ↔ Q (u.departure i a) := by
  have bad (a : Aux.Visit i) (fail : ¬(Q (u.arrival i a) ↔ Q (u.departure i a))) :
      exchange X h a.1.val = true ∧ a.2 = false := by
    apply moved_slot (exchange X h a.1.val) (slot i a)
    intro eq
    have step := u.across_cell X h Q closed a.1.val (slot i a) ((enabled_slot _ _ _).mpr on)
    rw [eq] at step
    exact fail step
  apply no_lone_break (u.P i none) (fun a => Q (u.arrival i a))
    (fun a => Q (u.departure i a)) (u.across_edge X h Q closed i on)
  intro a b ha hb
  exact single_switch ne (bad a ha).1 (bad a ha).2 (bad b hb).1 (bad b hb).2

lemma nonhub_ports (e : Aux.V I) (p : Gadget.Visit) (on : enabled X e p.1 = true)
    (ne : index e p ≠ h) :
    Q ((u.c e).node (inPort p)) ↔ Q ((u.c e).node (outPort p)) := by
  have so := u.nonhub_same X h Q closed _ ((enabled_iff X e p).mp on) ne (visit e p)
  change Q ((u.c e).node (inPort (slot (index e p) (visit e p)))) ↔
    Q ((u.c e).node (outPort (slot (index e p) (visit e p)))) at so
  simpa only [slot_visit] using so

/-- Even at a hub switch, the two ports that originally belonged to a
single visit are in the same component of the assembled collection. -/
theorem ports_same (e : Aux.V I) (p : Gadget.Visit) (on : enabled X e p.1 = true) :
    Q ((u.c e).node (inPort p)) ↔ Q ((u.c e).node (outPort p)) := by
  by_cases hub : index e p = h
  · have first := u.across_cell X h Q closed e p on
    by_cases same : exitAt (exchange X h e) p = p
    · rwa [same] at first
    obtain ⟨moved,pass⟩ := moved_slot _ _ same
    let q : Gadget.Visit := (!p.1,p.2)
    have activeQ : enabled X e q.1 = true := coupling X h e moved _
    have ne : index e q ≠ h := hub ▸ opposite_index e p
    have other := u.nonhub_ports X h Q closed e q activeQ ne
    have last := u.across_cell X h Q closed e q activeQ
    have fg : exitAt (exchange X h e) p = q := by simp [q,exitAt,moved,pass]
    have bg : exitAt (exchange X h e) q = p := by
      simp [q,exitAt,moved,pass]
      exact Prod.ext rfl pass.symm
    rw [fg] at first
    rw [bg] at last
    exact first.trans (other.symm.trans last)
  exact u.nonhub_ports X h Q closed e p on hub

theorem row_same (i : I) (on : i ∉ X) (a b : Aux.Visit i) :
    Q (u.arrival i a) ↔ Q (u.arrival i b) := by
  obtain ⟨n,rfl⟩ := u.good.euler i none a b
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let x := (u.P i none)^[n] a
    have step := u.ports_same X h Q closed x.1.val (slot i x) ((enabled_slot _ _ _).mpr on)
    exact ih.trans (step.trans (u.across_edge X h Q closed i on x))

end Input
end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-! ## Connectivity step II: joining each selected row to the hub -/

lemma switched_first : ∀ a b : Gadget.Visit,
    a.2 = false → b.2 = false → a ≠ b → exitAt true a = b := by
  decide

namespace Input
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {s : Scale} {G : SimpleGraph V} {L₀ : Labelling V I}

variable (u : Input s G L₀) (X : Finset I) (h : I)

lemma row_arrives (Q : V → Prop) (closed : ClosedBy (u.tourFlow X h) Q)
    (i : I) (on : i ∉ X) (a : Aux.Visit i) (e : Aux.V I) (p : Gadget.Visit)
    (eq : index e p = i) : Q (u.arrival i a) ↔ Q ((u.c e).node (inPort p)) := by
  subst i
  have hx := u.row_same X h Q closed _ on a (visit e p)
  change Q (u.arrival (index e p) a) ↔
    Q ((u.c e).node (inPort (slot (index e p) (visit e p)))) at hx
  rwa [slot_visit] at hx

lemma switch_agrees (Q : V → Prop) (closed : ClosedBy (u.tourFlow X h) Q)
    (e : Aux.V I) (on : exchange X h e = true)
    (p q : Gadget.Visit) (hp : p.2 = false) (hq : q.2 = false) (ne : p ≠ q) :
    Q ((u.c e).node (inPort p)) ↔ Q ((u.c e).node (inPort q)) := by
  have both := coupling X h e on
  have start := u.across_cell X h Q closed e p (both _)
  rw [on,switched_first p q hp hq ne] at start
  exact start.trans (u.ports_same X h Q closed e q (both _)).symm

omit [Fintype I] [DecidableEq V] [Fintype V] in
lemma merged_at (hub : h ∉ X) (i : I) (on : i ∉ X) (ne : i ≠ h)
    (e : Aux.V I) (hi : i ∈ e.val) (hh : h ∈ e.val) : exchange X h e = true := by
  refine (exchange_iff _ _ _).mpr ⟨hh,fun j => ?_⟩
  have mem : (sides e j).val ∈ ({i,h} : Finset I) :=
    (pair_eq ne hi hh).subset (sides e j).property
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with yes | yes
  · simp [enabled,yes,on]
  · simp [enabled,yes,hub]

omit [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype V] in
lemma site (e : Aux.V I) (i : I) (hi : i ∈ e.val) :
    ∃ p : Gadget.Visit, index e p = i ∧ p.2 = false := by
  obtain ⟨b,hb⟩ := (sides e).surjective ⟨i,hi⟩
  exact ⟨(b,false),congrArg Subtype.val hb,rfl⟩

/-- The first passes of two selected rows are joined at their shared
block if one of the two is the hub. -/
lemma to_hub (hub : h ∉ X) (Q : V → Prop) (closed : ClosedBy (u.tourFlow X h) Q)
    (i : I) (on : i ∉ X) (a : Aux.Visit i) (b : Aux.Visit h) :
    Q (u.arrival i a) ↔ Q (u.arrival h b) := by
  by_cases same : i = h
  · subst i
    exact u.row_same X h Q closed h hub a b
  obtain ⟨e,hi,hh⟩ : ∃ e : Aux.V I, i ∈ e.val ∧ h ∈ e.val :=
    ⟨⟨{i,h},card_pair same⟩,mem_insert_self _ _,mem_insert_of_mem (mem_singleton_self _)⟩
  obtain ⟨p,ip,fp⟩ := site e i hi
  obtain ⟨q,hq,fq⟩ := site e h hh
  have ne : p ≠ q := fun eq => same (ip.symm.trans ((congrArg (index e) eq).trans hq))
  have m := merged_at X h hub i on same e hi hh
  exact (u.row_arrives X h Q closed i on a e p ip).trans
    ((u.switch_agrees X h Q closed e m p q fp fq ne).trans
      (u.row_arrives X h Q closed h hub b e q hq).symm)

lemma from_hub (hub : h ∉ X) (Q : V → Prop) (closed : ClosedBy (u.tourFlow X h) Q)
    (b : Aux.Visit h) (start : Q (u.arrival h b)) :
    ∀ z ∈ u.stations X h, Q z := by
  intro z hz
  obtain ⟨e,_,mem⟩ := mem_biUnion.mp hz
  apply (u.f e).covers (enabled X e) (exchange X h e) Q (u.local_closed X h closed e)
    (coupling X h e) _ z mem
  intro p on
  have active := (enabled_iff X e p).mp on
  have atPort := (u.to_hub X h hub Q closed (index e p) active (visit e p) b).mpr start
  change Q ((u.c e).node (inPort (slot (index e p) (visit e p)))) at atPort
  simpa only [slot_visit] using atPort

include u in
lemma any_visit (i : I) : Nonempty (Aux.Visit i) := by
  apply Fintype.card_pos_iff.mp
  rw [Aux.card_Visit,u.m]
  have := s.enoughLabels
  omega

/-- The entire assembled collection is connected. This remains true
when only a single row is selected. -/
theorem united (hub : h ∉ X) : United (u.tourFlow X h) (u.stations X h) := by
  obtain ⟨b⟩ := u.any_visit h
  intro Q closed x hx y hy hQ
  have start : Q (u.arrival h b) := by
    by_contra bad
    exact u.from_hub X h hub _ (turn (u.legal X h) closed) b bad x hx hQ
  exact u.from_hub X h hub Q closed b start y hy

end Input
end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-! ## Counting the vertices of a candidate -/

namespace Input
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {s : Scale} {G : SimpleGraph V} {L₀ : Labelling V I}

variable (u : Input s G L₀) (X : Finset I) (h : I)

lemma local_size (e : Aux.V I) :
    ((u.localPart X h e).card : ℝ) = quota s X e.val := by
  by_cases off : e.val ⊆ X
  · have dead : live (enabled X e) ≠ true := fun yes => (live_iff X e).mp yes off
    have eq : e.val \ X = ∅ := sdiff_eq_empty_iff_subset.mpr off
    simp [localPart,Cell.used,dead,quota,off,eq]
  have liveBlock := (live_iff X e).mpr off
  have size := (u.c e).used_order (enabled X e) (exchange X h e) liveBlock
  rw [live_count] at size
  have eq := congrArg (fun z : ℕ => (z:ℝ)) size
  push_cast at eq
  rw [quota,ite_eq_right off]
  exact eq_sub_of_add_eq eq

lemma disjoint_parts : (Set.univ : Set (Aux.V I)).PairwiseDisjoint (u.localPart X h) :=
  fun _ _ _ _ ne => u.local_apart X h ne

theorem stations_order :
    ((u.stations X h).card : ℝ) = score s.m s.W s.D X.card := by
  have dis : (↑(univ : Finset (Aux.V I)) : Set _).PairwiseDisjoint (u.localPart X h) :=
    fun _ _ _ _ ne => u.local_apart X h ne
  rw [stations,card_biUnion dis,Nat.cast_sum,← total_quota s u.m X]
  apply sum_bij (fun e _ => e.val)
  · exact fun e _ => Pairs.label_iff.mpr e.property
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · exact fun e he => ⟨⟨e,Pairs.label_iff.mp he⟩,mem_univ _,rfl⟩
  · exact fun e _ => u.local_size X h e

lemma at_peak (hx : X.card = 2*s.k) : ((u.stations X h).card : ℝ) = s.peak := by
  rw [u.stations_order X h,hx, Scale.peak,Nat.cast_mul,Nat.cast_ofNat]

theorem stations_outside (z : V) (hz : z ∈ u.stations X h) : ¬L₀.lab z ⊆ X := by
  obtain ⟨e,_,use⟩ := mem_biUnion.mp hz
  rw [u.regionLabel e z (u.local_sub X h e use)]
  apply (live_iff X e).mp
  by_contra no
  exact notMem_empty z (by simpa only [localPart,Cell.used,ite_eq_right no] using use)

lemma large_stations {e : Aux.V I} (hit : ¬ e.val ⊆ X) : 3 ≤ (u.stations X h).card := by
  have liveBlock := (live_iff X e).mpr hit
  have sub : (u.c e).old ⊆ u.localPart X h e := by
    rw [localPart,Cell.used,ite_eq_left liveBlock]
    exact subset_union_left
  have n := card_le_card (sub.trans (u.local_mem X h e))
  rw [(u.c e).old_size] at n
  omega

lemma tail_free (t : Plus.Term s.k) : Disjoint (u.stations X h) (u.tail t) := by
  rw [stations,disjoint_biUnion_left]
  exact fun e _ => Disjoint.mono_left (u.local_sub X h e) (u.free e t)

lemma both_free (j : Fin (s.k+1)) :
    Disjoint (u.stations X h ∪ u.tail (j,false)) (u.tail (j,true)) :=
  disjoint_union_left.mpr ⟨u.tail_free X h _,u.tailSep _ _ (by simp)⟩

lemma extended_order (hx : X.card = 2*s.k) (j : Fin (s.k+1)) :
    ((u.stations X h ∪ u.tail (j,false) ∪ u.tail (j,true)).card : ℝ) =
      s.peak + 2*s.T := by
  rw [card_union_of_disjoint (u.both_free X h j),card_union_of_disjoint (u.tail_free X h _),
    u.size,u.size,Nat.cast_add,Nat.cast_add,u.at_peak X h hx]
  ring

lemma extended_outside (j : Fin (s.k+1)) (hit : ¬(u.L.anchor j).val ⊆ X)
    (z : V) (hz : z ∈ u.stations X h ∪ u.tail (j,false) ∪ u.tail (j,true)) :
    ¬L₀.lab z ⊆ X := by
  rcases mem_union.mp hz with left|a
  · rcases mem_union.mp left with c|b
    · exact u.stations_outside X h z c
    rw [u.tailLabel _ _ b]
    exact hit
  rw [u.tailLabel _ _ a]
  exact hit

end Input
end
end LargeTransversals.Tour

end

section

namespace LargeTransversals.Tour
open Finset SimpleGraph Comparison Gadget Wire

noncomputable section

/-!
# Assembly and opening of the candidate cycles (Section 4)

The edge collection has the prescribed incidence at every vertex and
is connected by the hub switches. Its support is therefore realized
by a single simple cycle. A surviving anchor has both of its terminal
legs available at consecutive vertices of that cycle.
-/

namespace Input
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    {s : Scale} {G : SimpleGraph V} {L₀ : Labelling V I}

variable (u : Input s G L₀) (X : Finset I) (h : I)

lemma seam_once (hub : h ∉ X) (e : Aux.V I) (hit : ¬e.val ⊆ X) :
    u.tourFlow X h ((u.c e).gap false) ((u.c e).gap true) = 1 := by
  have pos := ((u.f e).joint_used (enabled X e) (exchange X h e)
    ((live_iff X e).mpr hit)).trans_le (u.contains_part X h e _ _)
  exact le_antisymm ((u.united X h hub).simple (u.legal X h) (u.balanced X h)
    (u.large_stations X h hit) _ _) pos

theorem as_cycle (hub : h ∉ X) {e : Aux.V I} (hit : ¬e.val ⊆ X) :
    ∃ C, Route.Cycle G C ∧ C.verts = u.stations X h ∧ C.wt = u.tourFlow X h :=
  (u.united X h hub).cycle (u.legal X h) (u.balanced X h) (u.large_stations X h hit)

theorem as_path (hub : h ∉ X) (j : Fin (s.k+1)) (hit : ¬(u.L.anchor j).val ⊆ X) :
    ∃ Q, Route.Path G Q ∧ Q.verts = u.stations X h ∪ u.tail (j,false) ∪ u.tail (j,true) :=
  path_by_opening (u.legal X h) (u.balanced X h) (u.united X h hub)
    (u.seam_once X h hub _ hit) (u.leg (j,false)) (u.leg (j,true))
    (u.tail_free X h _) (u.both_free X h j)

include u

/-- The two witnesses can be constructed from the same edge collection,
using a row in the chosen anchor as the hub. -/
theorem witnesses (hx : X.card = 2*s.k) :
    (∃ C, Route.Cycle G C ∧ (C.order : ℝ) = s.peak ∧ L₀.outside X C) ∧
    (∃ Q, Route.Path G Q ∧ (Q.order : ℝ) = s.peak + 2*s.T ∧ L₀.outside X Q) := by
  obtain ⟨j,hit⟩ := u.L.anchor_outside X hx
  obtain ⟨i,_,hub⟩ := not_subset.mp hit
  constructor
  · obtain ⟨C,cyc,used,_⟩ := u.as_cycle X i hub hit
    refine ⟨C,cyc,?_,?_⟩
    · rw [Route.order,used]; exact u.at_peak X i hx
    · unfold Labelling.outside
      rw [used]
      exact u.stations_outside X i
  · obtain ⟨Q,path,used⟩ := u.as_path X i hub j hit
    refine ⟨Q,path,?_,?_⟩
    · rw [Route.order,used]; exact u.extended_order X i hx j
    · unfold Labelling.outside
      rw [used]
      exact u.extended_outside X i j hit

theorem candidates : Candidates s G L₀ where
  cycle X hx := (u.witnesses X hx).1
  path X hx := (u.witnesses X hx).2

end Input
end
end LargeTransversals.Tour

end
