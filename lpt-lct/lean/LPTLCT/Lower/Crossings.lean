module

public import LPTLCT.Lower.Foundation
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
## Accounting for a walk by its edges

For a path or cycle we use a symmetric matrix of incidences. In the other
direction we allow integer weights so that a collection of paths can simply
be added. A connected collection with the right degrees and at least three
vertices automatically gives a genuine simple path or cycle.
-/

abbrev Flux (V : Type*) := V → V → ℕ

variable {V : Type*} {x y z : V} {G : SimpleGraph V} {a : Flux V}

def Legal (G : SimpleGraph V) (a : Flux V) : Prop :=
  (∀ x y, a x y = a y x) ∧ ∀ x y, 0 < a x y → G.Adj x y

def ClosedBy (a : Flux V) (P : V → Prop) : Prop :=
  ∀ x y, 0 < a x y → P x → P y

def United (a : Flux V) (U : Finset V) : Prop :=
  ∀ P : V → Prop, ClosedBy a P → ∀ x ∈ U, ∀ y ∈ U, P x → P y

def row [Fintype V] (a : Flux V) (x : V) := ∑ y, a x y

def flux (a : Flux V) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, a x y

variable [DecidableEq V]

def rim [Fintype V] (a : Flux V) (S : Finset V) := flux a S Sᶜ

def tip (b : Option (V × V)) (v : V) : ℕ :=
  match b with
  | none => 0
  | some (x,y) => (if x = v then 1 else 0) + (if y = v then 1 else 0)

def mouths (b : Option (V × V)) (S : Finset V) := ∑ v ∈ S, tip b v

def Balanced [Fintype V] (a : Flux V) (U : Finset V) (b : Option (V × V)) : Prop :=
  ∀ v, row a v + tip b v = if v ∈ U then 2 else 0

@[simp] lemma mouths_none (S : Finset V) : mouths none S = 0 := by simp [mouths,tip]

@[simp] lemma mouths_some (x y : V) (S : Finset V) :
    mouths (some (x,y)) S =
    (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
  simp [mouths,tip,sum_add_distrib]

lemma mouths_le (b : Option (V × V)) (S : Finset V) : mouths b S ≤ 2 := by
  cases b with
  | none => simp
  | some p => rw [mouths_some]; split_ifs <;> decide

namespace Route

def wt (Q : Route V) : Flux V :=
  fun x y => if s(x,y) ∈ Q.links then 1 else 0

@[simp] theorem wt_pos {Q : Route V} : 0 < Q.wt x y ↔ s(x,y) ∈ Q.links := by
  unfold wt
  split <;> simp_all

theorem wt_le (Q : Route V) (x y : V) : Q.wt x y ≤ 1 := by
  unfold wt
  split <;> decide

theorem read_legal (p : G.Walk x y) : Legal G (read p).wt := by
  constructor
  · intro u v
    simp only [wt,Sym2.eq_swap (a:=u) (b:=v)]
  · intro u v h
    exact p.adj_of_mem_edges (List.mem_toFinset.mp (wt_pos.mp h))

omit [DecidableEq V] in
private lemma constant (P : V → Prop) (p : G.Walk x y)
    (h : ∀ u v, s(u,v) ∈ p.edges → P u → P v) (v : V) (hv : v ∈ p.support) :
    P x ↔ P v := by
  induction p with
  | nil => simp at hv; subst v; rfl
  | @cons i j k a p ih =>
    have step : P i ↔ P j :=
      ⟨h i j (by simp), h j i (by rw [Sym2.eq_swap]; simp)⟩
    rw [Walk.support_cons,List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · exact step.trans (ih (fun u w hw => h u w (by simp [hw])) hv)

theorem read_united (p : G.Walk x y) : United (read p).wt (read p).verts := by
  intro P h v hv w hw
  have flat := constant P p (fun u v h' => h u v (wt_pos.mpr (List.mem_toFinset.mpr h')))
  exact (flat w (List.mem_toFinset.mp hw)).mp ∘ (flat v (List.mem_toFinset.mp hv)).mpr

variable [Fintype V]

private lemma endpoints {u v : V} (ne : u ≠ v) (z : V) :
    (∑ w : V, if s(u,v) = s(z,w) then 1 else 0 : ℕ) =
    (if u = z then 1 else 0) + (if v = z then 1 else 0) := by
  by_cases h : u = z
  · subst z
    simp [ne.symm]
  by_cases hv : v = z
  · subst z
    simp [ne]
  simp [h,hv]

private lemma stepSum (p : G.Walk x y) (v : V) :
    (∑ u, p.edges.count s(v,u)) + (if x=v then 1 else 0) + (if y=v then 1 else 0)
    = 2 * p.support.count v := by
  induction p with
  | @nil x =>
    simp only [Walk.edges_nil,Walk.support_nil,List.count_nil,List.count_cons,
      beq_iff_eq,sum_const_zero]
    omega
  | @cons x z y a p ih =>
    simp only [Walk.edges_cons,Walk.support_cons,List.count_cons,beq_iff_eq,sum_add_distrib]
    rw [endpoints a.ne]
    omega

private lemma countIndicator {A : Type*} [DecidableEq A] {l : List A} (h : l.Nodup) (u : A) :
    l.count u = if u ∈ l.toFinset then 1 else 0 := by
  by_cases mem : u ∈ l
  · simp [mem,List.count_eq_one_of_mem h mem]
  simp [mem,List.count_eq_zero_of_not_mem mem]

theorem read_path (p : G.Walk x y) (hp : p.IsPath) :
    Balanced (read p).wt (read p).verts (some (x,y)) := by
  intro v
  have h := stepSum p v
  simp_rw [countIndicator hp.isTrail.edges_nodup,countIndicator hp.support_nodup] at h
  simp only [read,wt,row,tip]
  rw [← Nat.add_assoc]
  refine h.trans ?_
  change 2 * (if v ∈ p.support.toFinset then 1 else 0) =
      (if v ∈ p.support.toFinset then 2 else 0)
  split <;> decide

theorem read_cycle (p : G.Walk x x) (hp : p.IsCycle) :
    Balanced (read p).wt (read p).verts none := by
  intro v
  have h := stepSum p v
  have eq : p.support.toFinset = p.support.tail.toFinset := by
    have mem := p.end_mem_tail_support hp.not_nil
    calc
      _ = (x :: p.support.tail).toFinset := congrArg _ p.cons_tail_support.symm
      _ = _ := by rw [List.toFinset_cons,insert_eq_of_mem (List.mem_toFinset.mpr mem)]
  have cnt : p.support.count v =
      p.support.tail.count v + if x=v then 1 else 0 := by
    simpa only [List.count_cons,beq_iff_eq] using
      congrArg (List.count v) p.cons_tail_support.symm
  simp_rw [countIndicator hp.isTrail.edges_nodup,cnt,countIndicator hp.support_nodup] at h
  simp only [read,wt,row,tip,eq]
  split_ifs at h ⊢ <;> omega

end Route
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Cuts of a path or a cycle -/

variable {V : Type*} {a : Flux V} {G : SimpleGraph V} {S T U : Finset V}
  {x y : V} {b : Option (V × V)}

lemma Legal.flip (leg : Legal G a) (x y : V) : a x y = a y x := leg.1 _ _
lemma Legal.diag (leg : Legal G a) (x : V) : a x x = 0 :=
  Nat.eq_zero_of_not_pos (fun h => (leg.2 x x h).ne rfl)

lemma Legal.flux_symm (leg : Legal G a) (S T : Finset V) : flux a S T = flux a T S := by
  unfold flux
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => leg.1 x y

lemma flux_mono (a : Flux V) {S' T' : Finset V} (s : S ⊆ S') (t : T ⊆ T') :
    flux a S T ≤ flux a S' T' :=
  (sum_le_sum fun _ _ => sum_le_sum_of_subset t).trans (sum_le_sum_of_subset s)

lemma flux_one (a : Flux V) (s : x ∈ S) (t : y ∈ T) : a x y ≤ flux a S T :=
  (single_le_sum (f:=a x) (fun _ _ => Nat.zero_le _) t).trans
    (single_le_sum (f:=fun i => ∑ j ∈ T, a i j) (fun _ _ => Nat.zero_le _) s)

lemma flux_zero (h : ∀ x ∈ S, ∀ y ∈ T, 0 < a x y → False) : flux a S T = 0 :=
  sum_eq_zero (fun x hx => sum_eq_zero fun y hy => Nat.eq_zero_of_not_pos (h x hx y hy))

variable [DecidableEq V]

lemma Legal.internal_even (leg : Legal G a) (S : Finset V) :
    ∃ m, flux a S S = 2*m := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [flux]⟩
  | @insert x S hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + ∑ z ∈ S, a x z,?_⟩
    unfold flux at *
    simp only [sum_insert hx,leg.diag,sum_add_distrib,hm]
    rw [sum_congr (s₁:=S) (f:=fun z => a z x) rfl (fun z _ => leg.flip z x)]
    ring

variable [Fintype V]

omit [DecidableEq V] in
lemma entry_le_row (a : Flux V) (x y : V) : a x y ≤ row a x :=
  single_le_sum (f:=a x) (fun _ _ => Nat.zero_le _) (mem_univ _)

lemma Balanced.row_le (bal : Balanced a U b) (x : V) : row a x ≤ 2 := by
  have h := bal x
  split at h <;> omega

lemma Balanced.active (bal : Balanced a U b) (h : 0 < a x y) : x ∈ U := by
  by_contra out
  have eq := bal x
  rw [ite_eq_right out] at eq
  have := entry_le_row a x y
  omega

lemma Balanced.tip_mem (bal : Balanced a U b) (h : 0 < tip b x) : x ∈ U := by
  by_contra out
  have eq := bal x
  rw [ite_eq_right out] at eq
  omega

lemma Balanced.cap (bal : Balanced a U b) (S : Finset V) :
    flux a S univ + mouths b S = 2*(S ∩ U).card := by
  have eq := sum_congr (s₁:=S) rfl (fun x _ => bal x)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_comm] at eq
  exact eq

lemma Balanced.budget (bal : Balanced a U b) (S : Finset V) :
    flux a S univ + mouths b S ≤ 2*S.card :=
  (bal.cap S).trans_le (Nat.mul_le_mul_left _ (card_le_card inter_subset_left))

lemma Legal.parity (leg : Legal G a) (bal : Balanced a U b) (S : Finset V) :
    rim a S % 2 = mouths b S % 2 := by
  have eq := bal.cap S
  have part : flux a S S + rim a S = flux a S univ := by
    unfold rim flux
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => sum_add_sum_compl S (a x))
  obtain ⟨m,hm⟩ := leg.internal_even S
  omega

omit [Fintype V] [DecidableEq V] in
lemma United.crosses (con : United a U) (S : Finset V)
    (hit : ∃ x ∈ U, x ∈ S) (exit : ∃ y ∈ U, y ∉ S) :
    ∃ x ∈ S, ∃ y ∉ S, 0 < a x y := by
  obtain ⟨x,hx,xs⟩ := hit
  obtain ⟨y,hy,ys⟩ := exit
  by_contra! closed
  apply ys
  exact con (· ∈ S) (fun a b h ha => by
    by_contra hb
    exact (not_lt.mpr (closed a ha b hb)) h) x hx y hy xs

lemma United.exit_count (con : United a U) (leg : Legal G a) (bal : Balanced a U b)
    (S : Finset V) (hit : ∃ x ∈ U, x ∈ S) (exit : ∃ y ∈ U, y ∉ S) :
    2 ≤ rim a S + mouths b S := by
  obtain ⟨x,hx,y,hy,h⟩ := con.crosses S hit exit
  have pos : 0 < rim a S := h.trans_le (flux_one a hx (mem_compl.mpr hy))
  have := leg.parity bal S
  omega

omit [Fintype V] [DecidableEq V] in
lemma outside_of_large (small : S.card < U.card) : ∃ y ∈ U, y ∉ S := by
  by_contra! inc
  exact Nat.not_le_of_lt small (card_le_card (fun y hy => inc y hy))

/-- Charge an edge leaving S at its unique end inside S. -/
lemma rim_entry (a : Flux V) (hx : x ∈ S) (hy : y ∉ S) : a x y ≤ rim a S :=
  flux_one a hx (mem_compl.mpr hy)

omit [DecidableEq V] in
lemma row_unique {z : V} (a : Flux V) (x : V) (H : ∀ y, 0 < a x y → y = z) :
    row a x = a x z := by
  exact sum_eq_single z (fun y _ ne => Nat.eq_zero_of_not_pos fun h => ne (H y h))
    (fun h => (h (mem_univ _)).elim)

/-- If the boundary crosses a single pair of vertices, compute it exactly. -/
lemma rim_single {u v : V} (a : Flux V) (S : Finset V) (hu : u ∈ S) (hv : v ∉ S)
    (only : ∀ x ∈ S, ∀ y ∉ S, 0 < a x y → x=u ∧ y=v) : rim a S = a u v := by
  unfold rim flux
  rw [sum_eq_single u _ (fun n => (n hu).elim),
      sum_eq_single v _ (fun bad => (bad (mem_compl.mpr hv)).elim)]
  · intro y hy ne
    exact Nat.eq_zero_of_not_pos (fun h => ne (only u hu y (mem_compl.mp hy) h).2)
  · intro x hx ne
    apply sum_eq_zero
    exact fun y hy => Nat.eq_zero_of_not_pos (fun h => ne (only x hx y (mem_compl.mp hy) h).1)

lemma United.simple (con : United a U) (leg : Legal G a) (bal : Balanced a U b)
    (large : 3 ≤ U.card) (x y : V) : a x y ≤ 1 := by
  by_contra! bad
  have pos : 0 < a x y := by omega
  have ne := (leg.2 x y pos).ne
  have exit := outside_of_large (U:=U) (S:={x,y}) (by simp [ne]; omega)
  obtain ⟨v,hv,w,hw,e⟩ := con.crosses {x,y} ⟨x,bal.active pos,by simp⟩ exit
  simp only [mem_insert,mem_singleton] at hv hw
  have capacity : ∀ i j, 1 < a i j → w ≠ j → 0 < a i w → False := by
    intro i j high different low
    have size := sum_le_sum_of_subset (f:=a i) (subset_univ ({w,j} : Finset V))
    rw [sum_pair different] at size
    have lim := bal.row_le i
    unfold row at lim
    omega
  rcases hv with h | h <;> subst v
  · exact capacity _ _ bad (fun h => hw (Or.inr h)) e
  · rw [leg.flip x y] at bad
    exact capacity _ _ bad (fun h => hw (Or.inl h)) e

end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Realizing a prescribed collection of edges as a single route -/

open Route
variable {V : Type*} {a : Flux V} {G : SimpleGraph V} {S U : Finset V}
  {x y : V} {b : Option (V × V)}

def Legal.graph (leg : Legal G a) : SimpleGraph V where
  Adj u v := 0 < a u v
  symm := ⟨by intro i j h; rw [leg.flip]; exact h⟩
  loopless := ⟨fun i h => (leg.2 _ _ h).ne rfl⟩

lemma Legal.sub (leg : Legal G a) : leg.graph ≤ G := fun _ _ => leg.2 _ _

lemma ClosedBy.along (leg : Legal G a) {P : V → Prop} (f : ClosedBy a P)
    (walk : leg.graph.Reachable x y) (hx : P x) : P y := by
  obtain ⟨p⟩ := walk
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (f _ _ e hx)

lemma United.reach (leg : Legal G a) (con : United a U)
    (hx : x ∈ U) (hy : y ∈ U) : leg.graph.Reachable x y := by
  apply con (leg.graph.Reachable x) _ x hx y hy (.refl _)
  intro v w e h
  exact h.trans (SimpleGraph.Adj.reachable (G:=leg.graph) e)

variable [Fintype V] [DecidableEq V]

/-- A path or cycle found on the support already uses every prescribed edge. -/
lemma United.exhaust (con : United a U) (bal : Balanced a U b) (c : Flux V)
    (valid : Legal G c) (other : Balanced c S b) (ne : S.Nonempty)
    (less : ∀ i j, c i j ≤ a i j) : S=U ∧ c=a := by
  have cmp : ∀ v, row c v ≤ row a v :=
    fun v => sum_le_sum (fun w _ => less v w)
  have sub : S ⊆ U := by
    intro i h
    have left := other i
    have right := bal i
    rw [ite_eq_left h] at left
    by_contra hx
    rw [ite_eq_right hx] at right
    have := cmp i
    omega
  have exactRows : ∀ i ∈ S, ∀ j, c i j = a i j := by
    intro i hi j
    have l := other i
    have r := bal i
    rw [ite_eq_left hi] at l
    rw [ite_eq_left (sub hi)] at r
    have eq : row c i = row a i := by omega
    exact (sum_eq_sum_iff_of_le (s:=univ) (fun z _ => less i z)).mp eq j (mem_univ _)
  have covered : U ⊆ S := by
    obtain ⟨x,hx⟩ := ne
    have closed : ClosedBy a (· ∈ S) := by
      intro i j pos inside
      rw [← exactRows i inside,valid.flip] at pos
      exact other.active pos
    exact fun y hy => con _ closed x (sub hx) y hy hx
  refine ⟨Subset.antisymm sub covered,?_⟩
  funext i j
  by_cases hi : i ∈ S
  · exact exactRows i hi j
  have : a i j = 0 := Nat.eq_zero_of_not_pos fun h => hi (covered (bal.active h))
  exact le_antisymm (less _ _) (this ▸ (Nat.zero_le _))

omit [Fintype V] in
private lemma weight_on (leg : Legal G a) (p : leg.graph.Walk x y) (i j : V) :
    (read p).wt i j ≤ a i j := by
  rcases Nat.eq_zero_or_pos ((read p).wt i j) with eq | pos
  · rw [eq]; exact Nat.zero_le _
  have e : leg.graph.Adj i j := p.adj_of_mem_edges (List.mem_toFinset.mp (wt_pos.mp pos))
  exact ((read p).wt_le i j).trans e

theorem United.path (con : United a U) (leg : Legal G a)
    (bal : Balanced a U (some (x,y))) :
    ∃ Q, Path G Q ∧ Q.verts = U ∧ Q.wt = a := by
  have ix : x ∈ U := bal.tip_mem (by simp [tip])
  have iy : y ∈ U := bal.tip_mem (by simp [tip])
  obtain ⟨p,hp⟩ := (con.reach leg ix iy).exists_isPath
  exact ⟨read p,monotone_path leg.sub ⟨x,y,p,hp,rfl⟩,
    con.exhaust bal _ (read_legal p) (read_path p hp)
      ⟨x,List.mem_toFinset.mpr p.start_mem_support⟩ (weight_on leg p)⟩

/-- A positive edge in a connected even collection cannot be a bridge. -/
lemma Legal.detour (leg : Legal G a) (bal : Balanced a U none)
    (h : a x y = 1) : (leg.graph.deleteEdges {s(x,y)}).Reachable x y := by
  classical
  let H := leg.graph.deleteEdges {s(x,y)}
  let S := univ.filter (fun v => H.Reachable x v)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,.refl _⟩
  by_contra bad
  have hy : y ∉ S := fun out => bad (mem_filter.mp out).2
  have only : ∀ i ∈ S, ∀ j ∉ S, 0 < a i j → i=x ∧ j=y := by
    intro i hi j hj e
    have same : s(i,j) = s(x,y) := by
      by_contra diff
      have adj : H.Adj i j := deleteEdges_adj.mpr ⟨e,diff⟩
      exact hj (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans adj.reachable⟩)
    rcases Sym2.eq_iff.mp same with ok | wrong
    · exact ok
    exact False.elim (hy (wrong.1 ▸ hi))
  have parity := leg.parity bal S
  rw [rim_single a S hx hy only,h,mouths_none] at parity
  omega

theorem United.cycle (con : United a U) (leg : Legal G a) (bal : Balanced a U none)
    (large : 3 ≤ U.card) : ∃ Q, Cycle G Q ∧ Q.verts = U ∧ Q.wt = a := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨y,hy⟩ : ∃ y, 0 < a x y := by
    by_contra! no
    have empty : row a x = 0 := sum_eq_zero (fun y _ => Nat.eq_zero_of_le_zero (no y))
    have d := bal x
    simp [hx,tip,empty] at d
  have one := le_antisymm (con.simple leg bal large x y) hy
  obtain ⟨u,w,cy,_⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp
    (show leg.graph.Adj x y ∧ _ from ⟨hy,leg.detour bal one⟩)
  exact ⟨read w,monotone_cycle leg.sub ⟨u,w,cy,rfl⟩,
    con.exhaust bal _ (read_legal w) (read_cycle w cy)
      ⟨u,List.mem_toFinset.mpr w.start_mem_support⟩ (weight_on leg w)⟩

end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Adding edge collections and concatenating stretches of vertices -/

namespace Wire
variable {V J : Type*} {a c : Flux V} {P : V → Prop} {x y : V}
    {G : SimpleGraph V} {U W : Finset V}

theorem turn (ok : Legal G a) (closed : ClosedBy a P) : ClosedBy a (fun z => ¬P z) := by
  intro i j e hi hj
  exact hi (closed _ _ (by rw [ok.flip]; exact e) hj)

lemma across (ok : Legal G a) (closed : ClosedBy a P) (h : 0 < a x y) :
    P x ↔ P y := ⟨closed x y h,closed y x (by rw [ok.flip]; exact h)⟩

lemma add_legal (ha : Legal G a) (hc : Legal G c) : Legal G (a+c) := by
  constructor
  · intro u v
    simp only [Pi.add_apply,ha.flip u v,hc.flip u v]
  · intro u v h
    change 0 < a u v + c u v at h
    rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
    · exact ha.2 u v h
    exact hc.2 u v h

lemma take_closed (h : ClosedBy (a+c) P) : ClosedBy a P ∧ ClosedBy c P :=
  ⟨fun x y hx => h x y (Nat.add_pos_left hx _),fun x y hx => h x y (Nat.add_pos_right _ hx)⟩

lemma mono_closed (h : ClosedBy c P) (le : ∀ x y, a x y ≤ c x y) : ClosedBy a P :=
  fun x y e => h x y (e.trans_le (le x y))

lemma many_legal [Fintype J] {f : J → Flux V} (ok : ∀ j, Legal G (f j)) :
    Legal G (∑ j, f j) := by
  classical
  suffices ∀ S : Finset J, Legal G (∑ j ∈ S, f j) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨fun _ _ => rfl,fun _ _ h => False.elim ((Nat.lt_irrefl _) h)⟩
  | @insert i S notin ih =>
    rw [sum_insert notin]
    exact add_legal (ok i) ih

lemma among [Fintype J] (f : J → Flux V) (j : J) (x y : V) :
    f j x y ≤ (∑ i, f i) x y := by
  simp only [sum_apply]
  exact single_le_sum (f:=fun i => f i x y) (fun _ _ => Nat.zero_le _) (mem_univ j)

lemma row_add [Fintype V] (a c : Flux V) (v : V) :
    row (a+c) v = row a v + row c v := by simp [row,sum_add_distrib]

lemma row_many [Fintype V] [Fintype J] (f : J → Flux V) (v : V) :
    row (∑ i, f i) v = ∑ i, row (f i) v := by
  simp only [row,sum_apply]
  rw [sum_comm]

variable [DecidableEq V]

def atom (x v : V) : ℕ := if x=v then 1 else 0
def present (U : Finset V) (v : V) : ℕ := if v ∈ U then 1 else 0
def bar (x y : V) : Flux V := fun u v => atom x u * atom y v + atom y u * atom x v

@[simp] lemma atom_same (x : V) : atom x x = 1 := by simp [atom]
@[simp] lemma present_same (x y : V) : present {x} y = atom x y := by
  simp [present,atom,eq_comm]

lemma present_union (apart : Disjoint U W) (v : V) :
    present (U ∪ W) v = present U v + present W v := by
  by_cases hv : v ∈ U
  · have ne := disjoint_left.mp apart hv
    simp [present,hv,ne]
  simp [present,hv]

lemma bar_legal (h : G.Adj x y) : Legal G (bar x y) := by
  constructor
  · intro u v
    unfold bar
    ring
  · intro u v edge
    unfold bar atom at edge
    split_ifs at edge <;> first | omega | (subst_vars; assumption) | (subst_vars; exact h.symm)

lemma bar_pos (x y : V) : 0 < bar x y x y := by simp [bar]

lemma bar_iff {i j : V} : 0 < bar x y i j ↔ s(x,y) = s(i,j) := by
  rw [Sym2.eq_iff]
  unfold bar atom
  split_ifs <;> simp_all

lemma row_bar [Fintype V] (x y z : V) :
    row (bar x y) z = atom x z + atom y z := by
  unfold row bar
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have one (t : V) : ∑ i, atom t i = 1 := by simp [atom]
  rw [one,one,Nat.mul_one,Nat.mul_one]

end Wire
open Wire

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {x y z : V} {U W : Finset V}

/-- A leg starts at x and includes its destination y in the new vertices U. -/
structure Leg (G : SimpleGraph V) (x y : V) (U : Finset V) where
  a : Flux V
  legal : Legal G a
  row_eq : ∀ v, row a v + atom y v = atom x v + 2*present U v
  carry : ∀ P : V → Prop, ClosedBy a P → P x → P y ∧ ∀ v ∈ U, P v

/-- A strand has both ends external to the set of introduced vertices. -/
structure Strand (G : SimpleGraph V) (x y : V) (U : Finset V) where
  a : Flux V
  legal : Legal G a
  row_eq : ∀ v, row a v = atom x v + atom y v + 2*present U v
  carry : ∀ P : V → Prop, ClosedBy a P → P x → P y ∧ ∀ v ∈ U, P v

namespace Leg

def nil (G : SimpleGraph V) (x : V) : Leg G x x ∅ where
  a := 0
  legal := ⟨fun _ _ => rfl,fun _ _ h => False.elim ((Nat.lt_irrefl _) h)⟩
  row_eq v := by simp [row,present]
  carry _ _ h := ⟨h,by simp⟩

def single (e : G.Adj x y) : Leg G x y {y} where
  a := bar x y
  legal := bar_legal e
  row_eq v := by rw [row_bar,present_same]; omega
  carry P h hx := by
    have hy := h _ _ (bar_pos _ _) hx
    exact ⟨hy, by simpa using hy⟩

def join (l : Leg G x y U) (r : Leg G y z W) (dis : Disjoint U W) :
    Leg G x z (U ∪ W) where
  a := l.a + r.a
  legal := add_legal l.legal r.legal
  row_eq v := by
    rw [row_add,present_union dis]
    have := l.row_eq v
    have := r.row_eq v
    omega
  carry P h hx := by
    obtain ⟨hl,hr⟩ := take_closed h
    obtain ⟨hy,allL⟩ := l.carry P hl hx
    obtain ⟨hz,allR⟩ := r.carry P hr hy
    exact ⟨hz,fun v hv => (mem_union.mp hv).elim (allL v) (allR v)⟩

def finish (l : Leg G x y U) (e : G.Adj y z) : Strand G x z U where
  a := l.a + bar y z
  legal := add_legal l.legal (bar_legal e)
  row_eq v := by rw [row_add,row_bar]; have := l.row_eq v; omega
  carry P h hx := by
    obtain ⟨hl,hr⟩ := take_closed h
    obtain ⟨hy,allL⟩ := l.carry P hl hx
    exact ⟨hr _ _ (bar_pos _ _) hy,allL⟩

def cast (l : Leg G x y U) (h : U = W) : Leg G x y W := h ▸ l

theorem leg_eq (l : Leg G x y U) (P : V → Prop) (h : ClosedBy l.a P) : P x ↔ P y := by
  refine ⟨fun hx => (l.carry P h hx).1,?_⟩
  intro hy
  by_contra bad
  exact (l.carry _ (turn l.legal h) bad).1 hy

end Leg

theorem Strand.same (l : Strand G x y U) (P : V → Prop) (h : ClosedBy l.a P) :
    P x ↔ P y := by
  refine ⟨fun hx => (l.carry P h hx).1,?_⟩
  intro hy
  by_contra bad
  exact (l.carry _ (turn l.legal h) bad).1 hy

end LargeTransversals

end
