module

public import LPTLCT.Lower.Assembly

@[expose] public section

section

/-! # Exact orders of the subdivided matching edge and terminal padding -/

namespace LargeTransversals.Piece

open Finset Comparison

structure Division (s : Scale) (n : ℕ) where
  special : Fin (10*s.r+1) → ℕ
  big : ∀ j, s.D ≤ special j
  even : ∀ j, special j % 2 = 0
  sum : (∑ j, special j) + 10*s.r = heavySize s
  balanced : ∀ j, s.W ≤ 10*(s.D+2+10*s.r+(10*s.r+1)*(special j+2))
  extra : ℕ
  padding : Fin extra → ℕ
  bounds : ∀ j, s.D ≤ padding j ∧ padding j ≤ 2*s.D
  total : Size.unpadded s + (∑ j, padding j) = n

namespace Division

/-- Split a prescribed number of pairs as evenly as possible over t pieces. -/
theorem distribute (t x d : ℕ) (pos : 1 ≤ t) (room : t*d ≤ x) :
    ∃ f : Fin t → ℕ, (∀ j, 2*d ≤ f j) ∧ (∀ j, f j % 2 = 0) ∧
      (∑ j, f j) = 2*x ∧ (∀ j, 2*x ≤ t*(f j+2)) ∧
      ∀ j k, f j ≤ f k + 2 := by
  have rem := Nat.mod_lt x pos
  obtain ⟨A,_,_,card⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset (Fin t)))
    (show (∅ : Finset (Fin t)).card ≤ x%t by simp) (by rw [card_fin]; omega)
  have lo : d ≤ x/t := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  let f := fun j : Fin t => 2*(x/t) + (if j ∈ A then 2 else 0)
  have base (j) : 2*(x/t) ≤ f j ∧ f j ≤ 2*(x/t) + 2 := by
    unfold f
    split <;> omega
  refine ⟨f,fun j => by have := base j; omega,?_,?_,?_,?_⟩
  · intro j
    unfold f
    split <;> omega
  · unfold f
    rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul,sum_ite_mem,univ_inter,sum_const,
      smul_eq_mul,card]
    linarith only [Nat.mod_add_div x t]
  · intro j
    have := Nat.mul_le_mul_left t (base j).1
    linarith only [this,rem,Nat.mod_add_div x t]
  · exact fun j k => by have := base j; have := base k; omega

theorem special_room (s : Scale) : (10*s.r+1)*s.D + 10*s.r ≤ heavySize s := by
  have grow : s.r ≤ s.r^2*s.k :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) s.r).trans
      (by simpa using Nat.mul_le_mul_left (s.r^2) s.kpos)
  have big := s.large
  rw [Nat.mul_assoc] at big
  have enough : 20*s.r+4 ≤ 2*s.a := by
    have := s.rpos
    have := s.many
    omega
  have a := Nat.mul_le_mul_right s.D enough
  have d := Nat.mul_le_mul_left (10*s.r+2) (show 1 ≤ s.D by have := s.dpos; omega)
  have spec := heavySize_spec s
  unfold Scale.W at spec
  linarith only [a,d,spec]

theorem split_special (s : Scale) (even : Even s.D) :
    ∃ f : Fin (10*s.r+1) → ℕ, (∀ j, s.D ≤ f j) ∧
      (∀ j, f j % 2 = 0) ∧ (∑ j, f j) + 10*s.r = heavySize s ∧
      (∀ j, s.W ≤ 10*(s.D+2+10*s.r+(10*s.r+1)*(f j+2))) ∧
      ∀ j k, f j ≤ f k + 2 := by
  have room := special_room s
  have twice : s.D = 2*(s.D/2) := by have := Nat.even_iff.mp even; omega
  let x := (heavySize s - 10*s.r)/2
  have sum : 2*x + 10*s.r = heavySize s := by
    unfold x
    have ev : heavySize s % 2 = 0 := by
      unfold heavySize
      rw [Nat.mul_assoc]
      omega
    omega
  have fits : (10*s.r+1)*(s.D/2) ≤ x := by
    have := congrArg ((10*s.r+1) * ·) twice
    linarith only [this,room,sum]
  obtain ⟨f,big,ev,tot,bal,diff⟩ :=
    distribute (10*s.r+1) x (s.D/2) (by omega) fits
  refine ⟨f,fun j => twice.le.trans (big j),ev,by rw [tot,sum],?_,diff⟩
  intro j
  have := bal j
  have := heavySize_spec s
  omega

theorem of_padding (s : Scale) (n a t : ℕ) (even : Even s.D) (small : t < s.D)
    (total : n = Size.unpadded s + a*s.D + (s.D+t)) :
    Nonempty (Division s n) := by
  obtain ⟨f,big,ev,tot,bal,_⟩ := split_special s even
  let pad : Fin (a+1) → ℕ := fun j => s.D + (if j = Fin.last a then t else 0)
  refine ⟨f,big,ev,tot,bal,a+1,pad,?_,?_⟩
  · intro j
    unfold pad
    split <;> omega
  · unfold pad
    rw [sum_add_distrib,sum_const,card_fin,smul_eq_mul,Nat.succ_mul]
    simp only [sum_ite_eq',mem_univ,ite_true]
    omega

theorem exists_division (C₀ r k n : ℕ) (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (size : 8*(Size.auxOrder C₀ r k)^3 ≤ n) :
    Nonempty (Division (Size.parameters C₀ r k n big hr hk size) n) := by
  obtain ⟨even,a,t,small,total⟩ := Size.fit C₀ r k n big hr hk size
  exact of_padding _ n a t even small total

end Division

end LargeTransversals.Piece

end

section

/-!
# The local graph supplied by one piece

Vertices of the piece occur in their prescribed order along the Hamilton path.
Centers are external vertices. They do not contribute to the order or to
internal connectivity or minimum degree.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph

/-- Specification of the external incidences of one piece. -/
structure Spec (C : Type*) (b : ℕ) where
  shade : C → Bool
  first : Bool
  single : C → Bool
  entry : Option C
  exit : Option C

variable {C : Type*} {b r d h : ℕ}

namespace Spec

def tint (s : Spec C b) (i : ℕ) : Bool :=
  if i % 2 = 0 then s.first else !s.first

def color (s : Spec C b) (i : Fin b) : Bool := s.tint i.val

def demand (s : Spec C b) (d : ℕ) (x : C) : ℕ :=
  if s.single x then 1 else d

/-- Padding pieces can have odd order. Prescribed ends only occur on even pieces. -/
structure Valid (s : Spec C b) : Prop where
  enter : ∀ x, s.entry = some x → s.shade x ≠ s.first
  leave : ∀ x, s.exit = some x → s.shade x ≠ s.tint (b-1)
  padding : b % 2 ≠ 0 → s.entry = none ∧ s.exit = none

end Spec

/-- The graph induced by the piece together with its listed incidences. -/
def attach (inner : SimpleGraph (Fin b)) (contact : C → Finset (Fin b)) :
    SimpleGraph (Fin b ⊕ C) where
  Adj
    | .inl i, .inl j => inner.Adj i j
    | .inr x, .inl i => i ∈ contact x
    | .inl i, .inr x => i ∈ contact x
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (i|x) (j|y) hij
    · exact hij.symm
    all_goals exact hij
  loopless := by
    constructor
    rintro (i|x)
    · exact inner.loopless.irrefl i
    · exact id

/-- The complete local interface of Lemma 7.1. The chain field specifies
the path by all its edges, including the edge required to close an opening. -/
structure Result (s : Spec C b) (r d h : ℕ) where
  inner : SimpleGraph (Fin b)
  contact : C → Finset (Fin b)
  degree : HasDegree inner d
  connected : ∀ S : Finset (Fin b), S.card < r → (Connectivity.rest inner S).Connected
  chain : ∀ i j : Fin b, i.val + 1 = j.val → inner.Adj i j
  size : ∀ x, (contact x).card = s.demand d x
  enter : ∀ x, s.entry = some x → ∀ i : Fin b, i.val = 0 → i ∈ contact x
  leave : ∀ x, s.exit = some x → ∀ i : Fin b, i.val + 1 = b → i ∈ contact x
  bip : Girth.TwoColors inner s.color
  compatible : ∀ x i, i ∈ contact x → s.shade x ≠ s.color i
  girth : Girth.AtLeast (attach inner contact) h
  separation : ∀ x y : C, x ≠ y →
    ∀ w : (attach inner contact).Walk (.inr x) (.inr y), w.IsPath → h ≤ w.length + 3

namespace Result

variable {s : Spec C b} (a : Result s r d h)

abbrev graph : SimpleGraph (Fin b ⊕ C) := attach a.inner a.contact

theorem proper : Girth.TwoColors a.graph (Sum.elim s.color s.shade) := by
  rintro (i|x) (j|y) hij
  · exact a.bip i j hij
  · exact (a.compatible y i hij).symm
  · exact a.compatible x j hij
  · exact False.elim hij

end Result

end LargeTransversals.Piece

end

section

/-!
# Images of local pieces

Recover paths and cycles from an injective image and transport the
connectivity and degree guarantees through a global deletion.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph SimpleGraph.Walk
open scoped Sym2

variable {V A : Type*} {G : SimpleGraph V} {H : SimpleGraph A}
    {f : A ↪ V} {x y : V}

/-- Lift a walk with prescribed first vertex to the original graph,
retaining the lists needed to check simplicity. -/
lemma lift_from (w : G.Walk x y) (inside : ∀ e ∈ w.edges, e ∈ (H.map f).edgeSet)
    {a : A} (start : f a = x) :
    ∃ b, f b = y ∧ ∃ p : H.Walk a b, p.length = w.length ∧
      p.support.map f = w.support ∧ p.edges.map (Sym2.map f) = w.edges := by
  induction w generalizing a with
  | nil => exact ⟨a,start,.nil,rfl,by simp [start],rfl⟩
  | @cons u v z edge w ih =>
    have h : (H.map f).Adj u v := inside s(u,v) (by simp)
    obtain ⟨a',b,e,au,bv⟩ := (SimpleGraph.map_adj f H _ _).mp h
    have aa : a' = a := f.injective (au.trans start.symm)
    subst a'
    obtain ⟨c,hc,p,len,sup,es⟩ := ih (fun e he => inside e (by simp [he])) bv
    refine ⟨c,hc,.cons e p,by simp [len],?_,?_⟩
    · simp only [support_cons,List.map_cons,start,sup]
    · simp only [edges_cons,List.map_cons,Sym2.map_mk,start,bv,es]

lemma lift_walk (w : G.Walk x y) (pos : 0 < w.length)
    (inside : ∀ e ∈ w.edges, e ∈ (H.map f).edgeSet) :
    ∃ a b, f a = x ∧ f b = y ∧ ∃ p : H.Walk a b, p.length = w.length ∧
      p.support.map f = w.support ∧ p.edges.map (Sym2.map f) = w.edges := by
  obtain ⟨a,start⟩ : ∃ a, f a = x := by
    cases w with
    | nil => simp at pos
    | @cons _ v _ e w =>
      have h : (H.map f).Adj x v := inside s(x,v) (by simp)
      obtain ⟨a,_,_,eq,_⟩ := (SimpleGraph.map_adj f H _ _).mp h
      exact ⟨a,eq⟩
  obtain ⟨b,stop,p,proof⟩ := lift_from w inside start
  exact ⟨a,b,start,stop,p,proof⟩

lemma lift_path (w : G.Walk x y) (path : w.IsPath) (pos : 0 < w.length)
    (inside : ∀ e ∈ w.edges, e ∈ (H.map f).edgeSet) :
    ∃ a b, f a = x ∧ f b = y ∧ ∃ p : H.Walk a b, p.length = w.length ∧ p.IsPath := by
  obtain ⟨a,b,ax,by',p,len,sup,_⟩ := lift_walk w pos inside
  exact ⟨a,b,ax,by',p,len,IsPath.mk' (List.Nodup.of_map f (by
    rw [sup]
    exact path.support_nodup))⟩

lemma lift_cycle (w : G.Walk x x) (cy : w.IsCycle)
    (inside : ∀ e ∈ w.edges, e ∈ (H.map f).edgeSet) :
    ∃ a, f a = x ∧ ∃ p : H.Walk a a, p.length = w.length ∧ p.IsCycle := by
  have pos := not_nil_iff_lt_length.mp cy.not_nil
  obtain ⟨a,b,ax,bx,p,len,sup,es⟩ := lift_walk w pos inside
  have eq := f.injective (ax.trans bx.symm)
  subst b
  refine ⟨a,ax,p,len,⟨⟨⟨?_⟩,?_⟩,?_⟩⟩
  · apply List.Nodup.of_map (Sym2.map f)
    rw [es]
    exact cy.1.1.edges_nodup
  · intro h
    rw [h,length_nil] at len
    omega
  · apply List.Nodup.of_map f
    have tm : p.support.tail.map f = (p.support.map f).tail := by
      cases p.support <;> rfl
    rw [tm,sup]
    exact cy.support_nodup

namespace Result

variable {C : Type*} {b r d h : ℕ} {s : Spec C b}
    (a : Result s r d h) (f : Fin b ⊕ C ↪ V)

/-- A mapped edge is either an internal edge or an incidence. -/
theorem map_adj (x y : V) :
    (a.graph.map f).Adj x y ↔
      (∃ i j, a.inner.Adj i j ∧ f (.inl i) = x ∧ f (.inl j) = y) ∨
      (∃ z i, i ∈ a.contact z ∧
        ((f (.inr z) = x ∧ f (.inl i) = y) ∨ (f (.inl i) = x ∧ f (.inr z) = y))) := by
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨i|z,j|w,e,hx,hy⟩
    · exact .inl ⟨i,j,e,hx,hy⟩
    · exact .inr ⟨w,i,e,.inr ⟨hx,hy⟩⟩
    · exact .inr ⟨z,j,e,.inl ⟨hx,hy⟩⟩
    · exact False.elim e
  · rintro (⟨i,j,e,hx,hy⟩|⟨z,i,e,(⟨hx,hy⟩|⟨hx,hy⟩)⟩)
    · exact ⟨.inl i,.inl j,e,hx,hy⟩
    · exact ⟨.inr z,.inl i,e,hx,hy⟩
    · exact ⟨.inl i,.inr z,e,hx,hy⟩

theorem map_inner (x y : Fin b) :
    (a.graph.map f).Adj (f (.inl x)) (f (.inl y)) ↔ a.inner.Adj x y :=
  SimpleGraph.map_adj_apply

theorem map_contact (z : C) (i : Fin b) :
    (a.graph.map f).Adj (f (.inr z)) (f (.inl i)) ↔ i ∈ a.contact z :=
  SimpleGraph.map_adj_apply

theorem map_disjoint (x y : C) :
    ¬ (a.graph.map f).Adj (f (.inr x)) (f (.inr y)) :=
  fun h => SimpleGraph.map_adj_apply.mp h

/-- All vertices of this piece that survive a global cut are in the same
component, even when the global graph contains many additional edges. -/
theorem reachable (sub : a.graph.map f ≤ G) (S : Finset V) (small : S.card < r)
    (x y : Fin b) (hx : f (.inl x) ∉ S) (hy : f (.inl y) ∉ S) :
    (Connectivity.rest G S).Reachable ⟨f (.inl x),hx⟩ ⟨f (.inl y),hy⟩ := by
  classical
  let T : Finset (Fin b) := univ.filter fun i => f (.inl i) ∈ S
  have bound : T.card ≤ S.card :=
    card_le_card_of_injOn (fun i => f (.inl i)) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Sum.inl.inj (f.injective e))
  have free : ∀ i, i ∉ T → f (.inl i) ∉ S :=
    fun i h e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  let lift : {i // i ∉ T} → {v // v ∉ S} := fun i => ⟨_,free i.val i.property⟩
  have edge : ∀ i j, (Connectivity.rest a.inner T).Adj i j →
      (Connectivity.rest G S).Reachable (lift i) (lift j) := by
    intro i j e
    have h : (Connectivity.rest G S).Adj (lift i) (lift j) :=
      sub ((a.map_inner f _ _).mpr e)
    exact h.reachable
  have xt : x ∉ T := fun e => hx (mem_filter.mp e).2
  have yt : y ∉ T := fun e => hy (mem_filter.mp e).2
  exact Connectivity.along lift edge
    ((a.connected T (bound.trans_lt small)).preconnected ⟨x,xt⟩ ⟨y,yt⟩)

/-- Distinct internal neighbors still count as distinct in the ambient graph. -/
theorem degree_image (sub : a.graph.map f ≤ G) (x : Fin b) :
    ∃ N : Finset V, d ≤ N.card ∧ ∀ v ∈ N, G.Adj (f (.inl x)) v := by
  classical
  obtain ⟨U,count,adj⟩ := a.degree x
  let g := fun i : Fin b => f (.inl i)
  have inj : Function.Injective g := fun _ _ e => Sum.inl.inj (f.injective e)
  refine ⟨U.image g,by rwa [card_image_of_injective _ inj],?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact sub ((a.map_inner f _ _).mpr (adj i hi))

theorem center_image (sub : a.graph.map f ≤ G) (z : C) :
    ∃ N : Finset V, N.card = s.demand d z ∧ ∀ v ∈ N, G.Adj (f (.inr z)) v := by
  classical
  let g := fun i : Fin b => f (.inl i)
  have inj : Function.Injective g := fun _ _ e => Sum.inl.inj (f.injective e)
  refine ⟨(a.contact z).image g,by rw [card_image_of_injective _ inj,a.size],?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  exact sub ((a.map_contact f _ _).mpr hi)

theorem live_contact (z : C) (S : Finset V) (small : S.card < s.demand d z) :
    ∃ i ∈ a.contact z, f (.inl i) ∉ S := by
  classical
  by_contra! all
  have h : (a.contact z).card ≤ S.card :=
    card_le_card_of_injOn (fun i => f (.inl i)) (fun i hi => all i hi)
      (fun _ _ _ _ e => Sum.inl.inj (f.injective e))
  rw [a.size] at h
  omega

end Result

end LargeTransversals.Piece

end

section

/-! # Alternating lists and dense pieces -/

namespace LargeTransversals.Piece

open Finset SimpleGraph

variable {C : Type*} {b r D : ℕ} (s : Spec C b)

namespace Spec

lemma tint_same {i j : ℕ} (he : i % 2 = j % 2) : s.tint i = s.tint j := by
  simp [tint, he]

lemma tint_ne {i j : ℕ} (he : i % 2 ≠ j % 2) : s.tint i ≠ s.tint j := by
  unfold tint
  split <;> split <;> (try omega) <;> simp

lemma color_ne (i j : Fin b) (he : i.val + 1 = j.val) : s.color i ≠ s.color j :=
  s.tint_ne (i := i.val) (j := j.val) (by omega)

/-- The vertices available as neighbors of a vertex of color c. -/
def opposite (c : Bool) : Finset (Fin b) := univ.filter fun i => c ≠ s.color i

@[simp] lemma mem_opposite {c : Bool} {i : Fin b} :
    i ∈ s.opposite c ↔ c ≠ s.color i := by simp [opposite]

lemma opposite_card (c : Bool) : b / 2 ≤ (s.opposite c).card := by
  let f : Fin (b/2) → Fin b := fun i =>
    if c = s.first then ⟨2*i.val+1, by omega⟩ else ⟨2*i.val, by omega⟩
  have hf : ∀ i, c ≠ s.color (f i) := by
    intro i
    by_cases e : c = s.first
    · simp [f, color, tint, e, Nat.add_mod]
    · simp [f, color, tint, e]
  have inj : Function.Injective f := by
    intro i j e
    unfold f at e
    split at e <;> apply Fin.ext <;> simp at e <;> omega
  have h : (univ.image f) ⊆ s.opposite c := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (s.mem_opposite).mpr (hf j)
  have n := card_le_card h
  rwa [card_image_of_injective _ inj, card_fin] at n

/-- Incidences prescribed by the route. -/
noncomputable def reserved (x : C) : Finset (Fin b) := by
  classical
  exact univ.filter fun i =>
    (s.entry = some x ∧ i.val = 0) ∨ (s.exit = some x ∧ i.val + 1 = b)

@[simp] lemma mem_reserved {x : C} {i : Fin b} :
    i ∈ s.reserved x ↔
      (s.entry = some x ∧ i.val = 0) ∨ (s.exit = some x ∧ i.val + 1 = b) := by
  classical
  simp [reserved]

lemma reserved_sub (sv : s.Valid) (x : C) : s.reserved x ⊆ s.opposite (s.shade x) := by
  intro i hi
  rw [mem_opposite, color]
  rcases s.mem_reserved.mp hi with ⟨e,f⟩ | ⟨e,f⟩
  · simpa [tint, f] using sv.enter _ e
  · rw [show i.val = b-1 by omega]
    exact sv.leave _ e

lemma reserved_card (sv : s.Valid) (x : C) : (s.reserved x).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := s.mem_opposite.mp (s.reserved_sub sv x hi)
  have hj' := s.mem_opposite.mp (s.reserved_sub sv x hj)
  have same : s.color i = s.color j := by
    cases ec : s.shade x <;> cases ei : s.color i <;> cases ej : s.color j <;>
      simp_all only [ne_eq, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false]
  have parity : i.val % 2 = j.val % 2 :=
    of_not_not (fun h => s.tint_ne (i:=i.val) (j:=j.val) h same)
  have even : b % 2 = 0 := by
    by_contra e
    obtain ⟨a,z⟩ := sv.padding e
    simp [a,z] at hi
  have := s.mem_reserved.mp hi
  have := s.mem_reserved.mp hj
  apply Fin.ext
  omega

lemma demand_bounds {d : ℕ} (hd : 1 ≤ d) (x : C) :
    1 ≤ s.demand d x ∧ s.demand d x ≤ d := by
  unfold demand
  split <;> omega

/-- Complete bipartite graph, respecting the orientation of the route. -/
def full : SimpleGraph (Fin b) where
  Adj i j := s.color i ≠ s.color j
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma full_connected (S : Finset (Fin b)) (small : S.card < b / 2) :
    (Connectivity.rest s.full S).Connected := by
  have other : ∀ c : Bool, ∃ i : {v // v ∉ S}, c ≠ s.color i.val := by
    intro c
    obtain ⟨i,hi,hs⟩ := exists_mem_notMem_of_card_lt_card
      (small.trans_le (s.opposite_card c))
    exact ⟨⟨i,hs⟩,s.mem_opposite.mp hi⟩
  obtain ⟨u,_⟩ := other true
  refine @Connected.mk _ _ ?_ ⟨u⟩
  intro i j
  by_cases e : s.color i.val = s.color j.val
  · obtain ⟨z,hz⟩ := other (s.color i.val)
    have a : (Connectivity.rest s.full S).Adj i z := hz
    have c : (Connectivity.rest s.full S).Adj j z :=
      show s.color j.val ≠ s.color z.val from e ▸ hz
    exact a.reachable.trans c.symm.reachable
  · have a : (Connectivity.rest s.full S).Adj i j := e
    exact a.reachable

end Spec

/-- Dense specialization, using exactly the demanded number of external incidences. -/
theorem dense (sv : s.Valid) (hD : 4 ≤ D) (wide : D ≤ b) (hr : r ≤ D/2) :
    Nonempty (Result s r (D/2) 0) := by
  have choices : ∀ x, ∃ T : Finset (Fin b), s.reserved x ⊆ T ∧
      T ⊆ s.opposite (s.shade x) ∧ T.card = s.demand (D/2) x := by
    intro x
    obtain ⟨lo,hi⟩ := s.demand_bounds (d:=D/2) (by omega) x
    exact exists_subsuperset_card_eq (s.reserved_sub sv x) ((s.reserved_card sv x).trans lo)
      (hi.trans (le_trans (by omega : D/2 ≤ b/2) (s.opposite_card _)))
  choose T hT sub sz using choices
  refine ⟨s.full,T,?_,fun S h => s.full_connected S (by omega),s.color_ne,sz,?_,?_,
    fun _ _ h => h,fun x i hi => s.mem_opposite.mp (sub x hi),
    fun _ _ _ => Nat.zero_le _,fun _ _ _ _ _ => Nat.zero_le _⟩
  · intro i
    exact ⟨s.opposite (s.color i),le_trans (by omega : D/2 ≤ b/2) (s.opposite_card _),
      fun _ h => s.mem_opposite.mp h⟩
  · exact fun x e i f => hT x (s.mem_reserved.mpr (.inl ⟨e,f⟩))
  · exact fun x e i f => hT x (s.mem_reserved.mpr (.inr ⟨e,f⟩))

end LargeTransversals.Piece

end

section

/-!
# Walk lemmas for the construction

We forbid short closed trails. In a bipartite graph excluding all closed
trails of length at most h − 2 gives the required even girth h.
-/

namespace LargeTransversals.Piece

open SimpleGraph SimpleGraph.Walk
open scoped Sym2

variable {V : Type*} {G H : SimpleGraph V} {u v x y : V} {h t : ℕ}

/-- All walks from x to y have length at least t. -/
def Apart (G : SimpleGraph V) (t : ℕ) (x y : V) : Prop :=
  ∀ p : G.Walk x y, t ≤ p.length

theorem Apart.symm (a : Apart G t x y) : Apart G t y x := by
  intro w
  simpa using a w.reverse

theorem Apart.ne (a : Apart G t x y) (pos : 0 < t) : x ≠ y := by
  rintro rfl
  exact (Nat.not_lt.mpr (a .nil)) pos

theorem Apart.not_adj (a : Apart G t x y) (pos : 1 < t) : ¬ G.Adj x y := by
  intro e
  exact (Nat.not_lt.mpr (a (.cons e .nil))) pos

/-- A formulation that works directly with the switching theorem. -/
def Clean (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ x (p : G.Walk x x), p.edges.Nodup → 0 < p.length → h ≤ p.length

theorem Clean.girth (hc : Clean G h) : Girth.AtLeast G h := by
  intro x w hw
  apply hc x w hw.1.1.edges_nodup
  cases w with
  | nil => exact False.elim (hw.1.ne_nil rfl)
  | cons => simp

theorem Clean.of_le (hc : Clean G h) (sub : H ≤ G) : Clean H h := by
  intro x p nd pos
  have same : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
    fun _ hm => SimpleGraph.edgeSet_mono sub (p.edges_subset_edgeSet hm)
  simpa only [length_transfer] using hc x (p.transfer G same)
    (by simpa only [edges_transfer]) (by simpa only [length_transfer])

theorem Clean.of_bip (hc : Clean G (h-1)) {c : V → Bool}
    (bip : Girth.TwoColors G c) (ev : h%2 = 0) : Clean G h := by
  intro x p nd pos
  have := hc _ p nd pos
  have := (Girth.parity bip p).mpr rfl
  omega

/-- Cutting a closed trail at a chosen edge gives an alternate walk
between the two ends of that edge. -/
lemma detour (w : G.Walk u u) (nd : w.edges.Nodup) (mem : s(x,y) ∈ w.edges) :
    ∃ p : G.Walk x y, p.edges.Nodup ∧ s(x,y) ∉ p.edges ∧
      p.length + 1 = w.length ∧ p.edges ⊆ w.edges := by
  have split : ∀ {a b : V} (p : G.Walk a b), s(x,y) ∈ p.edges →
      ∃ z z' : V, ∃ (l : G.Walk a z) (r : G.Walk z' b),
        s(z,z') = s(x,y) ∧ p.edges = l.edges ++ s(x,y) :: r.edges := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a z b e p ih =>
      rw [edges_cons, List.mem_cons]
      rintro (he|hm)
      · exact ⟨a,z,.nil,p,he.symm,by simp [he]⟩
      obtain ⟨z,z',l,r,he,eq⟩ := ih hm
      exact ⟨z,z',.cons e l,r,he,by simp only [edges_cons,List.cons_append,eq]⟩
  obtain ⟨z,z',l,r,eq,he⟩ := split w mem
  let a := r.append l
  have na := List.nodup_append_comm.mp (he ▸ nd :
    (l.edges ++ s(x,y) :: r.edges).Nodup)
  rw [List.cons_append,List.nodup_cons] at na
  have len : a.length + 1 = w.length := by
    rw [← length_edges w,he]
    simp only [a,length_append,List.length_append,List.length_cons,length_edges]
    omega
  have sub : a.edges ⊆ w.edges := by
    intro e hm
    rw [he,List.mem_append,List.mem_cons]
    rcases List.mem_append.mp (edges_append r l ▸ hm : e ∈ r.edges ++ l.edges) with h|h
    · exact .inr (.inr h)
    · exact .inl h
  have ok : a.edges.Nodup ∧ s(x,y) ∉ a.edges := by
    simpa only [a, edges_append] using And.intro na.2 na.1
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a.reverse,by simpa using ok.1,by simpa using ok.2,
      by simpa using len,fun e hm => sub (by simpa using hm)⟩
  · exact ⟨a,ok.1,ok.2,len,sub⟩

/-- Insert an undirected edge. -/
def insertEdge (G : SimpleGraph V) (x y : V) (ne : x ≠ y) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ s(a,b) = s(x,y)
  symm := by
    constructor
    rintro a b (h | h)
    · exact .inl h.symm
    · exact .inr (Sym2.eq_swap.trans h)
  loopless := by
    constructor
    intro a
    rintro (e | e)
    · exact e.ne rfl
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ne rfl

lemma le_insertEdge (ne : x ≠ y) : G ≤ insertEdge G x y ne :=
  fun _ _ e => .inl e

lemma insertEdge_adj (ne : x ≠ y) : (insertEdge G x y ne).Adj x y := .inr rfl

lemma insertEdge_bip {c : V → Bool} (bip : Girth.TwoColors G c)
    (col : c x ≠ c y) (ne : x ≠ y) : Girth.TwoColors (insertEdge G x y ne) c := by
  rintro u v (e|e)
  · exact bip _ _ e
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact col
  · exact col.symm

lemma Clean.insertEdge (hc : Clean G h) (far : Apart G t x y)
    (ne : x ≠ y) (enough : h ≤ t+1) : Clean (Piece.insertEdge G x y ne) h := by
  let H := Piece.insertEdge G x y ne
  intro z w nd pos
  have old : ∀ e ∈ w.edges, e ≠ s(x,y) → e ∈ G.edgeSet := by
    rintro e he a
    have mem : e ∈ H.edgeSet := w.edges_subset_edgeSet he
    induction e using Sym2.inductionOn with
    | _ a' b' => exact (show G.Adj a' b' ∨ s(a',b') = s(x,y) from mem).resolve_right a
  by_cases hit : s(x,y) ∈ w.edges
  · obtain ⟨p,_,avoid,len,sub⟩ := detour w nd hit
    have mem : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      exact old _ (sub he) (by rintro rfl; contradiction)
    have lower := far (p.transfer G mem)
    rw [length_transfer] at lower
    omega
  have mem : ∀ e ∈ w.edges, e ∈ G.edgeSet :=
    fun e he => old _ he (by rintro rfl; contradiction)
  simpa only [length_transfer] using hc z (w.transfer G mem)
    (by simpa only [edges_transfer]) (by simpa only [length_transfer])

/-- Removing an edge. -/
def eraseEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a,b) ≠ s(x,y)
  symm := by
    constructor
    rintro a b ⟨e,ne⟩
    exact ⟨e.symm,fun h => ne (Sym2.eq_swap.trans h)⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma eraseEdge_le : eraseEdge G x y ≤ G := fun _ _ e => e.1

theorem Clean.after_erase (hc : Clean G h) (e : G.Adj x y) :
    Apart (eraseEdge G x y) (h-1) x y := by
  classical
  intro w
  let p := w.bypass
  have pre : ∀ e ∈ p.edges, e ∈ G.edgeSet :=
    fun _ hm => SimpleGraph.edgeSet_mono eraseEdge_le (p.edges_subset_edgeSet hm)
  have away : s(y,x) ∉ p.edges := by
    intro hm
    exact (p.adj_of_mem_edges hm).2 Sym2.eq_swap
  have nd : (Walk.cons e.symm (p.transfer G pre)).edges.Nodup := by
    rw [edges_cons,edges_transfer,List.nodup_cons]
    exact ⟨away,w.bypass_isPath.isTrail.edges_nodup⟩
  have low := hc y _ nd (by simp)
  rw [length_cons, length_transfer] at low
  have le : p.length ≤ w.length := w.length_bypass_le_length
  omega

end LargeTransversals.Piece

end

section

/-!
# Balls in an almost regular graph

Only the excess over the degree target is charged in the breadth-first
recurrence. This preserves the base d − 1 in the bound, also when d varies.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical Sym2

noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {q n : ℕ}

/-- Neighbor sets with no decidability argument in their interface. -/
def nbr (G : SimpleGraph V) (x : V) : Finset V := univ.filter (G.Adj x)

def deg (G : SimpleGraph V) (x : V) := (nbr G x).card

def excess (G : SimpleGraph V) (d : ℕ) := ∑ x, (deg G x - d)

@[simp] lemma mem_nbr : y ∈ nbr G x ↔ G.Adj x y := by simp [nbr]

lemma deg_mono {H : SimpleGraph V} (sub : G ≤ H) (x : V) : deg G x ≤ deg H x :=
  card_le_card (fun _ hm => mem_nbr.mpr (sub (mem_nbr.mp hm)))

lemma excess_mono {H : SimpleGraph V} (sub : G ≤ H) (d : ℕ) :
    excess G d ≤ excess H d :=
  sum_le_sum (fun x _ => Nat.sub_le_sub_right (deg_mono sub x) d)

lemma excess_zero (h : ∀ x, deg G x ≤ q) : excess G q = 0 :=
  sum_eq_zero fun x _ => Nat.sub_eq_zero_of_le (h x)

structure Controlled (G : SimpleGraph V) (q : ℕ) : Prop where
  max : ∀ x, deg G x ≤ 20*q
  extra : excess G (q+1) ≤ 100*q^2

lemma Controlled.mono {H : SimpleGraph V} (a : Controlled G q) (sub : H ≤ G) :
    Controlled H q :=
  ⟨fun x => (deg_mono sub x).trans (a.max x), (excess_mono sub _).trans a.extra⟩

/-- Distance layers are described by a shortest walk inward. -/
def layer (G : SimpleGraph V) (x : V) (n : ℕ) : Finset V :=
  univ.filter fun y => Apart G n y x ∧ ∃ p : G.Walk y x, p.length = n

def ball (G : SimpleGraph V) (x : V) (n : ℕ) : Finset V :=
  univ.filter fun y => ¬ Apart G (n+1) y x

@[simp] lemma mem_layer :
    y ∈ layer G x n ↔ Apart G n y x ∧ ∃ p : G.Walk y x, p.length = n := by
  simp [layer]

@[simp] lemma mem_ball : y ∈ ball G x n ↔ ¬ Apart G (n+1) y x := by simp [ball]

lemma away_of_notMem (e : y ∉ ball G x n) : Apart G (n+1) x y :=
  (of_not_not (fun a => e (mem_ball.mpr a)) : Apart G (n+1) y x).symm

@[simp] lemma layer_zero (G : SimpleGraph V) (x : V) : layer G x 0 = {x} := by
  ext y
  simp only [mem_layer,mem_singleton]
  constructor
  · rintro ⟨_,p,hp⟩
    cases p with
    | nil => rfl
    | cons => simp at hp
  · rintro rfl
    exact ⟨fun _ => Nat.zero_le _,.nil,rfl⟩

lemma previous (e : y ∈ layer G x (n+1)) :
    ∃ z ∈ layer G x n, G.Adj y z := by
  obtain ⟨lo,p,hp⟩ := mem_layer.mp e
  cases p with
  | nil => simp at hp
  | @cons u z v adj p =>
    refine ⟨z,mem_layer.mpr ⟨?_,p,by simpa using hp⟩,adj⟩
    intro w
    have a := lo (.cons adj w)
    simpa using a

lemma layer_growth (ctl : Controlled G q) (x : V) (n : ℕ) :
    (layer G x (n+1)).card ≤ (layer G x n).card * (20*q) := by
  apply le_trans _ (card_biUnion_le_card_mul (layer G x n) (nbr G) (20*q)
    (fun y _ => ctl.max y))
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,e⟩ := previous hy
  exact mem_biUnion.mpr ⟨z,hz,mem_nbr.mpr e.symm⟩

lemma layer_rec (ctl : Controlled G q) (x : V) (n : ℕ) :
    (layer G x (n+2)).card ≤ q * (layer G x (n+1)).card + 100*q^2 := by
  let S := layer G x (n+1)
  let out := fun z => nbr G z \ layer G x n
  have sub : layer G x (n+2) ⊆ S.biUnion out := by
    intro y hy
    obtain ⟨z,hz,e⟩ := previous hy
    refine mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨mem_nbr.mpr e.symm,?_⟩⟩
    intro hin
    obtain ⟨_,w,len⟩ := mem_layer.mp hin
    have := (mem_layer.mp hy).1 w
    omega
  have step : ∀ z ∈ S, (out z).card ≤ q + (deg G z - (q+1)) := by
    intro z hz
    obtain ⟨y,hy,e⟩ := previous hz
    have less : out z ⊆ (nbr G z).erase y := by
      intro u hu
      obtain ⟨a,b⟩ := mem_sdiff.mp hu
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,a⟩
    have n := card_le_card less
    rw [card_erase_of_mem (mem_nbr.mpr e)] at n
    unfold deg
    omega
  calc
    _ ≤ ∑ z ∈ S, (out z).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ z ∈ S, (q + (deg G z - (q+1))) := sum_le_sum step
    _ = q*S.card + ∑ z ∈ S, (deg G z - (q+1)) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm S.card]
    _ ≤ _ := Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ S)).trans ctl.extra) _

lemma ball_layers (G : SimpleGraph V) (x : V) (n : ℕ) :
    (ball G x n).card ≤ ∑ j ∈ range (n+1), (layer G x j).card := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,sum_range_one]
    apply card_le_card
    intro y hy
    obtain ⟨p,hp⟩ := not_forall.mp (mem_ball.mp hy)
    exact mem_layer.mpr ⟨fun _ => Nat.zero_le _,p,by omega⟩
  | succ n ih =>
    have sub : ball G x (n+1) ⊆ ball G x n ∪ layer G x (n+1) := by
      intro y hy
      by_cases e : Apart G (n+1) y x
      · obtain ⟨p,hp⟩ := not_forall.mp (mem_ball.mp hy)
        exact mem_union_right _ (mem_layer.mpr ⟨e,p,by have := e p; omega⟩)
      · exact mem_union_left _ (mem_ball.mpr e)
    rw [sum_range_succ]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ih _))

theorem Controlled.ball (ctl : Controlled G q) (hq : 2 ≤ q) (x : V) (n : ℕ) :
    (Piece.ball G x n).card ≤ 2000*q^n := by
  have one := layer_growth ctl x 0
  simp only [layer_zero,card_singleton,one_mul] at one
  have two : (layer G x 2).card ≤ 400*q^2 := by
    calc
      _ ≤ (20*q)*(20*q) := (layer_growth ctl x 1).trans (Nat.mul_le_mul_right _ one)
      _ = _ := by ring
  apply (ball_layers G x n).trans
  apply Girth.ball_bound q hq (fun j => (layer G x j).card) (by simp) one two
  rintro (_|i)
  · have hq2 : q ≤ q^2 := Nat.le_self_pow (by decide) _
    omega
  · exact layer_rec ctl x i

end

end LargeTransversals.Piece

end

section

/-!
# Adding a small number of individually requested edges

Each request specifies a source and a large set of eligible targets.
We avoid vertices already over the nominal degree, besides the ball
around the source. All neighborhoods are measured in the current graph.
-/

namespace LargeTransversals.Piece

open SimpleGraph Finset
open scoped Classical Sym2

noncomputable section

variable {V I : Type*} [Fintype V] {G H : SimpleGraph V}
    {x y : V} {n q d : ℕ}

lemma deg_insert (ne : x ≠ y) (new : ¬ G.Adj x y) (u : V) :
    deg (insertEdge G x y ne) u =
      deg G u + (if x = u then 1 else 0) + (if y = u then 1 else 0) := by
  by_cases a : x = u
  · subst u
    have nb : nbr (insertEdge G x y ne) x = insert y (nbr G x) := by
      ext z
      rw [mem_nbr,mem_insert,mem_nbr]
      change G.Adj x z ∨ s(x,z) = s(x,y) ↔ _
      simp [ ne, or_comm]
    simp [deg,nb,card_insert_of_notMem,ne.symm,new]
  by_cases b : y = u
  · subst u
    have nb : nbr (insertEdge G x y ne) y = insert x (nbr G y) := by
      ext z
      rw [mem_nbr,mem_insert,mem_nbr]
      change G.Adj y z ∨ s(y,z) = s(x,y) ↔ _
      simp [ne.symm, or_comm]
    have aux : ¬ G.Adj y x := fun e => new e.symm
    simp [deg,nb,card_insert_of_notMem,ne,aux]
  have nb : nbr (insertEdge G x y ne) u = nbr G u := by
    ext z
    rw [mem_nbr,mem_nbr]
    change G.Adj u z ∨ s(u,z) = s(x,y) ↔ _
    simp [ Ne.symm a, Ne.symm b]
  simp [deg,nb,a,b]

lemma excess_insert (ne : x ≠ y) (new : ¬ G.Adj x y) (d : ℕ) :
    excess (insertEdge G x y ne) d ≤ excess G d + 2 := by
  calc
    _ ≤ ∑ z, ((deg G z - d) + (if x = z then 1 else 0) + (if y = z then 1 else 0)) := by
      apply sum_le_sum
      intro z _
      rw [deg_insert ne new]
      omega
    _ = _ := by simp [sum_add_distrib, excess, Nat.add_assoc]

def load (T : Finset I) (src : I → V) (v : V) : ℕ :=
  ∑ i ∈ T, if src i = v then 1 else 0

omit [Fintype V] in
lemma load_mono {S T : Finset I} (sub : S ⊆ T) (src : I → V) (v : V) :
    load S src v ≤ load T src v := sum_le_sum_of_subset sub

def hot (G : SimpleGraph V) (d : ℕ) := univ.filter fun x => d < deg G x

lemma card_hot (G : SimpleGraph V) (d : ℕ) : (hot G d).card ≤ excess G d := by
  calc
    _ = ∑ _x ∈ hot G d, 1 := by simp
    _ ≤ ∑ x ∈ hot G d, (deg G x - d) := by
      apply sum_le_sum
      intro x hx
      have := (mem_filter.mp hx).2
      omega
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

lemma choose_target {S : Finset V} (hq : 2 ≤ q) (ctl : Controlled G q)
    (room : 2000*q^n + excess G (q+1) < S.card) (x : V) :
    ∃ y ∈ S, Apart G (n+1) x y ∧ deg G y ≤ q+1 := by
  have small : (ball G x n ∪ hot G (q+1)).card < S.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add (ctl.ball hq x n) (card_hot _ _)).trans_lt room)
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_union,not_or] at out
  exact ⟨y,hy,away_of_notMem out.1,le_of_not_gt (fun h =>
    out.2 (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

/-- Guarantees for all requested edges, including a precise upper degree
for vertices not used as targets. -/
structure Added (G H : SimpleGraph V) (T : Finset I) (src : I → V)
    (allowed : I → Finset V) (c : V → Bool) (q n : ℕ) : Prop where
  sub : G ≤ H
  clean : Clean H (n+2)
  bip : Girth.TwoColors H c
  hit : ∀ i ∈ T, ∃ y ∈ allowed i, H.Adj (src i) y ∧ ¬G.Adj (src i) y
  lower : ∀ v, deg G v + load T src v ≤ deg H v
  upper : ∀ v, deg H v ≤ q + 2 + load T src v
  exactAt : ∀ v, (∀ i ∈ T, v ∉ allowed i) → deg H v = deg G v + load T src v
  extra : excess H (q+1) ≤ 2*T.card
  touch : ∀ x y, H.Adj x y → ¬G.Adj x y → ∃ i ∈ T, x ∈ allowed i ∨ y ∈ allowed i

lemma Added.ctl {T : Finset I} {src : I → V} {allowed : I → Finset V} {c : V → Bool}
    (e : Added G H T src allowed c q n) (hq : 2 ≤ q)
    (total : 2*T.card ≤ 100*q^2) (localCap : ∀ v, load T src v ≤ q+1) :
    Controlled H q := by
  refine ⟨fun v => ?_,e.extra.trans total⟩
  have := e.upper v
  have := localCap v
  omega

theorem add_all {c : V → Bool} (T : Finset I) (src : I → V) (allowed : I → Finset V)
    (hq : 2 ≤ q) (hn : 1 ≤ n) (hc : Clean G (n+2)) (bip : Girth.TwoColors G c)
    (degrees : ∀ v, deg G v ≤ q+1) (total : 2*T.card ≤ 100*q^2)
    (localCap : ∀ v, load T src v ≤ q+1)
    (size : ∀ i ∈ T, 2000*q^n + 2*T.card < (allowed i).card)
    (opposite : ∀ i ∈ T, ∀ y ∈ allowed i, c (src i) ≠ c y) :
    ∃ H, Added G H T src allowed c q n := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨G,le_rfl,hc,bip,by simp,by simp [load],?_,by simp [load],?_,fun _ _ e n => False.elim (n e)⟩
    · intro v
      simpa [load] using ((degrees v).trans (by omega : q + 1 ≤ q + 2))
    · rw [excess_zero degrees]
      omega
  | @insert i T hi ih =>
    have sub : T ⊆ insert i T := subset_insert _ _
    have smaller : 2*T.card ≤ 2*(insert i T).card := Nat.mul_le_mul_left _ (card_le_card sub)
    have cap : ∀ v, load T src v ≤ q+1 := fun v => (load_mono sub src v).trans (localCap v)
    obtain ⟨H,hH⟩ := ih (smaller.trans total) cap
      (fun j h => (Nat.add_le_add_left smaller _).trans_lt (size j (sub h)))
      (fun j h => opposite j (sub h))
    have ctl := hH.ctl hq (smaller.trans total) cap
    have here : i ∈ insert i T := mem_insert_self _ _
    obtain ⟨y,hy,apart,low⟩ := choose_target hq ctl
      ((Nat.add_le_add_left (hH.extra.trans smaller) _).trans_lt (size i here)) (src i)
    have ne := apart.ne (by omega)
    have old := apart.not_adj (by omega)
    have lift : H ≤ insertEdge H (src i) y ne := le_insertEdge ne
    have inc (v : V) :
        load (insert i T) src v = (if src i = v then 1 else 0) + load T src v :=
      sum_insert hi
    refine ⟨_,hH.sub.trans lift,hH.clean.insertEdge apart ne le_rfl,
      insertEdge_bip hH.bip (opposite i here _ hy) ne,?_,?_,?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact ⟨y,hy,insertEdge_adj _,fun e => old (hH.sub e)⟩
      obtain ⟨z,hz,e,new⟩ := hH.hit j h
      exact ⟨z,hz,lift e,new⟩
    · intro v
      rw [inc,deg_insert ne old]
      have := hH.lower v
      omega
    · intro v
      rw [inc,deg_insert ne old]
      have := hH.upper v
      by_cases ev : y = v
      · subst v
        simp only [ite_true]
        omega
      · rw [ite_eq_right ev]
        omega
    · intro v hv
      have ev : y ≠ v := by rintro rfl; exact hv i here hy
      rw [inc,deg_insert ne old,ite_eq_right ev,hH.exactAt v (fun j h => hv j (sub h))]
      omega
    · rw [card_insert_of_notMem hi]
      have := excess_insert ne old (q+1)
      have := hH.extra
      omega
    · intro u v e notold
      rcases e with h|h
      · obtain ⟨j,hj,uv⟩ := hH.touch u v h notold
        exact ⟨j,sub hj,uv⟩
      · refine ⟨i,here,?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_,h⟩|⟨h,_⟩
        · exact .inr (h.symm ▸ hy)
        · exact .inl (h.symm ▸ hy)

end

end LargeTransversals.Piece

end

section

/-!
# The prescribed alternating path

On even order pieces we close the path by a protected edge. Deleting
this edge, after all matching and degree requests have been completed,
will separate the two ends while preserving the original path.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical Sym2

variable {C : Type*} {b n : ℕ} {s : Spec C b} {x y : Fin b}

def rail (b : ℕ) : SimpleGraph (Fin b) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> omega⟩

lemma rail_le (p : (rail b).Walk x y) : y.val ≤ x.val + p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [Walk.length_cons]
    rcases a with h|h <;> omega

lemma rail_cross {l r : Fin b} (a : l.val + 1 = r.val)
    (p : (rail b).Walk x y) (lo : x.val ≤ l.val) (hi : r.val ≤ y.val) :
    s(l,r) ∈ p.edges := by
  induction p with
  | nil => omega
  | @cons u v w adj p ih =>
    rw [Walk.edges_cons, List.mem_cons]
    by_cases e : v.val ≤ l.val
    · exact .inr (ih e hi)
    left
    have hv : u.val + 1 = v.val ∨ v.val + 1 = u.val := adj
    have ux : u = l := Fin.ext (by omega)
    have vy : v = r := Fin.ext (by omega)
    rw [ux,vy]

lemma rail_clean (b h : ℕ) : Clean (rail b) h := by
  intro x p nd pos
  cases p with
  | nil => simp at pos
  | @cons u v _ adj w =>
    rw [Walk.edges_cons,List.nodup_cons] at nd
    rcases adj with e|e
    · have m := rail_cross e w.reverse le_rfl le_rfl
      rw [Walk.edges_reverse,List.mem_reverse] at m
      exact False.elim (nd.1 m)
    · exact False.elim (nd.1 (by rw [Sym2.eq_swap]; exact rail_cross e w le_rfl le_rfl))

lemma rail_bip (s : Spec C b) : Girth.TwoColors (rail b) s.color := by
  rintro x y (e|e)
  · exact s.color_ne _ _ e
  · exact (s.color_ne _ _ e).symm

lemma rail_cap (x : Fin b) : deg (rail b) x ≤ 2 := by
  let f (v : Fin b) : Bool := decide (v.val < x.val)
  have h : (nbr (rail b) x).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro u hu v hv eq
    have a : x.val + 1 = u.val ∨ u.val + 1 = x.val := mem_nbr.mp hu
    have b : x.val + 1 = v.val ∨ v.val + 1 = x.val := mem_nbr.mp hv
    have same : (u.val < x.val) ↔ (v.val < x.val) := by simpa [f] using eq
    exact Fin.ext (by omega)
  simpa [deg] using h

lemma rail_one (hb : 2 ≤ b) (x : Fin b) : 1 ≤ deg (rail b) x := by
  apply card_pos.mpr
  by_cases a : x.val = 0
  · exact ⟨⟨1,by omega⟩,mem_nbr.mpr (.inl (by simp [a]))⟩
  · exact ⟨⟨x.val - 1,by omega⟩,mem_nbr.mpr (.inr (by simp; omega))⟩

lemma rail_two (x : Fin b) (lo : 0 < x.val) (hi : x.val + 1 < b) :
    2 ≤ deg (rail b) x := by
  let a : Fin b := ⟨x.val-1,by omega⟩
  let z : Fin b := ⟨x.val+1,hi⟩
  have diff : a ≠ z := by simp [a,z]
  have sub : ({a,z} : Finset _) ⊆ nbr (rail b) x := by
    intro y hy
    rw [mem_nbr]
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact .inr (by simp [a]; omega)
    · exact .inl rfl
  simpa [deg,diff] using card_le_card sub

lemma rail_end (x : Fin b) (e : x.val = 0 ∨ x.val+1 = b) : deg (rail b) x ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have a : x.val + 1 = i.val ∨ i.val + 1 = x.val := mem_nbr.mp hi
  have c : x.val + 1 = j.val ∨ j.val + 1 = x.val := mem_nbr.mp hj
  exact Fin.ext (by omega)

structure Seed (s : Spec C b) (G : SimpleGraph (Fin b)) (n : ℕ) : Prop where
  sub : rail b ≤ G
  clean : Clean G (n+2)
  bip : Girth.TwoColors G s.color
  cap : ∀ x, deg G x ≤ 2
  closure : b%2 = 0 → ∀ x y : Fin b, x.val = 0 → y.val + 1 = b → G.Adj x y

theorem seed (s : Spec C b) (hb : 4 ≤ b) (room : n+2 ≤ b) :
    ∃ G, Seed s G n := by
  by_cases ev : b%2 = 0
  · let u : Fin b := ⟨0,by omega⟩
    let v : Fin b := ⟨b-1,by omega⟩
    have a : u.val = 0 := rfl
    have z : v.val + 1 = b := by change b-1+1=b; omega
    have ne : u ≠ v := by intro e; have := congrArg Fin.val e; omega
    have fresh : ¬(rail b).Adj u v := by rintro (h|h) <;> omega
    have col : s.color u ≠ s.color v := s.tint_ne (i:=u.val) (j:=v.val) (by omega)
    have far : Apart (rail b) (n+1) u v := by
      intro p
      have := rail_le p
      omega
    refine ⟨_,le_insertEdge ne,(rail_clean b (n+2)).insertEdge far ne le_rfl,
      insertEdge_bip (rail_bip s) col ne,?_,?_⟩
    · intro x
      rw [deg_insert ne fresh]
      by_cases e : u = x ∨ v = x
      · have := rail_end x (by rcases e with rfl|rfl <;> omega)
        split_ifs <;> omega
      · simp only [ite_eq_right (not_or.mp e).1,ite_eq_right (not_or.mp e).2,
          Nat.add_zero]
        exact rail_cap _
    · intro _ x y hx hy
      rw [show x=u from Fin.ext (by omega),show y=v from Fin.ext (by omega)]
      exact insertEdge_adj _
  · exact ⟨rail b,le_rfl,rail_clean b _,rail_bip s,rail_cap,fun e => False.elim (ev e)⟩

end LargeTransversals.Piece

end
