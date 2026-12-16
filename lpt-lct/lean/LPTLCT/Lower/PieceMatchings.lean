module

public import LPTLCT.Lower.PieceGeometry
public import Mathlib.Data.Fintype.Perm

@[expose] public section

section

/-!
# Equal consecutive subpaths

The first 2mp vertices are tiled by p paths of order 2m. The remaining
fewer than 2p vertices will get individual degree requests. Keeping these
vertices out of the matchings avoids all repeated positions.
-/

namespace LargeTransversals.Piece

open Finset
open scoped Classical

variable {C : Type*} {b m p a j : ℕ} {x : Fin b}

/-- A window of m consecutive pairs, with offset a measured in pairs. -/
def window (b a m : ℕ) : Finset (Fin b) :=
  univ.filter fun x => 2*a ≤ x.val ∧ x.val < 2*a+2*m

def stripe (b a m j : ℕ) : Finset (Fin b) :=
  (window b a m).filter fun x => x.val % 2 = j

@[simp] lemma mem_window :
    x ∈ window b a m ↔ 2*a ≤ x.val ∧ x.val < 2*a+2*m := by simp [window]

@[simp] lemma mem_stripe :
    x ∈ stripe b a m j ↔ x ∈ window b a m ∧ x.val%2=j := by
  simp only [stripe,mem_filter]

lemma stripe_card (fit : 2*a+2*m ≤ b) (hj : j < 2) : (stripe b a m j).card = m := by
  let f : Fin m → Fin b := fun k => ⟨2*a+2*k.val+j,by omega⟩
  have inj : Function.Injective f := by
    intro u v he
    have e : 2*a+2*u.val+j = 2*a+2*v.val+j := congrArg Fin.val he
    exact Fin.ext (by omega)
  have same : stripe b a m j = univ.image f := by
    ext x
    simp only [mem_stripe,mem_window,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨lo,hi⟩,mod⟩
      refine ⟨⟨(x.val-2*a)/2,by omega⟩, Fin.ext ?_⟩
      change 2*a + 2*((x.val-2*a)/2) + j = x.val
      omega
    · rintro ⟨u,rfl⟩
      change (2*a ≤ 2*a+2*u.val+j ∧ 2*a+2*u.val+j < 2*a+2*m) ∧
        (2*a+2*u.val+j)%2 = j
      omega
  rw [same,card_image_of_injective _ inj,card_fin]

lemma window_opposite (s : Spec C b) (fit : 2*a+2*m ≤ b) (c : Bool) :
    m ≤ (window b a m ∩ s.opposite c).card := by
  let j := if c = s.first then 1 else 0
  have hj : j < 2 := by unfold j; split <;> omega
  have sub : stripe b a m j ⊆ window b a m ∩ s.opposite c := by
    intro x hx
    obtain ⟨hw,eq⟩ := mem_stripe.mp hx
    refine mem_inter.mpr ⟨hw,s.mem_opposite.mpr ?_⟩
    by_cases e : c = s.first <;> simp [Spec.color,Spec.tint,eq,j,e]
  exact (stripe_card fit hj).symm.le.trans (card_le_card sub)

structure Tile (b p m : ℕ) where
  pos : 1 ≤ p
  width : 2 ≤ m
  fit : 2*m*p ≤ b
  rem : b < 2*m*p + 2*p

namespace Tile

variable (t : Tile b p m)

def zone (_t : Tile b p m) (i : Fin p) := window b (m*i.val) m

def row (_t : Tile b p m) (i : Fin p) (j : ℕ) := stripe b (m*i.val) m j

def core (_t : Tile b p m) := (univ : Finset (Fin b)).filter fun x => x.val < 2*m*p

def endpoint (_t : Tile b p m) (i : Fin p) :=
  (univ : Finset (Fin b)).filter fun x =>
    x.val = 2*m*i.val ∨ x.val+1 = 2*m*i.val+2*m

def ends (t : Tile b p m) := univ.biUnion t.endpoint

def tail (t : Tile b p m) := univ \ t.core

def half (_t : Tile b p m) (c : Bool) :=
  window b (if c then m/2 else 0) (m/2)

@[simp] lemma mem_zone {i : Fin p} : x ∈ t.zone i ↔
    2*m*i.val ≤ x.val ∧ x.val < 2*m*i.val+2*m := by
  simp only [zone,mem_window,Nat.mul_assoc]

@[simp] lemma mem_row {i : Fin p} : x ∈ t.row i j ↔ x ∈ t.zone i ∧ x.val%2=j :=
  mem_stripe

@[simp] lemma mem_core : x ∈ t.core ↔ x.val < 2*m*p := by simp [core]

@[simp] lemma mem_tail : x ∈ t.tail ↔ 2*m*p ≤ x.val := by simp [tail]

@[simp] lemma mem_endpoint {i : Fin p} :
    x ∈ t.endpoint i ↔ x.val = 2*m*i.val ∨ x.val+1 = 2*m*i.val+2*m := by simp [endpoint]

lemma to_ends {i : Fin p} (he : x ∈ t.endpoint i) : x ∈ t.ends :=
  mem_biUnion.mpr ⟨i,mem_univ _,he⟩

lemma zone_fits (_t : Tile b p m) (i : Fin p) : 2*m*i.val+2*m ≤ 2*m*p := by
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ i.isLt

include t in
lemma base_fit : 2*m ≤ b := by
  have := Nat.mul_le_mul_left (2*m) t.pos
  simp only [mul_one] at this
  exact this.trans t.fit

lemma row_card (i : Fin p) (hj : j < 2) : (t.row i j).card = m := by
  apply stripe_card _ hj
  rw [← Nat.mul_assoc]
  exact (t.zone_fits i).trans t.fit

lemma zone_sub (i : Fin p) : t.zone i ⊆ t.core := by
  intro x hx
  exact t.mem_core.mpr ((t.mem_zone.mp hx).2.trans_le (t.zone_fits i))

lemma endpoint_sub (i : Fin p) : t.endpoint i ⊆ t.zone i := by
  intro x hx
  have := t.mem_endpoint.mp hx
  have := t.width
  rw [mem_zone]
  omega

lemma ends_sub : t.ends ⊆ t.core := by
  intro x hx
  obtain ⟨i,_,he⟩ := mem_biUnion.mp hx
  exact t.zone_sub i (t.endpoint_sub i he)

lemma unique {i j : Fin p} (hi : x ∈ t.zone i) (hj : x ∈ t.zone j) : i = j := by
  have a := t.mem_zone.mp hi
  have b := t.mem_zone.mp hj
  rcases lt_trichotomy i.val j.val with l|e|l
  · have := Nat.mul_le_mul_left (2*m) (show i.val + 1 ≤ j.val from l)
    rw [Nat.mul_succ] at this
    omega
  · exact Fin.ext e
  · have := Nat.mul_le_mul_left (2*m) (show j.val + 1 ≤ i.val from l)
    rw [Nat.mul_succ] at this
    omega

lemma zone_of_core (h : x ∈ t.core) : ∃ i, x ∈ t.zone i := by
  have hw : 0 < 2*m := by have := t.width; omega
  have bound : x.val / (2*m) < p := by
    rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm p]
    exact t.mem_core.mp h
  refine ⟨⟨x.val/(2*m),bound⟩,t.mem_zone.mpr ⟨Nat.mul_div_le _ _,?_⟩⟩
  change x.val < 2*m*(x.val/(2*m))+2*m
  have := Nat.mod_add_div x.val (2*m)
  have := Nat.mod_lt x.val hw
  omega

lemma end_of_core {x : Fin b} (h : x ∈ t.core)
    (ex : x.val = 0 ∨ x.val+1 = b) : x ∈ t.ends := by
  obtain ⟨i,hi⟩ := t.zone_of_core h
  have := t.mem_zone.mp hi
  have := (t.zone_fits i).trans t.fit
  apply t.to_ends (i:=i)
  rw [mem_endpoint]
  omega

lemma ends_card : t.ends.card ≤ 2*p := by
  have tally : ∀ i ∈ univ, (t.endpoint i).card ≤ 2 := by
    intro i _
    let f (x : Fin b) : Bool := decide (x.val = 2*m*i.val)
    have few : (t.endpoint i).card ≤ (univ : Finset Bool).card := by
      apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
      intro u hu v hv e
      have := t.mem_endpoint.mp hu
      have := t.mem_endpoint.mp hv
      have same : (u.val = 2*m*i.val ↔ v.val = 2*m*i.val) := by simpa [f] using e
      exact Fin.ext (by omega)
    simpa using few
  simpa [ends,Nat.mul_comm] using card_biUnion_le_card_mul _ _ _ tally

lemma tail_card : t.tail.card ≤ 2*p := by
  let f (x : Fin b) := x.val - 2*m*p
  apply le_trans (b:=(range (2*p)).card) _ (card_range _).le
  apply card_le_card_of_injOn f
  · intro x hx
    have := t.rem
    have := t.pos
    rw [Finset.mem_coe, mem_range]
    unfold f
    omega
  · intro x hx y hy e
    have := t.mem_tail.mp hx
    have := t.mem_tail.mp hy
    unfold f at e
    exact Fin.ext (by omega)

lemma half_sub (c : Bool) : t.half c ⊆ t.zone ⟨0,t.pos⟩ := by
  intro x hx
  simp only [half, mem_window] at hx
  rw [mem_zone]
  simp only [Nat.mul_zero]
  split at hx <;> omega

lemma half_disjoint : Disjoint (t.half true) (t.half false) := by
  apply disjoint_left.mpr
  intro x h f
  simp [half] at h f
  omega

lemma half_room (s : Spec C b) (c shade : Bool) :
    m/2 ≤ (t.half c ∩ s.opposite shade).card := by
  apply window_opposite
  have := t.base_fit
  split <;> omega

end Tile

end LargeTransversals.Piece

end

section

/-!
# Connectivity after vertex deletion

Either a whole subpath remains, or each loses exactly one vertex.
In the latter case an intact half of the first subpath is a common
target for the two ends of every subpath.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph Connectivity

variable {b m p r : ℕ} {H : SimpleGraph (Fin b)} {S : Finset (Fin b)} {x y z : Fin b}

/-- Both points survive, and are connected in the induced graph. -/
def Linked (H : SimpleGraph (Fin b)) (S : Finset (Fin b)) (x y : Fin b) : Prop :=
  ∃ (hx : x ∉ S) (hy : y ∉ S), (rest H S).Reachable ⟨x,hx⟩ ⟨y,hy⟩

lemma Linked.refl (hx : x ∉ S) : Linked H S x x :=
  ⟨hx,hx,Reachable.refl _⟩

lemma Linked.symm (l : Linked H S x y) : Linked H S y x := by
  obtain ⟨hx,hy,h⟩ := l
  exact ⟨hy,hx,h.symm⟩

lemma Linked.trans (l : Linked H S x y) (a : Linked H S y z) : Linked H S x z := by
  obtain ⟨hx,_,h⟩ := l
  obtain ⟨_,hz,r⟩ := a
  exact ⟨hx,hz,h.trans r⟩

lemma Linked.edge (e : H.Adj x y) (hx : x ∉ S) (hy : y ∉ S) : Linked H S x y := by
  have adj : (rest H S).Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
  exact ⟨hx,hy,adj.reachable⟩

lemma segment {x y : Fin b} (chain : rail b ≤ H) (le : x.val ≤ y.val)
    (clear : ∀ v : Fin b, x.val ≤ v.val → v.val ≤ y.val → v ∉ S) :
    Linked H S x y := by
  by_cases e : x = y
  · subst y
    exact Linked.refl (clear x le_rfl le_rfl)
  let z : Fin b := ⟨y.val-1,by omega⟩
  have a : z.val+1 = y.val := by change y.val-1+1=y.val; omega
  have front : Linked H S x z :=
    segment (y:=z) chain (by omega) (fun v h k => clear v h (by omega))
  exact front.trans (Linked.edge (chain (.inl a)) (clear z (by omega) (by omega))
    (clear y le le_rfl))
termination_by y.val

def Joined (H : SimpleGraph (Fin b)) (S A : Finset (Fin b)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Linked H S x y

lemma window_joined {a : ℕ} (chain : rail b ≤ H)
    (clear : ∀ v ∈ window b a m, v ∉ S) : Joined H S (window b a m) := by
  intro x hx y hy
  rw [mem_window] at hx hy
  rcases le_total x.val y.val with le|le
  · exact segment chain le (fun v h k => clear _ (mem_window.mpr (by omega)))
  · exact (segment chain le (fun v h k => clear _ (mem_window.mpr (by omega)))).symm

namespace Tile

variable {t : Tile b p m}

/-- The incidences used for connectivity. In the second application
we allow one more block than there can be deletions, so gates are vacuous. -/
structure Access (t : Tile b p m) (H : SimpleGraph (Fin b)) (r : ℕ) : Prop where
  chain : rail b ≤ H
  cross : ∀ i j : Fin p, i ≠ j → ∀ x ∈ t.zone i, ∃ y ∈ t.zone j, H.Adj x y
  gates : p < r → ∀ x ∈ t.ends, ∀ c : Bool, ∃ y ∈ t.half c, H.Adj x y
  spare : ∀ x ∈ t.tail, ∃ A : Finset (Fin b), r ≤ A.card ∧ A ⊆ t.core ∧ ∀ y ∈ A, H.Adj x y

lemma endpoint_link (chain : rail b ≤ H) {i : Fin p} (hx : x ∈ t.zone i)
    (alive : x ∉ S) (hz : z ∈ S)
    (only : ∀ y ∈ t.zone i, y ∈ S → y = z) :
    ∃ v ∈ t.ends, Linked H S x v := by
  have w := t.width
  have fit := (t.zone_fits i).trans t.fit
  have pos := t.mem_zone.mp hx
  have ne : x ≠ z := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne (show x.val ≠ z.val from fun e => ne (Fin.ext e)) with l|l
  · let v : Fin b := ⟨2*m*i.val,by omega⟩
    have p : v.val = 2*m*i.val := rfl
    refine ⟨v,t.to_ends (i:=i) (t.mem_endpoint.mpr (.inl p)),Linked.symm ?_⟩
    apply segment chain (by omega)
    intro u a c hu
    have := only u (t.mem_zone.mpr (by omega)) hu
    omega
  · let v : Fin b := ⟨2*m*i.val+2*m-1,by omega⟩
    have p : v.val+1 = 2*m*i.val+2*m := by change 2*m*i.val+2*m-1+1 = _; omega
    refine ⟨v,t.to_ends (i:=i) (t.mem_endpoint.mpr (.inr p)),?_⟩
    apply segment chain (by omega)
    intro u a c hu
    have := only u (t.mem_zone.mpr (by omega)) hu
    omega

lemma one_deleted (small : S.card ≤ p) (all : ∀ i, ∃ x ∈ t.zone i, x ∈ S) :
    S.card = p ∧ ∀ i, ∃ z ∈ S, ∀ x ∈ t.zone i, x ∈ S → x = z := by
  choose z hz mem using all
  have inj : Function.Injective z := by
    intro i j eq
    exact t.unique (hz i) (eq.symm ▸ hz j)
  have sub : univ.image z ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have size : (univ.image z).card = p := by rw [card_image_of_injective _ inj,card_fin]
  have eq : univ.image z = S := eq_of_subset_of_card_le sub (small.trans size.symm.le)
  refine ⟨eq ▸ size,?_⟩
  intro i
  refine ⟨z i,mem i,?_⟩
  intro x hx hS
  rw [← eq] at hS
  obtain ⟨j,_,rfl⟩ := mem_image.mp hS
  exact congrArg z (t.unique (hz j) hx)

lemma Access.to_window (data : t.Access H r) (room : r ≤ p+1) (small : S.card < r) :
    ∃ A : Finset (Fin b), Joined H S A ∧
      ∀ x ∈ t.core, x ∉ S → ∃ y ∈ A, Linked H S x y := by
  by_cases clear : ∃ i, ∀ x ∈ t.zone i, x ∉ S
  · obtain ⟨i,hi⟩ := clear
    refine ⟨t.zone i,window_joined data.chain hi,?_⟩
    intro x hx alive
    obtain ⟨j,hj⟩ := t.zone_of_core hx
    by_cases e : j = i
    · subst j
      exact ⟨x,hj,Linked.refl alive⟩
    obtain ⟨y,hy,adj⟩ := data.cross j i e x hj
    exact ⟨y,hy,Linked.edge adj alive (hi _ hy)⟩
  push Not at clear
  obtain ⟨card,rows⟩ := one_deleted (t:=t) (S:=S) (by omega) clear
  obtain ⟨z,hz,only⟩ := rows ⟨0,t.pos⟩
  obtain ⟨c,hc⟩ : ∃ c : Bool, ∀ v ∈ t.half c, v ∉ S := by
    by_cases e : z ∈ t.half true
    · refine ⟨false,?_⟩
      intro v hv hs
      have := only v (t.half_sub _ hv) hs
      exact disjoint_left.mp t.half_disjoint e (this ▸ hv)
    · exact ⟨true,fun v hv hs => e (only v (t.half_sub _ hv) hs ▸ hv)⟩
  refine ⟨t.half c,window_joined data.chain hc,?_⟩
  intro x hx alive
  obtain ⟨i,hi⟩ := t.zone_of_core hx
  obtain ⟨w,hw,uniq⟩ := rows i
  obtain ⟨v,hv,link⟩ := endpoint_link data.chain hi alive hw uniq
  obtain ⟨y,hy,e⟩ := data.gates (by omega) v hv c
  obtain ⟨a,b,walk⟩ := link
  exact ⟨y,hy,(show Linked H S x v from ⟨a,b,walk⟩).trans
    (Linked.edge e b (hc _ hy))⟩

theorem Access.connected (data : t.Access H r) (room : r ≤ p+1) (many : r ≤ b)
    (S : Finset (Fin b)) (small : S.card < r) : (rest H S).Connected := by
  obtain ⟨A,joined,access⟩ := data.to_window room small
  have reach : ∀ x : Fin b, x ∉ S → ∃ y ∈ A, Linked H S x y := by
    intro x hx
    by_cases e : x ∈ t.core
    · exact access _ e hx
    have ht : x ∈ t.tail := mem_sdiff.mpr ⟨mem_univ _,e⟩
    obtain ⟨U,size,sub,adj⟩ := data.spare x ht
    obtain ⟨z,hz,alive⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le size)
    obtain ⟨y,hy,link⟩ := access z (sub hz) alive
    exact ⟨y,hy,(Linked.edge (adj z hz) hx alive).trans link⟩
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (Fin b)).card from by rw [card_fin]; omega)
  refine @Connected.mk _ _ ?_ ⟨⟨z,hz⟩⟩
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨u,hu,a⟩ := reach x hx
  obtain ⟨v,hv,b⟩ := reach y hy
  obtain ⟨_,_,walk⟩ := (a.trans (joined u hu v hv)).trans b.symm
  exact walk

end Tile

end LargeTransversals.Piece

end

section

/-!
# Passage between edge-labelled networks and simple graphs

The fixed graph is given one distinct label per edge. Additional labels
will be the positions of one matching, and are allowed to represent
parallel edges during switching.
-/

namespace LargeTransversals.Piece.Net

open Finset SimpleGraph Switching
open scoped Classical Sym2

noncomputable section

variable {V E : Type*} {g : Network E V} {G : SimpleGraph V}
  {x y : V} {e : E} {l : List E} {s : ℕ}

def edge (g : Network E V) (e : E) : Sym2 V := s(g.left e, g.right e)

lemma step_iff : g.step e x y ↔ edge g e = s(x,y) := by
  rw [edge,Sym2.eq_iff]
  unfold Network.step
  tauto

/-- The simple graph that records the edges present in a labelled network. -/
def Presents (g : Network E V) (G : SimpleGraph V) : Prop :=
  ∀ x y, G.Adj x y ↔ ∃ e, g.step e x y

lemma walk_of_run (r : g.Run x y l)
    (used : ∀ e ∈ l, edge g e ∈ G.edgeSet) :
    ∃ w : G.Walk x y, w.edges = l.map (edge g) := by
  induction r with
  | nil => exact ⟨.nil,rfl⟩
  | @cons x y z e l step _ ih =>
    obtain ⟨w,hw⟩ := ih (fun f hf => used _ (List.mem_cons_of_mem e hf))
    have adj := used _ (List.mem_cons_self ..)
    rw [step_iff.mp step] at adj
    change G.Adj x y at adj
    exact ⟨.cons adj w,by rw [Walk.edges_cons,hw,List.map_cons,step_iff.mp step]⟩

lemma Presents.walk (pr : Presents g G) (r : g.Run x y l) :
    ∃ w : G.Walk x y, w.length = l.length := by
  obtain ⟨w,hw⟩ := walk_of_run (G := G) r (fun e _ =>
    (pr _ _).mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
  exact ⟨w,by rw [← Walk.length_edges,hw,List.length_map]⟩

lemma Presents.run (pr : Presents g G) (w : G.Walk x y) :
    ∃ l, g.Run x y l ∧ l.map (edge g) = w.edges := by
  induction w with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons x y z a w ih =>
    obtain ⟨e,he⟩ := (pr _ _).mp a
    obtain ⟨l,r,eq⟩ := ih
    exact ⟨e::l,.cons he r,by rw [List.map_cons,step_iff.mp he,eq,Walk.edges_cons]⟩

lemma Presents.clean (pr : Presents g G) (ok : g.Clear s) : Clean G (s+1) := by
  intro x w nd pos
  obtain ⟨l,r,eq⟩ := pr.run w
  have len : w.length = l.length := by rw [← Walk.length_edges,← eq,List.length_map]
  cases l with
  | nil => change w.length = 0 at len; omega
  | cons e l =>
    by_contra! short
    rw [← eq] at nd
    exact ok e ⟨x,e::l,r,List.Nodup.of_map _ nd,List.mem_cons_self ..,by omega⟩

lemma injective (ok : g.Clear s) (hs : 2 ≤ s) : Function.Injective (edge g) := by
  intro e f he
  by_contra diff
  have rev : g.step f (g.right e) (g.left e) := step_iff.mpr
    (he.symm.trans Sym2.eq_swap)
  exact ok e ⟨g.left e,[e,f],.cons (.inl ⟨rfl,rfl⟩) (.cons rev .nil),
    by simp [diff],by simp,hs⟩

/-- In a given list, at most two labels can meet one vertex.
The left and right lists are treated separately. -/
lemma forbidden_bound [Fintype V] {q n : ℕ} {F : Finset E}
    (pr : Presents g G) (ctl : Controlled G q) (hq : 2 ≤ q)
    (a : Set.InjOn g.left F) (b : Set.InjOn g.right F) (e : E) :
    (F.filter (fun f => ¬g.Far (n+1) e f)).card ≤ 8000*q^n := by
  let S := ball G (g.left e) n ∪ ball G (g.right e) n
  have bound : S.card ≤ 4000*q^n := by
    have left := ctl.ball hq (g.left e) n
    have right := ctl.ball hq (g.right e) n
    have := card_union_le (ball G (g.left e) n) (ball G (g.right e) n)
    unfold S
    omega
  let A := F.filter fun f => g.left f ∈ S
  let B := F.filter fun f => g.right f ∈ S
  have sub : F.filter (fun f => ¬g.Far (n+1) e f) ⊆ A ∪ B := by
    intro f hf
    obtain ⟨mem,near⟩ := mem_filter.mp hf
    have meet : g.left f ∈ S ∨ g.right f ∈ S := by
      by_contra! miss
      apply near
      intro x y l hx hy r
      obtain ⟨w,len⟩ := pr.walk r
      have hy' : y ∉ S := hy.elim (fun eq => eq.symm ▸ miss.1) (fun eq => eq.symm ▸ miss.2)
      have close : y ∉ ball G x n := by
        intro inside
        rcases hx with rfl | rfl
        · exact hy' (mem_union_left _ inside)
        · exact hy' (mem_union_right _ inside)
      exact len ▸ away_of_notMem close w
    exact mem_union.mpr (meet.imp (fun m => mem_filter.mpr ⟨mem,m⟩)
      (fun m => mem_filter.mpr ⟨mem,m⟩))
  have smallA : A.card ≤ S.card :=
    card_le_card_of_injOn g.left (fun _ h => (mem_filter.mp h).2)
      (a.mono (fun _ h => (mem_filter.mp h).1))
  have smallB : B.card ≤ S.card :=
    card_le_card_of_injOn g.right (fun _ h => (mem_filter.mp h).2)
      (b.mono (fun _ h => (mem_filter.mp h).1))
  have := (card_le_card sub).trans (card_union_le A B)
  omega

end

end LargeTransversals.Piece.Net

end

section

/-! # Switching one perfect matching in the presence of fixed edges -/

namespace LargeTransversals.Piece.Net

open Finset SimpleGraph Switching
open scoped Classical Sym2

noncomputable section

variable {V : Type*} {G : SimpleGraph V} {m n q : ℕ} {a b : Fin m → V}

/-- Adjoin all edges between the corresponding list positions. -/
def matched (G : SimpleGraph V) (a b : Fin m → V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ∃ i, s(a i,b i) = s(x,y))
  symm := by
    constructor
    rintro x y (e|⟨ne,i,h⟩)
    · exact .inl e.symm
    · exact .inr ⟨ne.symm,i,h.trans Sym2.eq_swap⟩
  loopless := by
    constructor
    rintro x (e|⟨e,_⟩)
    · exact e.ne rfl
    · exact e rfl

abbrev Label (G : SimpleGraph V) (m : ℕ) := G.edgeSet ⊕ Fin m

def active (G : SimpleGraph V) (m : ℕ) : Finset (Label G m) :=
  univ.image Sum.inr

@[simp] lemma fixed_not_active {e : G.edgeSet} : Sum.inl e ∉ active G m := by
  simp [active]

@[simp] lemma active_inr {i : Fin m} : Sum.inr i ∈ active G m := by simp [active]

@[simp] lemma card_active (G : SimpleGraph V) (m : ℕ) : (active G m).card = m := by
  rw [active,card_image_of_injective _ Sum.inr_injective,card_fin]

def arrange (p : Equiv.Perm (Label G m)) (σ : Equiv.Perm (Fin m)) : Prop :=
  (∀ e, p (.inl e) = .inl e) ∧ (∀ i, p (.inr i) = .inr (σ i))

variable [Fintype V]

def lists (G : SimpleGraph V) (a b : Fin m → V) : Lists (Label G m) V where
  ends := ⟨Sum.elim (fun e => e.val.out.1) a,Sum.elim (fun e => e.val.out.2) b⟩
  movable := active G m
  pool := univ.filter (fun p => ∃ σ, arrange p σ)
  nonempty := ⟨Equiv.refl _,mem_filter.mpr
    ⟨mem_univ _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩⟩
  group := fun _ => active G m
  closed := by
    intro p hp e he f hf
    obtain ⟨_,σ,fix,mov⟩ := mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    refine mem_filter.mpr ⟨mem_univ _,(Equiv.swap i j).trans σ,?_,?_⟩
    · intro a
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      exact fix _
    · intro l
      rw [Equiv.trans_apply,Equiv.trans_apply]
      have same : Equiv.swap (Sum.inr i : Label G m) (Sum.inr j) (.inr l) =
          .inr (Equiv.swap i j l) := by
        simp only [Equiv.swap_apply_def,Sum.inr.injEq]
        split_ifs <;> rfl
      rw [same,mov]

lemma mem_pool {p : Equiv.Perm (Label G m)} :
    p ∈ (lists G a b).pool ↔ ∃ σ, arrange p σ := by
  change p ∈ univ.filter (fun p => ∃ σ, arrange p σ) ↔ _
  simp

variable {p : Equiv.Perm (Label G m)} {σ : Equiv.Perm (Fin m)}

lemma fixed_edge (hp : arrange p σ) (e : G.edgeSet) :
    edge ((lists G a b).graph p) (.inl e) = e.val := by
  change s(e.val.out.1, (Sum.elim (fun e : G.edgeSet => e.val.out.2) b) (p (.inl e))) = _
  rw [hp.1]
  exact Sym2.mk_fst_out_snd_out _

lemma moving_edge (hp : arrange p σ) (i : Fin m) :
    edge ((lists G a b).graph p) (.inr i) = s(a i,b (σ i)) := by
  change s(a i, (Sum.elim (fun e : G.edgeSet => e.val.out.2) b) (p (.inr i))) = _
  rw [hp.2]
  rfl

lemma present_match (sep : ∀ i j, a i ≠ b j) (hp : arrange p σ) :
    Presents ((lists G a b).graph p) (matched G a (b ∘ σ)) := by
  intro x y
  constructor
  · rintro (e|⟨_,i,h⟩)
    · exact ⟨.inl ⟨s(x,y),e⟩,step_iff.mpr (fixed_edge hp _)⟩
    · exact ⟨.inr i,step_iff.mpr ((moving_edge hp _).trans h)⟩
  · rintro ⟨e,he⟩
    rw [step_iff] at he
    cases e with
    | inl e =>
      rw [fixed_edge hp] at he
      exact .inl (show s(x,y) ∈ G.edgeSet from he ▸ e.property)
    | inr i =>
      rw [moving_edge hp] at he
      refine .inr ⟨?_,i,he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact sep _ _
      · exact (sep _ _).symm

lemma fixed_clear (clean : Clean G (n+2)) : (lists G a b).fixedClear (n+1) := by
  intro p hp x l r nd pos small
  obtain ⟨σ,hp⟩ := mem_pool.mp hp
  by_contra! fixed
  have only : ∀ e ∈ l, ∃ f : G.edgeSet, e = Sum.inl f := by
    rintro (f|i) he
    · exact ⟨f,rfl⟩
    · exact False.elim (fixed (.inr i) active_inr he)
  obtain ⟨w,hw⟩ := walk_of_run (G:=G) r (by
    intro e he
    obtain ⟨f,rfl⟩ := only e he
    rw [fixed_edge hp]
    exact f.property)
  have no : w.edges.Nodup := by
    rw [hw,List.nodup_map_iff_inj_on nd]
    intro i hi j hj eq
    obtain ⟨u,rfl⟩ := only i hi
    obtain ⟨v,rfl⟩ := only j hj
    rw [fixed_edge hp,fixed_edge hp] at eq
    exact congrArg Sum.inl (Subtype.ext eq)
  have len : w.length = l.length := by rw [← Walk.length_edges,hw,List.length_map]
  have := clean x w no (by omega)
  omega

/-- One application of Lemma 6.1. No new matched pair coincides
with an existing edge, even when repeated applications use the same lists. -/
theorem switch (ha : Function.Injective a) (hb : Function.Injective b)
    (sep : ∀ i j, a i ≠ b j) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (long : 8000*q^n < m) (clean : Clean G (n+2))
    (ctl : ∀ σ : Equiv.Perm (Fin m), Controlled (matched G a (b ∘ σ)) q) :
    ∃ σ : Equiv.Perm (Fin m), Clean (matched G a (b ∘ σ)) (n+2) ∧
      ∀ i, ¬ G.Adj (a i) (b (σ i)) := by
  have bounds : (lists G a b).ballBound (n+1) (8000*q^n) := by
    intro p hp e _
    obtain ⟨σ,hp⟩ := mem_pool.mp hp
    refine forbidden_bound (F := active G m) (present_match sep hp) (ctl σ) hq ?_ ?_ e
    · intro u hu v hv eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact congrArg Sum.inr (ha eq)
    · intro u hu v hv eq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      change Sum.elim (fun e : G.edgeSet => e.val.out.2) b (p (.inr i)) =
        Sum.elim (fun e : G.edgeSet => e.val.out.2) b (p (.inr j)) at eq
      rw [hp.2,hp.2] at eq
      exact congrArg Sum.inr (σ.injective (hb eq))
  obtain ⟨p,hp,ok⟩ := (lists G a b).exists_clear (fixed_clear clean) bounds (by
    intro e _
    change _ < (active G m).card
    rwa [card_active])
  obtain ⟨σ,hp⟩ := mem_pool.mp hp
  refine ⟨σ,(present_match sep hp).clean ok,?_⟩
  intro i old
  let f : G.edgeSet := ⟨s(a i,b (σ i)),old⟩
  have eq : (Sum.inr i : Label G m) = Sum.inl f :=
    injective ok (by omega) ((moving_edge hp i).trans (fixed_edge hp f).symm)
  contradiction

end

end LargeTransversals.Piece.Net

end

section

/-!
# Adding prescribed families of matchings

At each stage the new matching is switched while all previous edges
remain fixed. Exact degree increments follow from the absence of parallel
edges. In particular, no lists with repeated positions are needed.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical Sym2

noncomputable section

variable {V : Type*} [Fintype V] {m n q : ℕ}
  {G H : SimpleGraph V} {A B : Finset V} {c : V → Bool}

/-- Every vertex in the first list has a neighbor in the second, and conversely. -/
def Meets (G H : SimpleGraph V) (A B : Finset V) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, H.Adj x y ∧ ¬G.Adj x y) ∧
  (∀ y ∈ B, ∃ x ∈ A, H.Adj x y ∧ ¬G.Adj x y)

omit [Fintype V] in
lemma Meets.mono {G' H' : SimpleGraph V} (hit : Meets G H A B)
    (old : G' ≤ G) (sub : H ≤ H') : Meets G' H' A B := by
  constructor
  · intro x h
    obtain ⟨y,hy,e,n⟩ := hit.1 x h
    exact ⟨y,hy,sub e,fun a => n (old a)⟩
  · intro y h
    obtain ⟨x,hx,e,n⟩ := hit.2 y h
    exact ⟨x,hx,sub e,fun a => n (old a)⟩

/-- The increment at a vertex when a list pair is installed. -/
def gain (A B : Finset V) (x : V) : ℕ := if x ∈ A ∨ x ∈ B then 1 else 0

namespace Net

structure Enumerates (a : Fin m → V) (A : Finset V) : Prop where
  inj : Function.Injective a
  mem : ∀ x, x ∈ A ↔ ∃ i, a i = x

omit [Fintype V] in
lemma enumeration (A : Finset V) (size : A.card = m) : ∃ a : Fin m → V, Enumerates a A := by
  let e := Finset.equivFinOfCardEq size
  refine ⟨fun i => (e.symm i).val,?_,?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro x
    constructor
    · intro hx
      exact ⟨e ⟨x,hx⟩,by simp⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm _).property

variable {a b : Fin m → V}

omit [Fintype V] in
lemma Enumerates.at (e : Enumerates a A) (i : Fin m) : a i ∈ A := (e.mem _).mpr ⟨i,rfl⟩

omit [Fintype V] in
lemma Enumerates.permute (e : Enumerates a A) (σ : Equiv.Perm (Fin m)) :
    Enumerates (a ∘ σ) A := by
  refine ⟨e.inj.comp σ.injective,?_⟩
  intro x
  rw [e.mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,by simp⟩
  · rintro ⟨i,h⟩
    exact ⟨_,h⟩

omit [Fintype V] in
lemma unique_mate (ha : Function.Injective a) (hb : Function.Injective b)
    (sep : ∀ i j, a i ≠ b j) {x y z : V}
    (e : ∃ i, s(a i,b i) = s(x,y)) (f : ∃ j, s(a j,b j) = s(x,z)) : y = z := by
  obtain ⟨i,hi⟩ := e
  obtain ⟨j,hj⟩ := f
  rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp hj with ⟨h,k⟩ | ⟨h,k⟩
  · exact (congrArg b (ha h)).symm.trans k
  · exact False.elim (sep _ _ k.symm)
  · exact False.elim (sep _ _ h)
  · exact (congrArg a (hb k)).symm.trans h

lemma matched_degree (G : SimpleGraph V) (ea : Enumerates a A) (eb : Enumerates b B)
    (sep : ∀ i j, a i ≠ b j) (x : V) :
    deg (matched G a b) x ≤ deg G x + gain A B x ∧
    ((∀ i, ¬ G.Adj (a i) (b i)) →
      deg (matched G a b) x = deg G x + gain A B x) := by
  by_cases hit : x ∈ A ∨ x ∈ B
  · obtain ⟨y,e⟩ : ∃ y, ∃ i, s(a i,b i) = s(x,y) := by
      rcases hit with h|h
      · obtain ⟨i,rfl⟩ := (ea.mem _).mp h
        exact ⟨_,i,rfl⟩
      · obtain ⟨i,rfl⟩ := (eb.mem _).mp h
        exact ⟨_,i,Sym2.eq_swap⟩
    have ne : x ≠ y := by
      obtain ⟨i,hi⟩ := e
      rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact sep _ _
      · exact (sep _ _).symm
    have same : nbr (matched G a b) x = insert y (nbr G x) := by
      ext z
      rw [mem_nbr,mem_insert,mem_nbr]
      constructor
      · rintro (a | ⟨_,h⟩)
        · exact .inr a
        · exact .inl (unique_mate ea.inj eb.inj sep h e)
      · rintro (rfl|h)
        · exact .inr ⟨ne,e⟩
        · exact .inl h
    rw [gain,ite_eq_left hit,deg,same]
    refine ⟨card_insert_le _ _,?_⟩
    intro fresh
    apply card_insert_of_notMem
    intro hy
    obtain ⟨i,hi⟩ := e
    rw [mem_nbr] at hy
    rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fresh _ hy
    · exact fresh _ hy.symm
  · have same : nbr (matched G a b) x = nbr G x := by
      ext y
      rw [mem_nbr,mem_nbr]
      constructor
      · rintro (h | ⟨_,i,hi⟩)
        · exact h
        rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact False.elim (hit (.inl (ea.at _)))
        · exact False.elim (hit (.inr (eb.at _)))
      · exact Or.inl
    simp [deg,same,gain,hit]

end Net

open Net

/-- One matching preserving girth, colors and all previous edges. -/
lemma match_one (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hc : Clean G (n+2)) (bip : Girth.TwoColors G c)
    (size : A.card = B.card) (long : 8000*q^n < A.card)
    (diff : ∀ x ∈ A, ∀ y ∈ B, c x ≠ c y)
    (room : ∀ x, deg G x + gain A B x ≤ q+1) :
    ∃ H, G ≤ H ∧ Clean H (n+2) ∧ Girth.TwoColors H c ∧ Meets G H A B ∧
      ∀ x, deg H x = deg G x + gain A B x := by
  obtain ⟨a,ea⟩ := enumeration A rfl
  obtain ⟨b,eb⟩ := enumeration B size.symm
  have sep : ∀ i j, a i ≠ b j :=
    fun i j he => diff _ (ea.at i) _ (eb.at j) (congrArg c he)
  obtain ⟨σ,ok,fresh⟩ := Net.switch ea.inj eb.inj sep hq hn long hc (by
    intro σ
    have cap : ∀ x, deg (matched G a (b ∘ σ)) x ≤ q+1 :=
      fun x => (matched_degree G ea (eb.permute σ) (fun i j => sep i (σ j)) x).1.trans
        (room x)
    exact ⟨fun x => (cap x).trans (by omega),by rw [excess_zero cap]; omega⟩)
  have e := eb.permute σ
  have sep' : ∀ i j, a i ≠ (b ∘ σ) j := fun i j => sep i (σ j)
  refine ⟨matched G a (b ∘ σ),fun _ _ h => .inl h,ok,?_,?_,?_⟩
  · rintro x y (h|⟨_,i,hi⟩)
    · exact bip _ _ h
    rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact diff _ (ea.at i) _ (e.at i)
    · exact (diff _ (ea.at i) _ (e.at i)).symm
  · constructor
    · intro x hx
      obtain ⟨i,rfl⟩ := (ea.mem _).mp hx
      exact ⟨_,e.at i,.inr ⟨sep' _ _,i,rfl⟩,fresh i⟩
    · intro y hy
      obtain ⟨i,rfl⟩ := (e.mem _).mp hy
      exact ⟨_,ea.at i,.inr ⟨sep' _ _,i,rfl⟩,fresh i⟩
  · exact fun x => (matched_degree G ea e sep' x).2 fresh

/-- A family of matching requests, executed in arbitrary order. -/
theorem match_all {I : Type*} (T : Finset I) (L R : I → Finset V)
    (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hc : Clean G (n+2)) (bip : Girth.TwoColors G c)
    (size : ∀ i ∈ T, (L i).card = (R i).card)
    (long : ∀ i ∈ T, 8000*q^n < (L i).card)
    (diff : ∀ i ∈ T, ∀ x ∈ L i, ∀ y ∈ R i, c x ≠ c y)
    (room : ∀ x, deg G x + ∑ i ∈ T, gain (L i) (R i) x ≤ q+1) :
    ∃ H, G ≤ H ∧ Clean H (n+2) ∧ Girth.TwoColors H c ∧ (∀ i ∈ T, Meets G H (L i) (R i)) ∧
      ∀ x, deg H x = deg G x + ∑ i ∈ T, gain (L i) (R i) x := by
  induction T using Finset.induction_on with
  | empty => exact ⟨G,le_rfl,hc,bip,by simp,by simp⟩
  | @insert i T hi ih =>
    have sub : T ⊆ insert i T := subset_insert _ _
    obtain ⟨H,hG,cl,col,hit,degH⟩ := ih
      (fun j h => size j (sub h)) (fun j h => long j (sub h))
      (fun j h => diff j (sub h)) (fun x =>
        (Nat.add_le_add_left (sum_le_sum_of_subset sub) _).trans (room x))
    have here : i ∈ insert i T := mem_insert_self _ _
    obtain ⟨K,hH,ok,colors,meet,degK⟩ := match_one hq hn cl col (size _ here)
      (long _ here) (diff _ here) (by
        intro x
        have ax := room x
        rw [sum_insert hi] at ax
        rw [degH]
        omega)
    refine ⟨K,hG.trans hH,ok,colors,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact meet.mono hG le_rfl
      · exact (hit _ h).mono le_rfl hH
    · intro x
      rw [degK,degH,sum_insert hi]
      omega

end

end LargeTransversals.Piece

end

section

/-!
# Matching the equal subpaths

For each ordered pair of distinct subpaths we match the even positions
of the first to the odd positions of the second. The remaining layers
match the two sides of each individual subpath.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical

namespace Tile

variable {C : Type*} {b p m q n : ℕ}
  {s : Spec C b} {G H : SimpleGraph (Fin b)} (t : Tile b p m)

abbrev Job (p q : ℕ) := (Fin p × Fin p) ⊕ (Fin p × Fin (q-p))

def jobs (p q : ℕ) : Finset (Job p q) :=
  (univ.filter fun z : Fin p × Fin p => z.1 ≠ z.2).disjSum univ

def src : Job p q → Fin p := Sum.elim Prod.fst Prod.fst

def dst : Job p q → Fin p := Sum.elim Prod.snd Prod.fst

lemma src_count (i : Fin p) (small : p ≤ q) :
    ((jobs p q).filter fun z => src z = i).card = q-1 := by
  let f : Fin p → Fin p × Fin p := fun j => (i,j)
  let g : Fin (q-p) → Fin p × Fin (q-p) := fun j => (i,j)
  have same : ((jobs p q).filter fun z => src z = i) =
      ((univ.erase i).image f).disjSum (univ.image g) := by
    ext z
    rcases z with ⟨a,b⟩|⟨a,b⟩
    · simp [jobs,src,f, eq_comm]
      grind
    · simp [jobs,src,g,eq_comm]
  have ha : Function.Injective f := fun _ _ eq => congrArg Prod.snd eq
  have hb : Function.Injective g := fun _ _ eq => congrArg Prod.snd eq
  rw [same,card_disjSum,card_image_of_injective _ ha,card_image_of_injective _ hb,
    card_erase_of_mem (mem_univ _),card_fin,card_fin]
  have := i.isLt
  omega

lemma dst_count (i : Fin p) (small : p ≤ q) :
    ((jobs p q).filter fun z => dst z = i).card = q-1 := by
  let f : Fin p → Fin p × Fin p := fun j => (j,i)
  let g : Fin (q-p) → Fin p × Fin (q-p) := fun j => (i,j)
  have same : ((jobs p q).filter fun z => dst z = i) =
      ((univ.erase i).image f).disjSum (univ.image g) := by
    ext z
    rcases z with ⟨a,b⟩|⟨a,b⟩
    · simp [jobs,dst,f, eq_comm]
      grind
    · simp [jobs,dst,g,eq_comm]
  have ha : Function.Injective f := fun _ _ eq => congrArg Prod.fst eq
  have hb : Function.Injective g := fun _ _ eq => congrArg Prod.snd eq
  rw [same,card_disjSum,card_image_of_injective _ ha,card_image_of_injective _ hb,
    card_erase_of_mem (mem_univ _),card_fin,card_fin]
  have := i.isLt
  omega

def leftRow (z : Job p q) := t.row (src z) 0

def rightRow (z : Job p q) := t.row (dst z) 1

lemma sum_gain (small : p ≤ q) (x : Fin b) :
    ∑ z ∈ jobs p q, gain (t.leftRow z) (t.rightRow z) x =
      if x ∈ t.core then q-1 else 0 := by
  calc
    _ = ((jobs p q).filter (fun z : Job p q => x ∈ t.leftRow z ∨ x ∈ t.rightRow z)).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro i _
      unfold gain
      split_ifs <;> rfl
    _ = _ := ?_
  by_cases h : x ∈ t.core
  · obtain ⟨i,hi⟩ := t.zone_of_core h
    have iff (j : Fin p) : x ∈ t.zone j ↔ j = i :=
      ⟨fun e => t.unique e hi,fun e => e.symm ▸ hi⟩
    rw [ite_eq_left h]
    rcases (show x.val%2 = 0 ∨ x.val%2 = 1 by omega) with e|e
    · simpa only [leftRow,rightRow,mem_row,iff,e,and_true,or_false,
        Nat.zero_ne_one,and_false] using src_count i small
    · simp only [leftRow,rightRow,mem_row,iff,e,and_true,
        Nat.one_ne_zero,and_false,false_or]
      exact dst_count i small
  · have absent (j : Fin p) : x ∉ t.zone j := fun h' => h (t.zone_sub j h')
    simp [leftRow,rightRow,mem_row,absent,h]

lemma row_diff (s : Spec C b) (z : Job p q) :
    ∀ x ∈ t.leftRow z, ∀ y ∈ t.rightRow z, s.color x ≠ s.color y := by
  intro x hx y hy
  have a := (t.mem_row.mp hx).2
  have b := (t.mem_row.mp hy).2
  exact s.tint_ne (i:=x.val) (j:=y.val) (by omega)

/-- All non-diagonal incidences enable direct access to any other subpath. -/
def Cross (G H : SimpleGraph (Fin b)) : Prop :=
  ∀ i j : Fin p, i ≠ j → ∀ x ∈ t.zone i, ∃ y ∈ t.zone j, H.Adj x y ∧ ¬G.Adj x y

lemma cross_of_meets (meet : ∀ z ∈ jobs p q, Meets G H (t.leftRow z) (t.rightRow z)) :
    t.Cross G H := by
  intro i j ne x hx
  rcases (show x.val%2 = 0 ∨ x.val%2 = 1 by omega) with h|h
  · have hit := (meet (.inl (i,j)) (by simp [jobs,ne])).1
    obtain ⟨y,hy,adj,fresh⟩ := hit x (t.mem_row.mpr ⟨hx,h⟩)
    exact ⟨y,(t.mem_row.mp hy).1,adj,fresh⟩
  · have hit := (meet (.inl (j,i)) (by simp [jobs,ne.symm])).2
    obtain ⟨y,hy,adj,fresh⟩ := hit x (t.mem_row.mpr ⟨hx,h⟩)
    exact ⟨y,(t.mem_row.mp hy).1,adj.symm,fun e => fresh e.symm⟩

structure Layers (t : Tile b p m) (s : Spec C b)
    (G H : SimpleGraph (Fin b)) (n q : ℕ) : Prop where
  sub : G ≤ H
  clean : Clean H (n+2)
  bip : Girth.TwoColors H s.color
  cross : t.Cross G H
  degree : ∀ x, deg H x = deg G x + (if x ∈ t.core then q-1 else 0)
  cap : ∀ x, deg H x ≤ q+1

theorem install (small : p ≤ q) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (long : 8000*q^n < m) (start : Seed s G n) :
    ∃ H, t.Layers s G H n q := by
  have room (x : Fin b) :
      deg G x + ∑ z ∈ jobs p q, gain (t.leftRow z) (t.rightRow z) x ≤ q+1 := by
    rw [t.sum_gain small]
    have := start.cap x
    split <;> omega
  obtain ⟨H,sub,ok,col,meets,degrees⟩ :=
    match_all (jobs p q) t.leftRow t.rightRow hq hn start.clean start.bip
      (fun z _ => (t.row_card (src z) (show 0 < 2 by decide)).trans
        (t.row_card (dst z) (show 1 < 2 by decide)).symm)
      (fun z _ => long.trans_eq (t.row_card (src z) (show 0 < 2 by decide)).symm)
      (fun z _ => t.row_diff s z) room
  refine ⟨H,sub,ok,col,t.cross_of_meets meets,?_,fun x => (degrees x).le.trans (room x)⟩
  exact fun x => (degrees x).trans (congrArg (deg G x + ·) (t.sum_gain small x))

end Tile

end LargeTransversals.Piece

end

section

/-! # Individual edges for the ends of the subpaths and for the remainder -/

namespace LargeTransversals.Piece.Tile

open Finset SimpleGraph
open scoped Classical

variable {C : Type*} {b p m n q : ℕ} {s : Spec C b} (t : Tile b p m)
  {G H : SimpleGraph (Fin b)} {w : Fin b → ℕ}

/-- One ticket per requested incidence. -/
def tickets (w : Fin b → ℕ) (q : ℕ) : Finset (Fin b × Fin (q+1)) :=
  univ.filter fun j => j.2.val < w j.1

lemma ticket_load (cap : ∀ x, w x ≤ q+1) (x : Fin b) :
    load (tickets w q) Prod.fst x = w x := by
  let f : Fin (w x) → Fin b × Fin (q+1) := fun i =>
    (x,⟨i.val,i.isLt.trans_le (cap x)⟩)
  have inj : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun v => v.2.val) h)
  have same : ((tickets w q).filter fun i => i.1 = x) = univ.image f := by
    ext i
    rcases i with ⟨y,j⟩
    simp only [tickets,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨⟨_,h⟩,rfl⟩
    · rintro ⟨i,hi⟩
      have h1 : x = y := congrArg Prod.fst hi
      have h2 : i.val = j.val := congrArg (fun z => z.2.val) hi
      subst y
      exact ⟨h2 ▸ i.isLt,rfl⟩
  calc
    _ = ((tickets w q).filter fun i => i.1 = x).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> rfl
    _ = _ := by rw [same,card_image_of_injective _ inj,card_fin]

lemma ticket_card (q : ℕ) (support : ∀ x ∈ t.core, x ∉ t.ends → w x = 0) :
    (tickets w q).card ≤ 4*p*(q+1) := by
  have sub : tickets w q ⊆ (t.ends ∪ t.tail) ×ˢ univ := by
    intro i hi
    have h := (mem_filter.mp hi).2
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    by_cases e : i.1 ∈ t.ends
    · exact mem_union_left _ e
    have outside : i.1 ∉ t.core := by
      intro hin
      rw [support i.1 hin e] at h
      omega
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,outside⟩)
  have size := card_le_card sub
  rw [card_product,card_fin] at size
  have aux := (card_union_le _ _).trans (Nat.add_le_add t.ends_card t.tail_card)
  exact size.trans (Nat.mul_le_mul_right _ (aux.trans (by omega)))

def targets (t : Tile b p m) (s : Spec C b) {q : ℕ} (i : Fin b × Fin (q+1)) :=
  t.half (decide (i.2.val ≠ 0)) ∩ s.opposite (s.color i.1)

lemma targets_core (s : Spec C b) (i : Fin b × Fin (q+1)) :
    t.targets s i ⊆ t.core :=
  fun _ h => t.zone_sub _ (t.half_sub _ (mem_inter.mp h).1)

lemma targets_other (s : Spec C b) (i : Fin b × Fin (q+1)) :
    ∀ y ∈ t.targets s i, s.color i.1 ≠ s.color y :=
  fun _ h => s.mem_opposite.mp (mem_inter.mp h).2

structure Filled (t : Tile b p m) (s : Spec C b) (w : Fin b → ℕ)
    (G H : SimpleGraph (Fin b)) (n q : ℕ) : Prop where
  sub : G ≤ H
  clean : Clean H (n+2)
  bip : Girth.TwoColors H s.color
  ctl : Controlled H q
  more : ∀ x, deg G x + w x ≤ deg H x
  upper : ∀ x, deg H x ≤ q+2+w x
  tail_eq : ∀ x ∈ t.tail, deg H x = deg G x + w x
  gate : ∀ x, 2 ≤ w x → ∀ c : Bool, ∃ y ∈ t.half c, H.Adj x y ∧ ¬ G.Adj x y
  extra : ∀ x ∈ t.tail, ∃ A : Finset (Fin b), w x ≤ A.card ∧ A ⊆ t.core ∧
    ∀ y ∈ A, H.Adj x y ∧ ¬ G.Adj x y

theorem fill (small : p ≤ q) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (big : 10000*p*q^n ≤ m) (clean : Clean G (n+2)) (bip : Girth.TwoColors G s.color)
    (degrees : ∀ x, deg G x ≤ q+1) (cap : ∀ x, w x ≤ q+1)
    (support : ∀ x ∈ t.core, x ∉ t.ends → w x = 0) :
    ∃ H, t.Filled s w G H n q := by
  have sum : 2*(tickets w q).card ≤ 16*(p*q) := by
    have aux := Nat.mul_le_mul_left (4*p) (by omega : q+1 ≤ 2*q)
    linarith only [aux,t.ticket_card q support]
  have total : 2*(tickets w q).card ≤ 100*q^2 := by
    have aux := Nat.mul_le_mul_right q small
    linarith only [sum,aux,Nat.zero_le (q*q)]
  have by_vertex (x) : load (tickets w q) Prod.fst x ≤ q+1 := by
    rw [ticket_load cap]
    exact cap x
  have enough : 2000*q^n + 2*(tickets w q).card < m/2 := by
    have a : q ≤ q^n := Nat.le_self_pow (by omega) _
    have au := Nat.mul_le_mul_left p a
    have min := Nat.mul_le_mul_right (q^n) t.pos
    have big' : 10000 * (p*q^n) ≤ m := by rwa [← Nat.mul_assoc]
    rw [one_mul] at min
    omega
  obtain ⟨H,ans⟩ := add_all (tickets w q) Prod.fst (t.targets s) hq hn clean bip degrees
    total by_vertex (fun i _ => enough.trans_le (t.half_room s _ _))
    (fun i _ => t.targets_other s i)
  refine ⟨H, ans.sub, ans.clean, ans.bip, ans.ctl hq total by_vertex, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← ticket_load cap]
    exact ans.lower _
  · intro x
    rw [← ticket_load cap]
    exact ans.upper _
  · intro x hx
    rw [← ticket_load cap]
    exact ans.exactAt x (fun i _ h =>
      (mem_sdiff.mp hx).2 (t.targets_core s i h))
  · intro x hx c
    let r : Fin (q+1) := if c then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have here : (x,r) ∈ tickets w q := by
      simp only [tickets,mem_filter,mem_univ,true_and]
      unfold r
      split <;> simp <;> omega
    obtain ⟨y,hy,e,absent⟩ := ans.hit (x,r) here
    have color : decide (r.val ≠ 0) = c := by cases c <;> simp [r]
    have inHalf : y ∈ t.half (decide (r.val ≠ 0)) := (mem_inter.mp hy).1
    exact ⟨y,color ▸ inHalf,e,absent⟩
  · intro x hx
    let A := nbr H x \ nbr G x
    have hit (y) (hy : y ∈ A) : H.Adj x y ∧ ¬G.Adj x y := by
      simpa [A] using hy
    refine ⟨A,?_,?_,hit⟩
    · have lo := ans.lower x
      rw [ticket_load cap] at lo
      have hi : deg H x ≤ A.card + deg G x := card_le_card_sdiff_add_card
      omega
    · intro y hy
      obtain ⟨i,_,e⟩ := ans.touch x y (hit y hy).1 (hit y hy).2
      exact t.targets_core s i (e.resolve_left
        (fun h => (mem_sdiff.mp hx).2 (t.targets_core s i h)))

end LargeTransversals.Piece.Tile

end
