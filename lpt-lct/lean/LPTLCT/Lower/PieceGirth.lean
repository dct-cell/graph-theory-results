module

public import LPTLCT.Lower.PieceMatchings
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

section

/-!
# A highly connected alternating graph with a separated pair of ends

The construction simultaneously handles the two versions of the piece.
In the high minimum degree version, the gates at the ends of each subpath
allow one deletion per subpath. In the bounded degree version we omit
the gates and use one more subpath than the allowed number of deletions.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical Sym2

variable {C : Type*} {b m p q n : ℕ} {s : Spec C b} {G H K : SimpleGraph (Fin b)}
    {x y : Fin b} {rich : Bool}

/-- Keep the open path and all edges added to the seed. -/
def trimmed (G H : SimpleGraph (Fin b)) : SimpleGraph (Fin b) where
  Adj x y := (rail b).Adj x y ∨ (H.Adj x y ∧ ¬G.Adj x y)
  symm := by
    constructor
    rintro x y (e | ⟨e,n⟩)
    · exact .inl e.symm
    · exact .inr ⟨e.symm,fun f => n f.symm⟩
  loopless := by
    constructor
    rintro x (h|h)
    · exact h.ne rfl
    · exact h.1.ne rfl

lemma trim_sub (railH : rail b ≤ H) : trimmed G H ≤ H :=
  fun _ _ h => h.elim (fun e => railH e) And.left

lemma trim_deg (base : rail b ≤ G) (sub : G ≤ H) (x : Fin b) :
    deg (trimmed G H) x + deg G x = deg (rail b) x + deg H x := by
  have eq : nbr (trimmed G H) x = nbr (rail b) x ∪ (nbr H x \ nbr G x) := by
    ext v
    simp only [mem_nbr,mem_union,mem_sdiff]
    rfl
  have dis : Disjoint (nbr (rail b) x) (nbr H x \ nbr G x) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    exact (mem_sdiff.mp h).2 (mem_nbr.mpr (base (mem_nbr.mp hv)))
  have nested : nbr G x ⊆ nbr H x := fun _ h => mem_nbr.mpr (sub (mem_nbr.mp h))
  unfold deg
  rw [eq,card_union_of_disjoint dis,card_sdiff_of_subset nested]
  have := card_le_card nested
  omega

lemma trim_far (start : Seed s G n) (hb : 4 ≤ b) (sub : G ≤ H)
    (ok : Clean H (n+2)) (ev : b%2=0) (a : x.val = 0) (z : y.val+1=b) :
    Apart (trimmed G H) (n+1) x y := by
  have e : G.Adj x y := start.closure ev _ _ a z
  have none : ¬ (trimmed G H).Adj x y := by
    rintro ((h|h)|⟨_,no⟩)
    · omega
    · omega
    · exact no e
  have omitEdge : trimmed G H ≤ eraseEdge H x y := by
    intro u v huv
    refine ⟨trim_sub (start.sub.trans sub) huv,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact none huv
    · exact none huv.symm
  intro w
  simpa using (ok.after_erase (sub e)) (w.mapLe omitEdge)

/-- Structural guarantees after the protected closing edge has been removed. -/
structure Body (s : Spec C b) (H : SimpleGraph (Fin b)) (p q n : ℕ) (rich : Bool) : Prop where
  chain : rail b ≤ H
  clean : Clean H (n+2)
  bip : Girth.TwoColors H s.color
  ctl : Controlled H q
  connected : ∀ S : Finset (Fin b), S.card < (if rich then p+1 else p) →
    (Connectivity.rest H S).Connected
  ends : b%2 = 0 → ∀ x y : Fin b, x.val = 0 → y.val+1 = b → Apart H (n+1) x y
  lower : rich = true → HasDegree H (q+1)
  upper : rich = false → ∀ x, deg H x ≤ q+2

namespace Tile

variable (t : Tile b p m)

def quota (q : ℕ) (rich : Bool) (x : Fin b) :=
  if x ∈ t.core then
    (if rich = true ∧ x ∈ t.ends then 2 else 0)
  else if rich then q+1 else q

lemma quota_cap (hq : 2 ≤ q) (x : Fin b) : t.quota q rich x ≤ q+1 := by
  unfold quota
  split_ifs <;> omega

lemma quota_zero (q : ℕ) (rich : Bool) :
    ∀ x ∈ t.core, x ∉ t.ends → t.quota q rich x = 0 := by
  intro x hx absent
  simp [quota,hx,absent]

variable {t}

lemma access (small : p ≤ q)
    (lay : t.Layers s G H n q)
    (fill : t.Filled s (t.quota q rich) H K n q) :
    t.Access (trimmed G K) (if rich then p+1 else p) := by
  refine ⟨fun _ _ e => .inl e,?_,?_,?_⟩
  · intro i j ne x hx
    obtain ⟨y,hy,e,fresh⟩ := lay.cross i j ne x hx
    exact ⟨y,hy,.inr ⟨fill.sub e,fresh⟩⟩
  · intro sufficient x hx c
    have mode : rich = true := by cases rich <;> simp_all
    have req : 2 ≤ t.quota q rich x := by simp [quota,t.ends_sub hx,mode,hx]
    obtain ⟨y,hy,e,fresh⟩ := fill.gate x req c
    exact ⟨y,hy,.inr ⟨e,fun old => fresh (lay.sub old)⟩⟩
  · intro x hx
    obtain ⟨A,lo,sub,adj⟩ := fill.extra x hx
    have outside : x ∉ t.core := (mem_sdiff.mp hx).2
    have lim : (if rich then p+1 else p) ≤ t.quota q rich x := by
      simp only [quota,ite_eq_right outside]
      split <;> omega
    refine ⟨A,lim.trans lo,sub,?_⟩
    intro y hy
    exact .inr ⟨(adj y hy).1,fun old => (adj y hy).2 (lay.sub old)⟩

lemma rich_degree (hb : 4 ≤ b) (hq : 2 ≤ q) (start : Seed s G n)
    (lay : t.Layers s G H n q)
    (fill : t.Filled s (t.quota q true) H K n q) :
    HasDegree (trimmed G K) (q+1) := by
  intro x
  refine ⟨nbr (trimmed G K) x,?_,fun _ h => mem_nbr.mp h⟩
  change q+1 ≤ deg (trimmed G K) x
  have one := rail_one (by omega) x
  have orig := trim_deg start.sub (lay.sub.trans fill.sub) x
  have inc := fill.more x
  rw [lay.degree] at inc
  by_cases e : x ∈ t.core
  · by_cases node : x ∈ t.ends
    · simp [quota,e,node] at inc
      omega
    · have internal : 0 < x.val ∧ x.val+1 < b := by
        have := mt (t.end_of_core e) node
        omega
      have := rail_two x internal.1 internal.2
      simp [quota,e,node] at inc
      omega
  · simp [quota,e] at inc
    omega

lemma bounded_degree (start : Seed s G n) (lay : t.Layers s G H n q)
    (fill : t.Filled s (t.quota q false) H K n q) :
    ∀ x, deg (trimmed G K) x ≤ q+2 := by
  intro x
  have le := deg_mono (trim_sub (G:=G) (start.sub.trans (lay.sub.trans fill.sub))) x
  by_cases e : x ∈ t.core
  · have := fill.upper x
    simp [quota,e] at this
    omega
  · have eq := fill.tail_eq x (mem_sdiff.mpr ⟨mem_univ _,e⟩)
    rw [lay.degree] at eq
    simp [quota,e] at eq
    have := start.cap x
    omega

end Tile

lemma tile_size (hp : 1 ≤ p) (hq : 2 ≤ q) (hn : 1 ≤ n)
    (size : 20000*p^2*q^n ≤ b) :
    ∃ m, Nonempty (Tile b p m) ∧ 10000*p*q^n ≤ m ∧ n+2 ≤ b ∧ p+1 ≤ b := by
  let m := b/(2*p)
  have a : 0 < 2*p := by omega
  have big : 10000*p*q^n ≤ m := by
    apply (Nat.le_div_iff_mul_le a).mpr
    linarith only [size]
  have fit : 2*m*p ≤ b := by
    have := Nat.mul_div_le b (2*p)
    unfold m
    linarith only [this]
  have rem : b < 2*m*p + 2*p := by
    have := Nat.lt_mul_div_succ b a
    unfold m
    linarith only [this]
  have lower : q^n ≤ p*q^n := by simpa only [one_mul] using Nat.mul_le_mul_right (q^n) hp
  have bound : n < q^n := (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_left hq n)
  have lowp : p ≤ p*q^n := by simpa using Nat.mul_le_mul_left p (show 1 ≤ q^n by omega)
  have half : 2*m ≤ b :=
    (by simpa only [mul_one] using Nat.mul_le_mul_left (2*m) hp : 2*m ≤ 2*m*p).trans fit
  rw [Nat.mul_assoc] at big
  exact ⟨m,⟨hp,by omega,fit,rem⟩,by rwa [Nat.mul_assoc],by omega,by omega⟩

theorem build_body (s : Spec C b) (rich : Bool) (hp : 1 ≤ p) (small : p ≤ q)
    (hq : 2 ≤ q) (hn : 1 ≤ n) (size : 20000*p^2*q^n ≤ b) :
    ∃ H, Body s H p q n rich := by
  obtain ⟨m,⟨t⟩,big,width,many⟩ := tile_size hp hq hn size
  have long : 8000*q^n < m := by
    have := Nat.mul_le_mul_right (q^n) hp
    have : 0 < q^n := by positivity
    rw [Nat.mul_assoc] at big
    omega
  have hb : 4 ≤ b := by have := t.base_fit; have := t.width; omega
  obtain ⟨G,start⟩ := seed s hb width
  obtain ⟨H,lay⟩ := t.install small hq hn long start
  obtain ⟨K,fill⟩ := t.fill small hq hn big lay.clean lay.bip lay.cap
    (t.quota_cap (rich:=rich) hq) (t.quota_zero _ _)
  have sub := lay.sub.trans fill.sub
  have incl : trimmed G K ≤ K := trim_sub (start.sub.trans sub)
  have access := Tile.access small lay fill
  refine ⟨trimmed G K,access.chain,fill.clean.of_le incl,
    fun _ _ e => fill.bip _ _ (incl e),fill.ctl.mono incl,
    access.connected (by split <;> omega) (by split <;> omega),?_,?_,?_⟩
  · exact fun ev _ _ a z => trim_far start hb sub fill.clean ev a z
  · rintro rfl
    exact Tile.rich_degree hb hq start lay fill
  · rintro rfl
    exact Tile.bounded_degree start lay fill

end LargeTransversals.Piece

end

section

/-!
# Placing all contacts

The centers are added last. We keep *every* two different incidences
at interior distance at least h − 3. Balls of radius h − 4 suffice, so
this stronger separation still costs only order r(d − 1)^(h − 3).
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph
open scoped Classical

variable {C : Type*} {b a p q : ℕ} {s : Spec C b} {G : SimpleGraph (Fin b)}
  {U : C → Finset (Fin b)}

/-- The first disjunct means that both descriptions denote the same incidence. -/
def Spaced (G : SimpleGraph (Fin b)) (n : ℕ) (U : C → Finset (Fin b)) : Prop :=
  ∀ x i, i ∈ U x → ∀ y j, j ∈ U y → (x=y ∧ i=j) ∨ Apart G n i j

structure Partial (s : Spec C b) (G : SimpleGraph (Fin b)) (q a : ℕ)
    (U : C → Finset (Fin b)) : Prop where
  keep : ∀ x, s.reserved x ⊆ U x
  size : ∀ x, (U x).card ≤ s.demand (q+1) x
  color : ∀ x i, i ∈ U x → s.shade x ≠ s.color i
  apart : Spaced G (a+1) U

lemma reserved_partial (spec : s.Valid) (body : Body s G p q (a+1) true) :
    Partial s G q a s.reserved := by
  refine ⟨fun _ => le_rfl,fun x => (s.reserved_card spec x).trans
    (s.demand_bounds (Nat.succ_pos q) x).1,
    fun x _ h => s.mem_opposite.mp (s.reserved_sub spec x h),?_⟩
  intro x i hi y j hj
  have ev : b%2=0 := by
    by_contra e
    obtain ⟨h,f⟩ := spec.padding e
    simp [h,f] at hi
  rcases s.mem_reserved.mp hi with ⟨e,a'⟩|⟨e,a'⟩ <;>
    rcases s.mem_reserved.mp hj with ⟨f,b'⟩|⟨f,b'⟩
  · exact .inl ⟨Option.some.inj (e.symm.trans f),Fin.ext (by omega)⟩
  · exact .inr (fun w => (Nat.le_succ _).trans (body.ends ev i j a' b' w))
  · exact .inr (fun w => (Nat.le_succ _).trans ((body.ends ev j i b' a').symm w))
  · exact .inl ⟨Option.some.inj (e.symm.trans f),Fin.ext (by omega)⟩

variable [Fintype C]

lemma Partial.next (part : Partial s G q a U) (hq : 2 ≤ q) (ctl : Controlled G q)
    (fit : Fintype.card C * (q+1) * (2000*q^a) < b/2) (x : C) :
    ∃ z : Fin b, s.shade x ≠ s.color z ∧
      ∀ y, ∀ i ∈ U y, Apart G (a+1) z i := by
  let used := univ.biUnion U
  have count : used.card ≤ Fintype.card C * (q+1) := by
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ _ fun y _ =>
      (part.size y).trans (s.demand_bounds (Nat.succ_pos q) y).2
  let S := used.biUnion fun i => ball G i a
  have aux : S.card ≤ used.card * (2000*q^a) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => ctl.ball hq i a)
  have few : S.card < (s.opposite (s.shade x)).card :=
    (aux.trans (Nat.mul_le_mul_right _ count)).trans_lt (fit.trans_le (s.opposite_card _))
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨z,s.mem_opposite.mp hz,?_⟩
  intro y i hi
  have inside : i ∈ used := mem_biUnion.mpr ⟨y,mem_univ _,hi⟩
  exact (away_of_notMem (x:=i) (y:=z) (n:=a)
    (fun h => out (mem_biUnion.mpr ⟨i,inside,h⟩))).symm

lemma Partial.grow (part : Partial s G q a U) (hq : 2 ≤ q) (ctl : Controlled G q)
    (fit : Fintype.card C * (q+1) * (2000*q^a) < b/2) (x : C)
    (need : (U x).card < s.demand (q+1) x) :
    ∃ W, Partial s G q a W ∧ (∑ y, (U y).card) < ∑ y, (W y).card := by
  obtain ⟨z,hz,far⟩ := part.next hq ctl fit x
  let W : C → Finset (Fin b) := fun y => if y=x then insert z (U y) else U y
  have sub (y) : U y ⊆ W y := by
    unfold W
    split
    · exact subset_insert _ _
    · exact le_rfl
  have which {y i} (h : i ∈ W y) : i ∈ U y ∨ (y=x ∧ i=z) := by
    unfold W at h
    split at h
    · rw [mem_insert] at h
      tauto
    · exact .inl h
  refine ⟨W,⟨fun y => (part.keep y).trans (sub y),?_,?_,?_⟩,?_⟩
  · intro y
    unfold W
    split
    · subst y
      exact (card_insert_le _ _).trans need
    · exact part.size _
  · intro y i hi
    rcases which hi with h | ⟨rfl,rfl⟩
    · exact part.color _ _ h
    · exact hz
  · intro y i hi v j hj
    rcases which hi with h | ⟨rfl,rfl⟩ <;> rcases which hj with k | ⟨rfl,rfl⟩
    · exact part.apart _ _ h _ _ k
    · exact .inr (far _ _ h).symm
    · exact .inr (far _ _ k)
    · exact .inl ⟨rfl,rfl⟩
  · apply sum_lt_sum (fun y _ => card_le_card (sub y))
    refine ⟨x,mem_univ _,?_⟩
    have old : z ∉ U x := fun h => (far x z h).ne (Nat.succ_pos _) rfl
    simp [W,card_insert_of_notMem old]

theorem contacts (spec : s.Valid) (body : Body s G p q (a+1) true) (hq : 2 ≤ q)
    (fit : Fintype.card C * (q+1) * (2000*q^a) < b/2) :
    ∃ U, Partial s G q a U ∧ ∀ x, (U x).card = s.demand (q+1) x := by
  let pool : Finset (C → Finset (Fin b)) := univ.filter (Partial s G q a)
  have live : pool.Nonempty := ⟨s.reserved,mem_filter.mpr
    ⟨mem_univ _,reserved_partial spec body⟩⟩
  obtain ⟨U,hU,best⟩ := exists_max_image pool (fun V => ∑ y, (V y).card) live
  have part : Partial s G q a U := (mem_filter.mp hU).2
  refine ⟨U,part,fun x => (part.size x).antisymm (le_of_not_gt ?_)⟩
  intro need
  obtain ⟨W,hW,more⟩ := part.grow hq body.ctl fit x need
  exact more.not_ge (best W (mem_filter.mpr ⟨mem_univ _,hW⟩))

end LargeTransversals.Piece

end

section

/-!
# Girth of a piece with its centers

A closed trail that uses an incidence can be rotated to start at a center.
Between its first two center visits the two contact vertices are distinct
and far apart. Only the final parity step uses evenness of the target girth.
-/

namespace LargeTransversals.Piece

open Finset SimpleGraph SimpleGraph.Walk
open scoped Sym2

variable {C : Type*} {b a q : ℕ} {s : Spec C b} {G : SimpleGraph (Fin b)}
    {U : C → Finset (Fin b)} {x y : C} {u v : Fin b ⊕ C} {i : Fin b}

/-- A walk starting inside either stays inside or has a first incidence. -/
lemma first_contact (w : (attach G U).Walk u v) (e : u = .inl i) :
    (∃ j, v = .inl j ∧ ∃ p : G.Walk i j, p.length = w.length ∧
      p.edges.map (Sym2.map (Sum.inl : Fin b → Fin b ⊕ C)) = w.edges) ∨
    (∃ j z, j ∈ U z ∧ s(Sum.inl j, Sum.inr z) ∈ w.edges ∧
      ∃ p : G.Walk i j, p.length+1 ≤ w.length) := by
  induction w generalizing i with
  | nil => exact .inl ⟨i,e,.nil,rfl,rfl⟩
  | @cons u k v h w ih =>
    subst u
    cases k with
    | inr z =>
      exact .inr ⟨i,z,h,by simp,.nil,by simp⟩
    | inl k =>
      have adj : G.Adj i k := h
      rcases ih (i:=k) rfl with ⟨j,hj,p,le,eq⟩ | ⟨j,z,hj,mem,p,hp⟩
      · refine .inl ⟨j,hj,.cons adj p,by simp [le],?_⟩
        rw [edges_cons,edges_cons,List.map_cons,eq]
        rfl
      · refine .inr ⟨j,z,hj,by simp [mem],.cons adj p,?_⟩
        rw [length_cons,length_cons]
        omega

theorem Spaced.between (sp : Spaced G (a+1) U)
    (w : (attach G U).Walk (.inr x) (.inr y)) (nd : w.edges.Nodup)
    (pos : 0 < w.length) : a+3 ≤ w.length := by
  cases w with
  | nil => simp at pos
  | @cons _ i _ adj w =>
    cases i with
    | inr => exact False.elim adj
    | inl i =>
      rw [edges_cons,List.nodup_cons] at nd
      rcases first_contact w rfl with ⟨_,contra,_⟩ | ⟨j,z,hj,mem,p,hp⟩
      · contradiction
      have hit : i ∈ U x := adj
      rcases sp x i hit z j hj with ⟨rfl,rfl⟩ | far
      · exact False.elim (nd.1 (by rw [Sym2.eq_swap]; exact mem))
      have := far p
      rw [length_cons]
      omega

lemma Spaced.attached (sp : Spaced G (a+1) U) (ok : Clean G (a+3)) :
    Clean (attach G U) (a+3) := by
  rintro (i|x) w nd pos
  · rcases first_contact w rfl with ⟨j,eq,p,len,edges⟩ | ⟨j,z,_,mem,_⟩
    · have same : i = j := Sum.inl.inj eq
      subst j
      rw [← edges] at nd
      rw [← len] at pos ⊢
      exact ok _ p (List.Nodup.of_map _ nd) pos
    · have hz : Sum.inr z ∈ w.support := w.snd_mem_support_of_mem_edges mem
      obtain ⟨l,r,rfl⟩ := mem_support_iff_exists_append.mp hz
      rw [edges_append,List.nodup_append_comm] at nd
      rw [length_append] at pos ⊢
      have h := sp.between (r.append l) (by rwa [edges_append])
        (by rw [length_append]; omega)
      rw [length_append] at h
      omega
  · exact sp.between w nd pos

lemma Partial.bip (a' : Partial s G q a U) (bip : Girth.TwoColors G s.color) :
    Girth.TwoColors (attach G U) (Sum.elim s.color s.shade) := by
  rintro (i|x) (j|y) h
  · exact bip i j h
  · exact (a'.color y i h).symm
  · exact a'.color x j h
  · exact False.elim h

lemma Partial.girth (part : Partial s G q a U) (ok : Clean G (a+3))
    (bip : Girth.TwoColors G s.color) (ev : (a+4)%2=0) :
    Girth.AtLeast (attach G U) (a+4) :=
  (Clean.of_bip (part.apart.attached ok) (part.bip bip) ev).girth

lemma Partial.separation (part : Partial s G q a U) (x y : C) (ne : x ≠ y)
    (w : (attach G U).Walk (.inr x) (.inr y)) (path : w.IsPath) : a+4 ≤ w.length+3 := by
  have pos : 0 < w.length := by
    cases w with
    | nil => contradiction
    | cons => simp
  have := part.apart.between w path.isTrail.edges_nodup pos
  omega

end LargeTransversals.Piece

end

section

/-! # Lemma 7.1. Girth and minimum degree in one piece -/

namespace LargeTransversals.Piece

open Finset

variable {C : Type*} [Fintype C] {b r d h q a : ℕ}

lemma contact_room (hr : 1 ≤ r) (hq : 2 ≤ q) (many : Fintype.card C ≤ 10*r+2)
    (size : 10^6*r^2*q^(a+1) ≤ b) :
    Fintype.card C * (q+1) * (2000*q^a) < b/2 := by
  have size' : 1000000 * (r*q^(a+1)) ≤ b := by
    have lo : r ≤ r^2 := Nat.le_self_pow (by decide) _
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans size
  have small : Fintype.card C * (q+1) * (2000*q^a) ≤ 48000 * (r*q^(a+1)) := by
    calc
      _ ≤ (12*r) * (2*q) * (2000*q^a) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by rw [pow_succ]; ring
  have pos : 0 < r*q^(a+1) := by positivity
  omega

theorem sparse_aux (s : Spec C b) (spec : s.Valid) (hr : 1 ≤ r)
    (hq : 2 ≤ q) (small : r ≤ q+1) (ev : (a+4)%2=0)
    (many : Fintype.card C ≤ 10*r+2) (size : 10^6*r^2*q^(a+1) ≤ b) :
    Nonempty (Result s r (q+1) (a+4)) := by
  let p := min r q
  have hp : 1 ≤ p := by unfold p; omega
  have fit : 20000*p^2*q^(a+1) ≤ b := by
    have le : p ≤ r := min_le_left _ _
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 20000 ≤ 10^6)
      (Nat.pow_le_pow_left le 2))).trans size
  obtain ⟨G,body⟩ := build_body s true hp (min_le_right _ _) hq (Nat.succ_pos a) fit
  obtain ⟨U,part,count⟩ := contacts spec body hq (contact_room hr hq many size)
  refine ⟨G,U,body.lower rfl,?_,?_,count,?_,?_,body.bip,part.color,
    part.girth body.clean body.bip ev,part.separation⟩
  · intro S few
    apply body.connected S
    simp only [ite_true]
    unfold p
    omega
  · exact fun _ _ edge => body.chain (.inl edge)
  · exact fun x hx i hi => part.keep x (s.mem_reserved.mpr (.inl ⟨hx,hi⟩))
  · exact fun x hx i hi => part.keep x (s.mem_reserved.mpr (.inr ⟨hx,hi⟩))

/-- One alternating piece and all its listed external incidences.
The numerical threshold and the exponent h − 3 are those of Section 7. -/
theorem sparse (s : Spec C b) (spec : s.Valid) (hr : 1 ≤ r)
    (hd : max 3 r ≤ d) (hh : 4 ≤ h) (ev : h%2 = 0)
    (many : Fintype.card C ≤ 10*r+2) (size : 10^6*r^2*(d-1)^(h-3) ≤ b) :
    Nonempty (Result s r d h) := by
  have h' : h-4+4 = h := by omega
  have d' : d-1+1 = d := by omega
  have aux := sparse_aux (a:=h-4) (q:=d-1) s spec hr (by omega) (by omega)
    (by rwa [h']) many (by rwa [show h-4+1 = h-3 from by omega])
  rwa [h',d'] at aux

end LargeTransversals.Piece

end

section

/-!
# Pasting pieces in rank order

There can be overlap in the edge cover. Assign edges of the initial
matching rank zero and choose any covering piece for each other edge.
A lower-rank incidence of a vertex in a given piece then certifies
that it is one of the external centers of that piece.
-/

namespace LargeTransversals.Piece

open SimpleGraph SimpleGraph.Walk
open scoped Sym2 Classical

variable {V J : Type*} {C : J → Type*} {b : J → ℕ}
    {s : ∀ j, Spec (C j) (b j)} {r d h : ℕ}

structure Paste (G bottom : SimpleGraph V) (P : ∀ j, Result (s j) r d h)
    (f : ∀ j, Fin (b j) ⊕ C j ↪ V) (rank : J → ℕ) : Prop where
  positive : ∀ j, 0 < rank j
  inj : Function.Injective rank
  matching : ∀ x y z, bottom.Adj x y → bottom.Adj x z → y = z
  cover : ∀ x y, G.Adj x y → bottom.Adj x y ∨ ∃ j, ((P j).graph.map (f j)).Adj x y
  base : ∀ j i y, ¬bottom.Adj (f j (.inl i)) y
  earlier : ∀ j i k, rank k < rank j → ∀ y, ¬((P k).graph.map (f k)).Adj (f j (.inl i)) y
  independent : ∀ j x y, ¬G.Adj (f j (.inr x)) (f j (.inr y))

namespace Paste

variable {G bottom : SimpleGraph V} {P : ∀ j, Result (s j) r d h}
    {f : ∀ j, Fin (b j) ⊕ C j ↪ V} {rank : J → ℕ}
    (a : Paste G bottom P f rank) {i : ℕ} {x y : V} {e : Sym2 V}

noncomputable def rankOf (_a : Paste G bottom P f rank) (e : Sym2 V) : ℕ :=
  if e ∈ bottom.edgeSet then 0 else
  if he : ∃ j, e ∈ ((P j).graph.map (f j)).edgeSet then rank (Classical.choose he) else 0

lemma classify (he : e ∈ G.edgeSet) :
    (a.rankOf e = 0 ∧ e ∈ bottom.edgeSet) ∨
      ∃ j, a.rankOf e = rank j ∧ e ∈ ((P j).graph.map (f j)).edgeSet := by
  by_cases h : e ∈ bottom.edgeSet
  · exact .inl ⟨by simp [rankOf,h],h⟩
  have found : ∃ j, e ∈ ((P j).graph.map (f j)).edgeSet := by
    induction e using Sym2.inductionOn with
    | _ u v => exact (a.cover u v he).resolve_left h
  exact .inr ⟨Classical.choose found,by simp [rankOf,h,found],Classical.choose_spec found⟩

lemma zero (he : e ∈ G.edgeSet) (eq : a.rankOf e = 0) : e ∈ bottom.edgeSet := by
  rcases a.classify he with ⟨_,h⟩ | ⟨j,ej,_⟩
  · exact h
  · have := a.positive j
    omega

lemma has_label (w : G.Walk x y) (pos : 0 < w.length)
    (mono : ∀ e ∈ w.edges, a.rankOf e = i) (nz : i ≠ 0) :
    ∃ j, rank j = i ∧ ∀ e ∈ w.edges, e ∈ ((P j).graph.map (f j)).edgeSet := by
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos
    (show 0 < w.edges.length by rwa [length_edges])
  have each (z) (hz : z ∈ w.edges) :
      ∃ j, rank j = i ∧ z ∈ ((P j).graph.map (f j)).edgeSet := by
    rcases a.classify (w.edges_subset_edgeSet hz) with ⟨eq,_⟩|⟨j,eq,h⟩
    · exact False.elim (nz ((mono z hz).symm.trans eq))
    · exact ⟨j,eq.symm.trans (mono z hz),h⟩
  obtain ⟨j,hj,_⟩ := each e he
  refine ⟨j,hj,?_⟩
  intro z hz
  obtain ⟨k,hk,h⟩ := each z hz
  rwa [a.inj (hj.trans hk.symm)]

lemma outside (j : J) (i : Fin (b j)) :
    ¬ Girth.exposed G a.rankOf (rank j) (f j (.inl i)) := by
  rintro ⟨e,he,lo,hm⟩
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hm
  rcases a.classify he with ⟨_,h⟩|⟨k,eq,h⟩
  · exact a.base j i y h
  · exact a.earlier j i k (eq ▸ lo) y h

lemma no_bottom_cycle (w : G.Walk x x) (cy : w.IsCycle)
    (mono : ∀ e ∈ w.edges, a.rankOf e = 0) : False := by
  have len := cy.1.three_le_length
  have nd := cy.1.1.edges_nodup
  cases w with
  | nil => simp at len
  | @cons _ v _ first tail =>
    cases tail with
    | nil => simp at len
    | @cons _ z _ second tail =>
      have e : bottom.Adj x v := a.zero first (mono s(x,v) (by simp))
      have g : bottom.Adj v z := a.zero second (mono s(v,z) (by simp))
      have eq := a.matching v x z e.symm g
      rw [edges_cons,edges_cons,List.nodup_cons] at nd
      exact nd.1 (List.mem_cons.mpr (.inl (by rw [← eq,Sym2.eq_swap])))

lemma local_girth (w : G.Walk x x) (cy : w.IsCycle)
    (mono : ∀ e ∈ w.edges, a.rankOf e = i) : h-2 < w.length := by
  by_cases nz : i = 0
  · subst i
    exact False.elim (a.no_bottom_cycle w cy mono)
  have pos := not_nil_iff_lt_length.mp cy.not_nil
  obtain ⟨j,_,inside⟩ := a.has_label w pos mono nz
  obtain ⟨u,_,p,len,cycle⟩ := lift_cycle w cy inside
  have := (P j).girth u p cycle
  omega

lemma separation (w : G.Walk x y) (path : w.IsPath) (pos : 0 < w.length)
    (mono : ∀ e ∈ w.edges, a.rankOf e = i)
    (first : Girth.exposed G a.rankOf i x) (last : Girth.exposed G a.rankOf i y) :
    h ≤ w.length + 3 ∧ ¬ G.Adj x y := by
  have nz : i ≠ 0 := by obtain ⟨_,_,lt,_⟩ := first; omega
  obtain ⟨j,hj,inside⟩ := a.has_label w pos mono nz
  subst i
  obtain ⟨u,v,hx,hy,p,len,simple⟩ := lift_path w path pos inside
  cases u with
  | inl k => exact False.elim (a.outside j k (hx.symm ▸ first))
  | inr z =>
    cases v with
    | inl k => exact False.elim (a.outside j k (hy.symm ▸ last))
    | inr t =>
      have ne : z ≠ t := by
        rintro rfl
        have := (isPath_iff_nil.mp simple).length_eq_zero
        omega
      exact ⟨len ▸ (P j).separation z t ne p simple,
        by rw [← hx,← hy]; exact a.independent _ _ _⟩

/-- The local proofs in each piece are enough for the ranked-edge
girth criterion in the core file. -/
noncomputable def pieces : Girth.Pieces G h where
  rank := a.rankOf
  localGirth := fun _ _ w cy => a.local_girth w cy
  separation := fun _ _ _ w path pos => a.separation w path pos

include a in
theorem girth {color : V → Bool} (proper : Girth.TwoColors G color) (even : h%2=0) :
    Girth.AtLeast G h := a.pieces.girth proper even

end Paste

end LargeTransversals.Piece

end

section

/-! # The route specified by the consecutive edges of a piece -/

namespace LargeTransversals.Piece

open SimpleGraph SimpleGraph.Walk

variable {C : Type*} {b r d h : ℕ} {s : Spec C b} {G : SimpleGraph (Fin b)}

theorem ordered_path (chain : ∀ i j : Fin b, i.val+1 = j.val → G.Adj i j)
    (x y : Fin b) (le : x.val ≤ y.val) :
    ∃ w : G.Walk x y, w.IsPath ∧ ∀ z, z ∈ w.support ↔ x.val ≤ z.val ∧ z.val ≤ y.val := by
  by_cases xy : x = y
  · subst y
    refine ⟨.nil,by simp,?_⟩
    intro z
    rw [support_nil,List.mem_singleton]
    omega
  let u : Fin b := ⟨x.val+1,by omega⟩
  have ux : x.val+1 = u.val := rfl
  obtain ⟨p,path,supp⟩ := ordered_path chain u y (by omega)
  refine ⟨.cons (chain _ _ ux) p,IsPath.mk' ?_,?_⟩
  · rw [support_cons,List.nodup_cons,supp]
    exact ⟨by omega,path.support_nodup⟩
  · intro z
    rw [support_cons,List.mem_cons,supp]
    omega
termination_by y.val - x.val

theorem ordered_hamilton (chain : ∀ i j : Fin b, i.val+1 = j.val → G.Adj i j)
    (x y : Fin b) (hx : x.val = 0) (hy : y.val + 1 = b) :
    ∃ w : G.Walk x y, w.IsHamiltonian := by
  obtain ⟨w,path,supp⟩ := ordered_path chain x y (by omega)
  exact ⟨w,path.isHamiltonian_of_mem (fun z => (supp z).mpr (by omega))⟩

theorem Result.hamiltonian (a : Result s r d h) (x y : Fin b)
    (hx : x.val = 0) (hy : y.val + 1 = b) :
    ∃ w : a.inner.Walk x y, w.IsHamiltonian :=
  ordered_hamilton a.chain x y hx hy

theorem Result.hamiltonian_route (a : Result s r d h) (hb : 1 ≤ b) :
    ∃ x y : Fin b, x.val = 0 ∧ y.val+1=b ∧ ∃ w : a.inner.Walk x y, w.IsHamiltonian := by
  let x : Fin b := ⟨0,hb⟩
  let y : Fin b := ⟨b-1,by omega⟩
  have eq : y.val+1=b := by change b-1+1=b; omega
  exact ⟨x,y,rfl,eq,a.hamiltonian x y rfl eq⟩

end LargeTransversals.Piece

end

section

/-!
# The bounded degree alternative in Section 8

Use the equal-subpath construction with p = q = r + 1, without
the supplementary endpoint edges. For odd order we build on one
more vertex, then remove the last vertex.
-/

namespace LargeTransversals.Piece

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {C : Type*} {b r g : ℕ} {s : Spec C b}

/-- A temporary last vertex can be charged to the deletion budget. -/
lemma suppress_connected (H : SimpleGraph (Fin (b+1)))
    (connected : ∀ T : Finset (Fin (b+1)), T.card < r+1 → (Connectivity.rest H T).Connected)
    (S : Finset (Fin b)) (small : S.card < r) :
    (Connectivity.rest (H.comap Fin.castSucc) S).Connected := by
  let T := insert (Fin.last b) (S.image Fin.castSucc)
  have bound : T.card < r+1 :=
    (card_insert_le _ _).trans_lt ((Nat.add_le_add_right card_image_le _).trans_lt
      (Nat.add_lt_add_right small _))
  have stay (v : Fin b) (hv : v ∉ S) : v.castSucc ∉ T := by
    simp [T,Fin.castSucc_ne_last,Fin.castSucc_injective b |>.eq_iff,hv]
  have back (v : {z // z ∉ T}) : ∃ x : {z // z ∉ S}, x.val.castSucc = v.val := by
    have ne : v.val ≠ Fin.last b := fun e => v.property (mem_insert.mpr (.inl e))
    have lt : v.val.val < b := by
      have := v.val.isLt
      have last : (Fin.last b).val = b := rfl
      omega
    let x : Fin b := ⟨v.val.val,lt⟩
    have eq : x.castSucc = v.val := Fin.ext rfl
    have free : x ∉ S := by
      intro h
      exact v.property (mem_insert.mpr (.inr (mem_image.mpr ⟨x,h,eq⟩)))
    exact ⟨⟨x,free⟩,eq⟩
  choose f hf using back
  have step : ∀ u v, (Connectivity.rest H T).Adj u v →
      (Connectivity.rest (H.comap Fin.castSucc) S).Reachable (f u) (f v) := by
    intro u v e
    have h : (Connectivity.rest (H.comap Fin.castSucc) S).Adj (f u) (f v) := by
      change H.Adj (f u).val.castSucc (f v).val.castSucc
      rw [hf,hf]
      exact e
    exact h.reachable
  let h := connected T bound
  obtain ⟨z⟩ := h.nonempty
  refine @Connected.mk _ _ ?_ ⟨f z⟩
  let extend : {x // x ∉ S} → {z // z ∉ T} := fun x => ⟨x.val.castSucc,stay _ x.property⟩
  have inverse (x) : f (extend x) = x :=
    Subtype.ext (Fin.castSucc_injective _ (hf (extend x)))
  intro x y
  have path := Connectivity.along f step (h.preconnected (extend x) (extend y))
  rwa [inverse,inverse] at path

lemma bounded_size (r g : ℕ) :
    20000*(r+1)^2*(r+1)^g ≤ (100*(r+1))^(g+6) := by
  have pow : 20000 ≤ 100^(g+6) :=
    (show 20000 ≤ (100:ℕ)^6 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_pow, Nat.mul_assoc, ← pow_add]
  exact Nat.mul_le_mul pow (Nat.pow_le_pow_right (by omega) (by omega))

lemma bounded_positive (size : (100*(r+1))^(g+6) ≤ b) : 1 ≤ b :=
  le_trans (Nat.one_le_pow _ _ (by omega)) size

/-- A graph of the required order before packaging the route as a walk. -/
structure BoundedData (s : Spec C b) (G : SimpleGraph (Fin b)) (r g : ℕ) : Prop where
  sub : G ≤ s.full
  chain : rail b ≤ G
  connected : ∀ S : Finset (Fin b), S.card < r → (Connectivity.rest G S).Connected
  girth : Girth.AtLeast G g
  degree : ∀ x, deg G x ≤ r+3
  far : ∀ x y : Fin b, x.val=0 → y.val+1=b → Apart G g x y

theorem bounded_data (s : Spec C b) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (size : (100*(r+1))^(g+6) ≤ b) :
    ∃ G, BoundedData s G r g := by
  have room := (bounded_size r g).trans size
  have ev : ∀ {a : ℕ} (s' : Spec C a),
      20000*(r+1)^2*(r+1)^g ≤ a → ∃ H, Body s' H (r+1) (r+1) g false :=
    fun s' fit => build_body s' false (Nat.succ_pos _) le_rfl (by omega) hg fit
  by_cases parity : b%2 = 0
  · obtain ⟨H,hH⟩ := ev s room
    refine ⟨H,fun _ _ e => hH.bip _ _ e,hH.chain,
      fun S hs => hH.connected S (by simp; omega),?_,hH.upper rfl,?_⟩
    · intro x w cw
      exact le_trans (by omega : g ≤ g+2) (hH.clean.girth x w cw)
    · intro x y a z w
      exact (Nat.le_succ g).trans (hH.ends parity x y a z w)
  let t : Spec C (b+1) := ⟨s.shade,s.first,s.single,none,none⟩
  obtain ⟨H,hH⟩ := ev t (room.trans (Nat.le_succ b))
  let f := Hom.comap (Fin.castSucc : Fin b → Fin (b+1)) H
  have hinj : Function.Injective f := Fin.castSucc_injective _
  refine ⟨H.comap Fin.castSucc,?_,?_,?_,?_,?_,?_⟩
  · exact fun x y e => hH.bip x.castSucc y.castSucc e
  · exact fun x y e => hH.chain (show (rail (b+1)).Adj x.castSucc y.castSucc from e)
  · exact suppress_connected H (fun T h => hH.connected T h)
  · intro x w hw
    have long := hH.clean.girth _ (w.map f) (hw.map hinj)
    rw [length_map] at long
    omega
  · intro x
    apply le_trans _ (hH.upper rfl x.castSucc)
    apply card_le_card_of_injOn Fin.castSucc _ (Fin.castSucc_injective b).injOn
    exact fun y h => mem_nbr.mpr (show (H.comap Fin.castSucc).Adj x y from
      (mem_nbr (G:=H.comap Fin.castSucc) (x:=x) (y:=y)).mp h)
  · intro x y a z w
    have edge : H.Adj (f y) (Fin.last b) :=
      hH.chain (.inl (show y.castSucc.val + 1 = (Fin.last b).val from z))
    have long := hH.ends (by omega) (f x) (Fin.last b) a rfl
      ((w.map f).append (.cons edge .nil))
    rw [length_append,length_map,length_cons,length_nil] at long
    omega

/-- Section 8. The maximum degree bound in fact improves to r + 3. -/
theorem bounded_for (s : Spec C b) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (size : (100*(r+1))^(g+6) ≤ b) :
    ∃ G : SimpleGraph (Fin b), G ≤ s.full ∧
      (∀ S : Finset (Fin b), S.card < r → (Connectivity.rest G S).Connected) ∧
      Girth.AtLeast G g ∧ G.maxDegree ≤ r+3 ∧
      ∃ x y : Fin b, x.val = 0 ∧ y.val+1=b ∧ Apart G g x y ∧
        ∃ w : G.Walk x y, w.IsHamiltonian := by
  obtain ⟨G,data⟩ := bounded_data s hr hg size
  have hb := bounded_positive size
  let x : Fin b := ⟨0,hb⟩
  let y : Fin b := ⟨b-1,by omega⟩
  have z : y.val+1 = b := by change b-1+1=b; omega
  refine ⟨G,data.sub,data.connected,data.girth,?_,x,y,rfl,z,data.far x y rfl z,
    ordered_hamilton (fun _ _ e => data.chain (.inl e)) x y rfl z⟩
  apply G.maxDegree_le_of_forall_degree_le
  intro v
  have eq : G.neighborFinset v = nbr G v := by ext; simp
  rw [← card_neighborFinset_eq_degree,eq]
  exact data.degree v

theorem bounded (r g b : ℕ) (hr : 1 ≤ r) (hg : 1 ≤ g)
    (size : (100*(r+1))^(g+6) ≤ b) :
    ∃ G : SimpleGraph (Fin b), (∃ c, Girth.TwoColors G c) ∧
      (∀ S : Finset (Fin b), S.card < r → (Connectivity.rest G S).Connected) ∧
      Girth.AtLeast G g ∧ G.maxDegree ≤ 2*r+2 ∧
      ∃ x y : Fin b, Apart G g x y ∧ ∃ w : G.Walk x y, w.IsHamiltonian := by
  let s : Spec Empty b := ⟨Empty.elim,true,Empty.elim,none,none⟩
  obtain ⟨G,sub,connected,girth,degree,x,y,_,_,far,path⟩ := bounded_for s hr hg size
  exact ⟨G,⟨s.color,fun _ _ e => sub e⟩,connected,girth,degree.trans (by omega),x,y,far,path⟩

end LargeTransversals.Piece

end
