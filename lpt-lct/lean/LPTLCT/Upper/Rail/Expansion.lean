module

public import LPTLCT.Upper.Rail.FramePaths

@[expose] public section

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Expanding an exposed piece of the Euler network -/

variable {n d L : ℕ} {p : Position n d → Position n d} {mask : ℕ → Prop}
    {X W : Finset (Block n)} {I : Type} [Fintype I]
    {C : (Port n → Prop) → Prop} {q : Itinerary I C mask X W}
    {c : Port n → Prop} {f : Position n d → Prop}

/-- Straight-through blocks have no matching position. -/
theorem Layout.straight (g : Layout p q) (off : ∀ a ∈ ports mask X, a.1 ∉ W)
    (hor : ∀ v ∈ X, Across mask g.F c f v) : Straight Prod.fst (ports mask X) q.live c := by
  rintro ⟨u,a⟩ hu ⟨v,b⟩ hv e zero
  change u = v at e
  subst v
  have hx : u ∈ X := (mem_ports.mp hu).1
  have tg : Target mask W u := Or.inr ⟨a,(mem_ports.mp hu).2⟩
  have empty : slots g.F u = ∅ := by
    apply card_eq_zero.mp
    rw [g.target u hx tg,zero,bit_neg (off _ hu)]
  have join := Pulse.through (hor u hx) empty
  cases a <;> cases b
  · rfl
  · exact join (mem_ports.mp hu).2 (mem_ports.mp hv).2
  · exact (join (mem_ports.mp hv).2 (mem_ports.mp hu).2).symm
  rfl

theorem Layout.tie (g : Layout p q) (off : ∀ a ∈ ports mask X, a.1 ∉ W)
    (view : C c) (vert : Matches p g.F f) (hor : ∀ v ∈ X, Across mask g.F c f v) :
    ∃ a : Prop, (∀ x ∈ ports mask X, c x ↔ a) ∧ ∀ e ∈ g.F, f e ↔ a := by
  have st := g.straight off hor
  have flat (v : Block n) (hv : v ∈ X) :
      gate mask (v,false) → gate mask (v,true) → (c (v,false) ↔ c (v,true)) :=
    fun l r => q.flat c view st (v,false) (mem_ports.mpr ⟨hv,l⟩)
      (v,true) (mem_ports.mpr ⟨hv,r⟩) rfl
  have col (e : Position n d) (he : e ∈ g.F) : shade g.F f e.1 ↔ f e :=
    let h := (g.closed e he).1
    (hor _ h).shade_slot (g.shape off _ h) (flat _ h) he
  have corr (a : Port n) (ha : a ∈ q.live) : c a ↔ shade g.F f a.1 := by
    obtain ⟨h₁,h₂⟩ := mem_ports.mp (q.sub ha)
    have pos : 0 < (slots g.F a.1).card := by
      rw [g.target _ h₁ (Or.inr ⟨a.2,h₂⟩)]
      exact Nat.add_pos_left (tally_pos (p := fun b => b.1 = a.1) ha rfl) _
    exact (hor _ h₁).port_shade (g.shape off _ h₁) (flat _ h₁) pos a.2 h₂
  obtain ⟨join,hit⟩ := g.reach (shade g.F f) fun e he =>
    (col e he).trans ((vert e he).trans (col _ (g.closed e he).2).symm)
  obtain ⟨a,hc,hi⟩ := q.collect c view st (shade g.F f) corr join
  refine ⟨a,hc,?_⟩
  intro e he
  obtain ⟨i,h⟩ := hit e he
  exact (col e he).symm.trans (h.trans (hi i))

/-- The local replacement imposes the same connectivity as collapsing
the entire exposed piece, for all colourings possible outside it. -/
structure Patch (p : Position n d → Position n d) (mask : ℕ → Prop)
    (X : Finset (Block n)) (C : (Port n → Prop) → Prop) where
  F : Finset (Position n d)
  closed : ∀ e ∈ F, e.1 ∈ X ∧ p e ∈ F
  shape : ∀ v ∈ X, LocalShape mask F v
  gain : X.card ≤ 4 * d^2 * F.card
  tie : ∀ c f, C c → Matches p F f → (∀ v ∈ X, Across mask F c f v) →
    ∃ a : Prop, (∀ x ∈ ports mask X, c x ↔ a) ∧ ∀ e ∈ F, f e ↔ a

/-- Numerical and geometric assumptions used in all pieces. -/
structure Conditions (p : Position n d → Position n d) (L t : ℕ) : Prop where
  invol : Function.Involutive p
  flip : ∀ x, (p x).1.1 ≠ x.1.1
  large : 128 ≤ t
  deg : t^4 ≤ d
  log : 0 < L
  size : 2*n ≤ 2^L
  time : 4 * (16*L)^2 * (2*(L+3)+2) ≤ t

theorem patch {t : ℕ} (h : Conditions p L t)
    (pieces : Pieces p L) (hx : X ∈ pieces.parts)
    (sparse : ∀ v : X, ((pieceGraph p X).neighborFinset v ∩ terminals mask X).card ≤ d / t^4)
    (active : (ports mask X).Nonempty) (sat : Saturated C) (par : Parity C (ports mask X)) :
    Nonempty (Patch p mask X C) := by
  classical
  let G := pieceGraph p X
  have ht := h.large
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (by omega) 4) h.deg
  have minG := pieces.minimum _ hx
  have maxG := pieces.maximum _ hx
  obtain ⟨Y,hy,dis,_,sz,sp⟩ := waypoints G hd (by omega : 2 ≤ t)
    (pieces.nonempty X hx).to_subtype minG maxG (terminals mask X) sparse
  let W := Y.image Subtype.val
  have cardW : W.card = Y.card := card_image_of_injective _ Subtype.val_injective
  have sub : W ⊆ X := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact u.property
  have off := off_waypoints dis
  obtain ⟨I,inst,⟨q⟩⟩ := plan sat par (cap_ports _ _) active (hy.image Subtype.val) off
  have small : Fintype.card X ≤ 2 ^ L := by
    apply le_trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    simpa [Block] using h.size
  have roads := LocalLemma.paths (I := I) G _ h.log h.large h.deg small h.time minG maxG
    (pieces.expansion _ hx) sp
  obtain ⟨g⟩ := layout _ h.invol h.flip dis q roads
  refine ⟨⟨g.F,g.closed,g.shape off,?_,fun _ _ => g.tie off⟩⟩
  rw [← Fintype.card_coe X]
  exact sz.trans (Nat.mul_le_mul_left _ (cardW.symm.trans_le (g.gain sub)))

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Colourings of a partially expanded circuit -/

variable {n d : ℕ} {p : Position n d → Position n d} {mask : ℕ → Prop}

/-- Open the next piece, keeping the colour equations of the expanded
blocks and the equalities at the unexpanded pieces. -/
structure View (p : Position n d → Position n d) (mask : ℕ → Prop)
    (edges : Finset (Port n × Port n)) (U : Finset (Block n))
    (F : Finset (Position n d)) (Z : Finset (Finset (Block n)))
    (c : Port n → Prop) (f : Position n d → Prop) : Prop where
  wires : Respects edges c
  crossing : Matches p F f
  across : ∀ v ∈ U, Across mask F c f v
  collapsed : ∀ X ∈ Z, Constant (ports mask X) c

variable {edges : Finset (Port n × Port n)} {U : Finset (Block n)}
    {F : Finset (Position n d)} {Z : Finset (Finset (Block n))}

/-- All port colourings which extend to some colouring of the used
matching positions. -/
def Outside (p : Position n d → Position n d) (mask : ℕ → Prop)
    (edges : Finset (Port n × Port n)) (U : Finset (Block n))
    (F : Finset (Position n d)) (Z : Finset (Finset (Block n))) (c : Port n → Prop) : Prop :=
  ∃ f, View p mask edges U F Z c f

/-- Extend a prescribed colouring by taking the union of those classes
which contain a port of the prescribed colour. -/
theorem outside_saturated : Saturated (Outside p mask edges U F Z) := by
  intro c inv
  let D := View p mask edges U F Z
  let f := fun e : Position n d => ∃ a, c a ∧
    ∀ x y, D x y → (x a ↔ y e)
  have pp (a b : Port n) (h : ∀ x y, D x y → (x a ↔ x b)) : c a ↔ c b :=
    inv a b (fun x hx => by obtain ⟨y,hy⟩ := hx; exact h x y hy)
  have pf (a : Port n) (e : Position n d)
      (h : ∀ x y, D x y → (x a ↔ y e)) : c a ↔ f e := by
    constructor
    · exact fun ha => ⟨a,ha,h⟩
    rintro ⟨b,hb,h'⟩
    exact (pp b a (fun x y hd => (h' x y hd).trans (h x y hd).symm)).mp hb
  have ff (e g : Position n d)
      (h : ∀ x y, D x y → (y e ↔ y g)) : f e ↔ f g := by
    constructor
    · rintro ⟨a,ha,h'⟩
      exact ⟨a,ha,fun x y hd => (h' x y hd).trans (h x y hd)⟩
    rintro ⟨a,ha,h'⟩
    exact ⟨a,ha,fun x y hd => (h' x y hd).trans (h x y hd).symm⟩
  refine ⟨f,fun e he => pp _ _ (fun _ _ h => h.wires e he),
    fun e he => ff _ _ (fun _ _ h => h.crossing e he),?_,?_⟩
  · intro v hv
    constructor
    · intro eq hl hr
      exact pp _ _ (fun _ _ h => (h.across _ hv).through eq hl hr)
    · intro hl hr i hi j hj
      exact ff _ _ (fun _ _ h => (h.across _ hv).middle hl hr i hi j hj)
    · intro hl i hi le
      exact pf _ _ (fun _ _ h => (h.across _ hv).left hl i hi le)
    intro hr i hi le
    exact pf _ _ (fun _ _ h => (h.across _ hv).right hr i hi le)
  intro X hX x hx y hy
  exact pp x y (fun _ _ h => h.collapsed X hX x hx y hy)

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Counts of ends in a partly expanded network -/

variable {n d : ℕ} {p : Position n d → Position n d} {mask : ℕ → Prop}
    {D : Finset (Finset (Block n))} {F : Finset (Position n d)}
    {c : Port n → Prop} {f : Position n d → Prop}

theorem even_sum {A : Type} {z : A → ℕ} (S : Finset A)
    (h : ∀ x ∈ S, z x % 2 = 0) : (∑ x ∈ S, z x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S fresh ih =>
    have a := h x (mem_insert_self _ _)
    have b := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [sum_insert fresh]
    omega

theorem Matches.even (m : Matches p F f) (invol : Function.Involutive p)
    (flip : ∀ x, (p x).1.1 ≠ x.1.1) (closed : ∀ e ∈ F, p e ∈ F) :
    count F f % 2 = 0 := by
  let Y := F.filter f
  let side := fun e : Position n d => e.1.1 = false
  have hit (e : Position n d) (he : e ∈ Y) : p e ∈ Y := by
    obtain ⟨h,e'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨closed e h,(m _ h).mp e'⟩
  have sw (e : Position n d) : side (p e) ↔ ¬ side e := by
    have := flip e
    unfold side
    cases a : (p e).1.1 <;> cases b : e.1.1 <;> simp_all
  have eq : (Y.filter side).card = (Y.filter fun e => ¬side e).card := by
    apply card_bij' (fun e _ => p e) (fun e _ => p e)
    · intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hit e he,fun h => (sw e).mp h hs⟩
    · intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨hit e he,(sw e).mpr hs⟩
    · exact fun e _ => invol e
    exact fun e _ => invol e
  have tot := card_filter_add_card_filter_not (s := Y) side
  rw [count_filter]
  change Y.card % 2 = 0
  omega

theorem ports_sum (mask : ℕ → Prop) (X : Finset (Block n)) (c : Port n → Prop) :
    count (ports mask X) c =
      ∑ v ∈ X, (bit (gate mask (v,false) ∧ c (v,false)) +
        bit (gate mask (v,true) ∧ c (v,true))) := by
  rw [count,← sum_fiberwise_of_maps_to (g := Prod.fst)
    (t := X) (fun a ha => (mem_ports.mp ha).1)]
  exact sum_congr rfl fun _ hv => ports_fiber mask hv c

theorem slots_sum {U : Finset (Block n)} (onU : ∀ e ∈ F, e.1 ∈ U)
    (f : Position n d → Prop) : count F f =
      ∑ v ∈ U, count (slots F v) (fun i => f (v,i)) := by
  rw [count,← sum_fiberwise_of_maps_to (g := Prod.fst) onU]
  exact sum_congr rfl fun v _ => slots_fiber F v f

/-- Sum the parity identity of each expanded block. Every used matching
edge appears twice, leaving an even number of coloured ports. -/
theorem expanded_even (dis : (D : Set (Finset (Block n))).PairwiseDisjoint id)
    (onD : ∀ e ∈ F, e.1 ∈ D.biUnion id) (inv : Function.Involutive p)
    (flip : ∀ x, (p x).1.1 ≠ x.1.1) (closed : ∀ e ∈ F, p e ∈ F)
    (shape : ∀ v ∈ D.biUnion id, LocalShape mask F v) (m : Matches p F f)
    (hor : ∀ v ∈ D.biUnion id, Across mask F c f v) :
    (∑ X ∈ D, count (ports mask X) c) % 2 = 0 := by
  have h : ((∑ X ∈ D, count (ports mask X) c) + count F f) % 2 = 0 := by
    simp_rw [ports_sum]
    erw [← sum_biUnion dis]
    rw [slots_sum onD,← sum_add_distrib]
    exact even_sum _ fun v hv => Pulse.parity (hor v hv) (shape v hv)
  have := m.even inv flip closed
  omega

theorem constant_even {A : Type} {S : Finset A} {z : A → Prop}
    (even : S.card % 2 = 0) (h : Constant S z) : count S z % 2 = 0 := by
  by_cases hit : ∃ a ∈ S, z a
  · obtain ⟨x,hx,hz⟩ := hit
    rw [count_filter, filter_true_of_mem (fun y hy => (h x hx y hy).mp hz)]
    exact even
  rw [tally_zero (fun x hx he => hit ⟨x,hx,he⟩)]

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Expanding all pieces

There is no need to construct an Euler tour at each stage. All that is
needed of the rest of the current network is parity at the piece to be
expanded and the option of testing one connected component at a time.
-/

variable {n d L J t : ℕ} {p : Position n d → Position n d} {q : Pieces p L}
    {D : Finset (Finset (Block n))} {X : Finset (Block n)} {R : Frame q J t}

/-- Partial expansion on the subfamily `D`. The pieces outside `D` are
still treated as single vertices. -/
structure Assembly (R : Frame q J t) (D : Finset (Finset (Block n))) where
  F : Finset (Position n d)
  inside : ∀ e ∈ F, e.1 ∈ D.biUnion id
  closed : ∀ e ∈ F, p e ∈ F
  shape : ∀ v ∈ D.biUnion id, LocalShape R.mask F v
  gain : ∑ X ∈ D, X.card ≤ 4 * d^2 * F.card
  join : ∀ c f, View p R.mask R.edges (D.biUnion id) F (R.parts \ D) c f →
    ∃ a : Prop, (∀ X ∈ R.parts, ∀ x ∈ ports R.mask X, c x ↔ a) ∧ ∀ e ∈ F, f e ↔ a

namespace Assembly

def unopened (R : Frame q J t) : Assembly R ∅ where
  F := ∅
  inside _ h := (notMem_empty _ h).elim
  closed _ h := (notMem_empty _ h).elim
  shape _ h := by simp at h
  gain := by simp
  join c _ h := by
    obtain ⟨a,hc⟩ := R.joined c h.wires (by simpa using h.collapsed)
    exact ⟨a,hc,by simp⟩

variable (a : Assembly R D)

/-- Possible exterior colourings when opening X. -/
def outside (X : Finset (Block n)) :=
  Outside p R.mask R.edges (D.biUnion id) a.F (R.parts \ insert X D)

theorem outside_parity (cond : Conditions p L t) (hd : D ⊆ R.parts)
    (hx : X ∈ R.parts) (fresh : X ∉ D) : Parity (a.outside X) (ports R.mask X) := by
  rintro c ⟨f,h⟩
  have dis : (D : Set (Finset (Block n))).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ ne => q.disj (R.sub (hd h₁)) (R.sub (hd h₂)) ne
  have done := expanded_even dis a.inside cond.invol cond.flip a.closed a.shape
    h.crossing h.across
  let w := fun T => count (ports R.mask T) c
  have rest : (∑ Y ∈ R.parts \ insert X D, w Y) % 2 = 0 := by
    apply even_sum
    intro Y hy
    exact constant_even (R.even Y (mem_sdiff.mp hy).1) (h.collapsed Y hy)
  have tot := R.parity c h.wires
  have add := sum_sdiff (insert_subset hx hd) (f := w)
  rw [sum_insert fresh] at add
  change (∑ Y ∈ D, w Y) % 2 = 0 at done
  change (∑ Y ∈ R.parts, w Y) % 2 = 0 at tot
  change w X % 2 = 0
  omega

theorem separate (hd : D ⊆ R.parts) (hx : X ∈ R.parts) (fresh : X ∉ D) :
    Disjoint (D.biUnion id) X := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨Y,hy,hyv⟩ := mem_biUnion.mp hv
  have ne : Y ≠ X := fun e => fresh (e ▸ hy)
  exact disjoint_left.mp (q.disj (R.sub (hd hy)) (R.sub hx) ne) hyv hv'

theorem add (hd : D ⊆ R.parts) (hx : X ∈ R.parts) (fresh : X ∉ D)
    (g : Patch p R.mask X (a.outside X)) : Nonempty (Assembly R (insert X D)) := by
  have dis := separate hd hx fresh
  have apart : Disjoint a.F g.F := disjoint_left.mpr (fun e ha hg =>
    disjoint_left.mp dis (a.inside e ha) (g.closed e hg).1)
  have old (v) (h : v ∈ D.biUnion id) : slots (a.F ∪ g.F) v = slots a.F v := by
    rw [slots_union,no_slots (F := g.F) (v := v) (fun e he eq =>
      disjoint_left.mp dis h (eq ▸ (g.closed e he).1)),union_empty]
  have new (v) (h : v ∈ X) : slots (a.F ∪ g.F) v = slots g.F v := by
    rw [slots_union,no_slots (F := a.F) (v := v) (fun e he eq =>
      disjoint_left.mp dis (a.inside _ he) (eq.symm ▸ h)),empty_union]
  refine ⟨⟨a.F ∪ g.F,?_,?_,?_,?_,?_⟩⟩
  · intro e he
    rw [biUnion_insert]
    rcases mem_union.mp he with h|h
    · exact mem_union_right _ (a.inside e h)
    exact mem_union_left _ (g.closed e h).1
  · intro e he
    rcases mem_union.mp he with h|h
    · exact mem_union_left _ (a.closed e h)
    exact mem_union_right _ (g.closed e h).2
  · intro v hv
    rw [biUnion_insert] at hv
    unfold LocalShape
    rcases mem_union.mp hv with h|h
    · rw [new v h]
      exact g.shape _ h
    rw [old v h]
    exact a.shape _ h
  · rw [sum_insert fresh,card_union_of_disjoint apart,Nat.mul_add,Nat.add_comm X.card]
    exact Nat.add_le_add a.gain g.gain
  intro c f h
  have hor := h.across
  rw [biUnion_insert] at hor
  have h₁ (v) (hv : v ∈ D.biUnion id) : Across R.mask a.F c f v := by
    have hh := hor v (mem_union_right _ hv)
    unfold Across at hh
    rw [old v hv] at hh
    exact hh
  have h₂ (v) (hv : v ∈ X) : Across R.mask g.F c f v := by
    have hh := hor v (mem_union_left _ hv)
    unfold Across at hh
    rw [new v hv] at hh
    exact hh
  have match₁ : Matches p a.F f := fun e he => h.crossing e (mem_union_left _ he)
  have match₂ : Matches p g.F f := fun e he => h.crossing e (mem_union_right _ he)
  have outside : a.outside X c := ⟨f,h.wires,match₁,h₁,h.collapsed⟩
  obtain ⟨b,hb,fg⟩ := g.tie c f outside match₂ h₂
  have same (Y) (hy : Y ∈ R.parts \ D) : Constant (ports R.mask Y) c := by
    by_cases eq : Y = X
    · subst Y
      exact fun x hx y hy => (hb x hx).trans (hb y hy).symm
    exact h.collapsed _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h =>
      (mem_insert.mp h).elim eq (mem_sdiff.mp hy).2⟩)
  obtain ⟨z,hz,fa⟩ := a.join c f ⟨h.wires,match₁,h₁,same⟩
  obtain ⟨u,hu⟩ := R.live _ hx
  have e := (hb u hu).symm.trans (hz X hx u hu)
  exact ⟨z,hz,fun x hx => (mem_union.mp hx).elim (fa x) (fun h => (fg x h).trans e)⟩

end Assembly

theorem expand (cond : Conditions p L t) (R : Frame q J t) (D : Finset (Finset (Block n)))
    (hd : D ⊆ R.parts) : Nonempty (Assembly R D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨Assembly.unopened R⟩
  | @insert X D fresh ih =>
    have hx := hd (mem_insert_self X D)
    have sub : D ⊆ R.parts := (subset_insert _ _).trans hd
    obtain ⟨a⟩ := ih sub
    obtain ⟨g⟩ := patch cond q (R.sub hx) (R.sparse X hx) (R.live X hx)
      outside_saturated (a.outside_parity cond sub hx fresh)
    exact a.add sub hx fresh g

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## A connected circuit described by active slots and cuts -/

variable {n d L J t : ℕ} {p : Position n d → Position n d}
    {q : Pieces p L} {R : Frame q J t}

/-- A circuit may use the temporary joining edge at the end of the
first rail, as recorded by the state of the initial cut. -/
structure Board (p : Position n d → Position n d) where
  F : Finset (Position n d)
  mask : ℕ → Prop
  wrap : mask 0 ↔ mask n
  closed : ∀ e ∈ F, p e ∈ F
  shape : ∀ v, LocalShape mask F v
  join : ∀ u : ℕ → Prop, (u 0 ↔ u n) → (∀ i, i ≤ n → u i → mask i) →
    ∀ f, Matches p F f →
    (∀ v, Across mask F (fun a => u (cut a)) f v) → Constant F f

theorem blank (l r : Prop) (e : l ↔ r) : Profile l r (∅ : Finset (Fin d)) := by
  constructor
  · simp
  rw [propext e,card_empty]
  omega

namespace Assembly

variable (a : Assembly R R.parts)

theorem skip_slots (v : Block n) (outside : v ∉ R.parts.biUnion id) :
    slots a.F v = ∅ :=
  no_slots fun e he eq => outside (eq ▸ a.inside e he)

theorem skip_gate (R : Frame q J t) (v : Block n) (outside : v ∉ R.parts.biUnion id) :
    gate R.mask (v,false) ↔ gate R.mask (v,true) := by
  rcases v with ⟨s,i⟩
  cases s
  · have h := R.skip i (fun X hx h => outside (mem_biUnion.mpr ⟨X,hx,h⟩))
    simpa [gate,cut] using h
  simp [gate]

def complete : Board p where
  F := a.F
  mask := R.mask
  wrap := R.wrap
  closed := a.closed
  shape v := by
    by_cases hv : v ∈ R.parts.biUnion id
    · exact a.shape _ hv
    unfold LocalShape
    rw [a.skip_slots v hv]
    exact blank _ _ (skip_gate R v hv)
  join u wrap ok f matchers hor := by
    have step (i : Fin n) (hi : ∀ X ∈ R.parts, (false,i) ∉ X) :
        u i.val ↔ u (i.val+1) := by
      by_cases on : R.mask i.val
      · have out : (false,i) ∉ R.parts.biUnion id := by
          intro h
          obtain ⟨X,hx,h⟩ := mem_biUnion.mp h
          exact hi X hx h
        have eq := Pulse.through (hor (false,i)) (a.skip_slots _ out)
          (by simp [gate,cut,on]) (by simp [gate,cut,(R.skip i hi).mp on])
        simpa [cut] using eq
      have l : ¬ u i.val := fun h => on (ok _ i.isLt.le h)
      have r : ¬ u (i.val+1) := fun h => on ((R.skip _ hi).mpr (ok _ i.isLt h))
      simp [l,r]
    obtain ⟨b,_,hf⟩ := a.join (fun x => u (cut x)) f
      ⟨R.follow u wrap step,matchers,fun v _ => hor v,by simp⟩
    exact fun x hx y hy => (hf _ hx).trans (hf _ hy).symm

theorem complete_gain (hd : d = t^(2*J)) :
    n*d ≤ 128*t^(14*J)*a.complete.F.card := by
  have bound := R.large.trans (Nat.mul_le_mul_left _ a.gain)
  change n*d ≤ 128*t^(14*J)*a.F.card
  calc
    _ ≤ 32*t^(8*J)*(4*d^2*a.F.card)*d := Nat.mul_le_mul_right d bound
    _ = _ := by
      generalize a.F.card = z
      rw [hd,show 14*J = 8*J+2*J*2+2*J by omega,pow_add,pow_add,pow_mul t (2*J)]
      ring

end Assembly

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Reading positions in their physical order -/

variable {n d : ℕ} {F : Finset (Position n d)} {s : Bool} {v : Block n}
    {i j : Fin d} {e : Position n d}

/-- Ordinal of a position on its own rail. -/
def index (e : Position n d) : ℕ := e.1.2.val*d + e.2.val

def rail (F : Finset (Position n d)) (s : Bool) : Finset (Position n d) :=
  F.filter fun a => a.1.1 = s

def initial (F : Finset (Position n d)) (s : Bool) (k : ℕ) :=
  before (rail F s) index (k*d)

theorem index_lt_mul (e : Position n d) (k : ℕ) :
    index e < k*d ↔ e.1.2.val < k := by
  unfold index
  constructor
  · intro h
    by_contra! le
    have := Nat.mul_le_mul_right d le
    omega
  intro lt
  have h := Nat.mul_le_mul_right d (show e.1.2.val+1 ≤ k from lt)
  rw [Nat.succ_mul] at h
  exact (Nat.add_lt_add_left e.2.isLt _).trans_le h

theorem index_lt (e : Position n d) : index e < n*d :=
  (index_lt_mul _ _).mpr e.1.2.isLt

theorem index_inj {x y : Position n d} (s : x.1.1 = y.1.1)
    (eq : index x = index y) : x = y := by
  have ord : x.1.2 = y.1.2 := by
    rcases lt_trichotomy x.1.2 y.1.2 with h|h|h
    · have t := (index_lt_mul x _).mpr h
      rw [eq] at t
      exact (lt_irrefl _ ((index_lt_mul _ _).mp t)).elim
    · exact h
    have t := (index_lt_mul y _).mpr h
    rw [← eq] at t
    exact (lt_irrefl _ ((index_lt_mul _ _).mp t)).elim
  unfold index at eq
  rw [ord] at eq
  exact Prod.ext (Prod.ext s ord) (Fin.ext (Nat.add_left_cancel eq))

@[simp] theorem mem_rail : e ∈ rail F s ↔ e ∈ F ∧ e.1.1 = s := mem_filter

@[simp] theorem mem_initial {k : ℕ} :
    e ∈ initial F s k ↔ e ∈ F ∧ e.1.1 = s ∧ e.1.2.val < k := by
  simp [initial,index_lt_mul,and_assoc]

@[simp] theorem initial_zero (F : Finset (Position n d)) (s : Bool) :
    initial F s 0 = ∅ := by ext; simp

@[simp] theorem initial_end (F : Finset (Position n d)) (s : Bool) :
    initial F s n = rail F s := before_all _ _ _ fun e _ => index_lt e

theorem initial_step (F : Finset (Position n d)) (v : Block n) :
    initial F v.1 (v.2.val+1) = initial F v.1 v.2.val ∪ F.filter (fun a => a.1 = v) := by
  ext ⟨⟨s,k⟩,i⟩
  rcases v with ⟨t,j⟩
  simp only [mem_initial,mem_union,mem_filter,Prod.mk.injEq]
  by_cases e : k = j
  · subst k
    simp
  have ne : k.val ≠ j.val := fun h => e (Fin.ext h)
  have eq : k.val < j.val+1 ↔ k.val < j.val := by omega
  simp [eq,e]

theorem initial_disjoint (F : Finset (Position n d)) (v : Block n) :
    Disjoint (initial F v.1 v.2.val) (F.filter fun a => a.1 = v) := by
  apply Finset.disjoint_left.mpr
  intro a ha he
  have h := (mem_initial.mp ha).2.2
  rw [(mem_filter.mp he).2] at h
  exact lt_irrefl _ h

theorem initial_card (F : Finset (Position n d)) (v : Block n) :
    (initial F v.1 (v.2.val+1)).card =
      (initial F v.1 v.2.val).card + (slots F v).card := by
  rw [initial_step,card_union_of_disjoint (initial_disjoint _ _),card_slots]

theorem initial_count (F : Finset (Position n d)) (v : Block n) (c : Position n d → Prop) :
    count (initial F v.1 (v.2.val+1)) c =
      count (initial F v.1 v.2.val) c + count (slots F v) (fun i => c (v,i)) := by
  rw [initial_step,← slots_fiber F v c,count,sum_union (initial_disjoint _ _)]
  rfl

/-- Cut immediately following the first of two positions in a block. -/
theorem half_block (lt : i < j) (two : slots F v = {i,j}) :
    before (rail F v.1) index (index (v,i)+1) = insert (v,i) (initial F v.1 v.2.val) := by
  have low : (v,i) ∈ F := mem_slots.mp (by simp [two])
  have bound : index (v,i) < (v.2.val+1)*d := (index_lt_mul _ _).mpr (Nat.lt_succ_self _)
  ext a
  rw [mem_before,mem_rail,mem_insert,mem_initial]
  constructor
  · rintro ⟨⟨ha,hs⟩,le⟩
    have ord := (index_lt_mul a _).mp (lt_of_lt_of_le le bound)
    change a.1.2.val < v.2.val + 1 at ord
    by_cases h : a.1.2.val < v.2.val
    · exact Or.inr ⟨ha,hs,h⟩
    have eq : a.1 = v := Prod.ext hs (Fin.ext (by omega))
    have k : a.2 ∈ slots F v := mem_slots.mpr (by rw [← eq]; exact ha)
    rw [two,mem_insert,mem_singleton] at k
    rcases k with h|h
    · exact Or.inl (Prod.ext eq h)
    unfold index at le
    rw [eq,h] at le
    simp only at le
    have : i.val < j.val := lt
    omega
  rintro (rfl|⟨ha,hs,ord⟩)
  · exact ⟨⟨low,rfl⟩,Nat.lt_succ_self _⟩
  have b := (index_lt_mul _ _).mpr ord
  exact ⟨⟨ha,hs⟩,b.trans_le (by unfold index; simp; omega)⟩

theorem before_block (F : Finset (Position n d)) (v : Block n) (i : Fin d) :
    (v,i) ∉ initial F v.1 v.2.val := by simp

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## A matched pair of ordered words -/

variable {n d : ℕ}

/-- The matching edges in the circuit, and a colouring test for the
horizontal connections. Only the first rail can wrap around. -/
structure Word (p : Position n d → Position n d) (J t : ℕ) where
  F : Finset (Position n d)
  wrap : Prop
  closed : ∀ e ∈ F, p e ∈ F
  even : (rail F false).card % 2 = 0
  join : ∀ c : Position n d → Prop, Matches p F c →
    Phase (rail F false) index wrap c → Phase (rail F true) index False c → Constant F c
  gain : n*d ≤ 128*t^(14*J)*F.card

/-- Two matched ordered lists at the exact power scale. -/
def Words : Prop :=
  ∀ (J t n L : ℕ), 32 ≤ J → 16 + J^2 ≤ t → n*t^(2*J) = t^(J^2) →
    1 ≤ L → 2*n ≤ 2^L → 4*(16*L)^2*(2*(L+3)+2) ≤ t →
    ∀ p : Position n (t^(2*J)) → Position n (t^(2*J)),
    Function.Involutive p → (∀ x, (p x).1.1 ≠ x.1.1) → Nonempty (Word p J t)

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## From local equations to a connected ordered word -/

namespace Board

variable {n d : ℕ} {p : Position n d → Position n d}
    (a : Board p)

def lamp (s : Bool) (k : ℕ) : Prop := s = false ∧ a.mask k

theorem scan (s : Bool) (k : ℕ) (hk : k ≤ n) :
    ((initial a.F s k).card + bit (a.lamp s 0)) % 2 = bit (a.lamp s k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let v : Block n := (s,⟨k,hk⟩)
    have step : (initial a.F s (k+1)).card =
        (initial a.F s k).card + (slots a.F v).card := initial_card _ v
    have parity : (bit (a.lamp s k) + bit (a.lamp s (k+1)) + (slots a.F v).card) % 2 = 0 :=
      (a.shape v).parity
    have h := ih (by omega)
    have last := bit_mod (a.lamp s (k+1))
    omega

theorem rail_even (s : Bool) : (rail a.F s).card % 2 = 0 := by
  have h := a.scan s n le_rfl
  have e : a.lamp s 0 ↔ a.lamp s n := and_congr Iff.rfl a.wrap
  rw [initial_end,propext e] at h
  omega

theorem read (s : Bool) (f : Position n d → Prop)
    (phase : Phase (rail a.F s) index (a.lamp s 0) f) :
    ∃ u : ℕ → Prop, (u 0 ↔ u n) ∧ (∀ k, k ≤ n → u k → a.lamp s k) ∧
      ∀ j : Fin n, Across a.mask a.F (fun x => u (cut x)) f (s,j) := by
  obtain ⟨tot,z,law⟩ := phase
  let u := fun k => (count (initial a.F s k) f + bit z) % 2 ≠ 0
  have eq (k : ℕ) : bit (u k) = (count (initial a.F s k) f + bit z) % 2 :=
    bit_residue _
  have light (k : ℕ) (hk : k ≤ n) (on : u k) : a.lamp s k := by
    by_contra off
    apply on
    exact law (k*d) ((a.scan s k hk).trans (bit_neg off))
  refine ⟨u,?_,light,?_⟩
  · unfold u
    rw [initial_zero,initial_end,count_empty,zero_add]
    omega
  intro j
  let v : Block n := (s,j)
  apply Pulse.from_states (a.shape v) (light j.val j.isLt.le) (light (j.val+1) j.isLt)
  · change (bit (u j.val) + count (slots a.F v) (fun i => f (v,i))) % 2 =
      bit (u (j.val+1))
    rw [eq,eq]
    have step : count (initial a.F s (j.val+1)) f = count (initial a.F s j.val) f +
        count (slots a.F v) (fun i => f (v,i)) := initial_count _ v f
    omega
  intro i k hik two on
  change (bit (u j.val) + bit (f (v,i))) % 2 = 0
  have step := half_block hik two
  have fresh := before_block a.F v i
  have h := law (index (v,i)+1)
  change before (rail a.F s) index (index (v,i)+1) =
    insert (v,i) (initial a.F s j.val) at step
  rw [step,card_insert_of_notMem fresh,count_insert fresh] at h
  change ((initial a.F s j.val).card + 1 + bit (a.lamp s 0)) % 2 = 0 →
    (bit (f (v,i)) + count (initial a.F s j.val) f + bit z) % 2 = 0 at h
  have st := (a.scan s j.val j.isLt.le).trans (bit_pos on)
  have b := h (by omega)
  rw [eq]
  omega

theorem constant (f : Position n d → Prop) (m : Matches p a.F f)
    (A : Phase (rail a.F false) index (a.mask 0) f)
    (B : Phase (rail a.F true) index False f) :
    Constant a.F f := by
  obtain ⟨u,wrap,ok,left⟩ := a.read false f (by simpa [lamp] using A)
  obtain ⟨_,_,_,right⟩ := a.read true f (by simpa [lamp] using B)
  apply a.join u wrap (fun k hk h => (ok k hk h).2) f m
  rintro ⟨s,i⟩
  cases s
  · exact left _
  constructor
  · simp [gate]
  · exact (right i).middle
  · simp [gate]
  simp [gate]

def word {J t : ℕ} (gain : n*d ≤ 128*t^(14*J)*a.F.card) : Word p J t where
  F := a.F
  wrap := a.mask 0
  closed := a.closed
  even := a.rail_even false
  join := a.constant
  gain := gain

end Board

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## Detouring through repeated pairs of blocks -/

namespace Repeat

variable {n d : ℕ} {p : Position n d → Position n d}
    (q : Repeated p)

def marks (x : Block n) : Finset (Fin d) := {(q.te x).1, (q.te x).2}

theorem marks_card {x : Block n} (hx : x ∈ q.F) :
    (marks q x).card = 2 := by simp [marks,q.ne _ hx]

def opposite (x : Block n) := (p (x,(q.te x).1)).1

theorem side {x : Block n} {i : Fin d} (hi : i ∈ marks q x) (hx : x ∈ q.F) :
    (p (x,i)).1 = opposite q x := by
  rcases mem_insert.mp hi with rfl|h
  · rfl
  rw [mem_singleton.mp h]
  exact (q.same _ hx).symm

def marked : Finset (Position n d) :=
  q.F.biUnion (fun x => (marks q x).biUnion (fun i => {(x,i), p (x,i)}))

theorem mem_marked {e : Position n d} :
    e ∈ marked q ↔ ∃ x ∈ q.F, ∃ i ∈ marks q x, e = (x,i) ∨ e = p (x,i) := by
  simp [marked]

theorem forward {x : Block n} (hx : x ∈ q.F) {i : Fin d} (hi : i ∈ marks q x) :
    (x,i) ∈ marked q := (mem_marked q).mpr ⟨x,hx,i,hi,Or.inl rfl⟩

theorem backward {x : Block n} (hx : x ∈ q.F) {i : Fin d} (hi : i ∈ marks q x) :
    p (x,i) ∈ marked q := (mem_marked q).mpr ⟨x,hx,i,hi,Or.inr rfl⟩

theorem closed (inv : Function.Involutive p) (e) (he : e ∈ marked q) :
    p e ∈ marked q := by
  obtain ⟨x,hx,i,hi,rfl|rfl⟩ := (mem_marked q).mp he
  · exact backward q hx hi
  rw [inv]
  exact forward q hx hi

theorem gain : q.F.card ≤ (marked q).card := by
  have sub : q.F ⊆ (marked q).image Prod.fst :=
    fun x hx => mem_image.mpr ⟨_,forward q hx (mem_insert_self _ _),rfl⟩
  exact (card_le_card sub).trans card_image_le

variable (inv : Function.Involutive p) (flip : ∀ x, (p x).1.1 ≠ x.1.1)

include flip in
theorem left_row {x : Block n} (h : x.1 = false) :
    slots (marked q) x = if x ∈ q.F then marks q x else ∅ := by
  ext i
  rw [mem_slots]
  constructor
  · intro he
    obtain ⟨v,hv,j,hj,e|e⟩ := (mem_marked q).mp he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rwa [ite_eq_left hv]
    exact (flip (v,j) (by rw [← e];exact h.trans (q.left _ hv).symm)).elim
  split
  · exact forward q (by assumption)
  exact fun hi => (notMem_empty _ hi).elim

include inv in
theorem right_size {v : Block n} (h : v.1 = true) :
    (slots (marked q) v).card = 0 ∨ (slots (marked q) v).card = 2 := by
  rcases (slots (marked q) v).eq_empty_or_nonempty with empty|⟨k,hk⟩
  · exact Or.inl (card_eq_zero.mpr empty)
  have pre (i : Fin d) (hi : i ∈ slots (marked q) v) :
      ∃ x ∈ q.F, ∃ j ∈ marks q x, (v,i) = p (x,j) := by
    obtain ⟨x,hx,j,hj,e|e⟩ := (mem_marked q).mp (mem_slots.mp hi)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact Bool.noConfusion ((q.left _ hx).symm.trans h)
    exact ⟨x,hx,j,hj,e⟩
  obtain ⟨x,hx,j,hj,hk⟩ := pre _ hk
  have opp : opposite q x = v := (side q hj hx).symm.trans (congrArg Prod.fst hk.symm)
  let g := fun i => (p (x,i)).2
  have on : ∀ i ∈ marks q x, (p (x,i)).1 = v := fun i hi => (side q hi hx).trans opp
  have eg : slots (marked q) v = (marks q x).image g := by
    ext i
    constructor
    · intro hi
      obtain ⟨y,hy,m,hm,e⟩ := pre _ hi
      have same : y = x := q.inj hy hx
        (((side q hm hy).symm.trans (congrArg Prod.fst e.symm)).trans opp.symm)
      subst y
      exact mem_image.mpr ⟨m,hm,congrArg Prod.snd e.symm⟩
    intro hi
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
    rw [mem_slots,← on i hi']
    exact backward q hx hi'
  have inj : Set.InjOn g (marks q x : Set (Fin d)) := by
    intro i hi j hj h
    exact (Prod.mk.inj (inv.injective (Prod.ext ((on _ hi).trans (on _ hj).symm) h))).2
  right
  rw [eg,card_image_iff.mpr inj,marks_card q hx]

include inv flip in
theorem shape (v : Block n) :
    LocalShape (fun _ => True) (marked q) v := by
  rcases v with ⟨s,i⟩
  cases s
  · unfold LocalShape
    rw [left_row _ flip rfl]
    split
    · rename_i h
      constructor <;> simp [gate,bit,marks_card q h]
    exact blank _ _ Iff.rfl
  rcases right_size q inv (v := (true,i)) rfl with h|h <;>
    constructor <;> simp [h,gate,bit]

theorem twin (f : Position n d → Prop) (m : Matches p (marked q) f)
    (u : ℕ → Prop)
    (hor : ∀ v, Across (fun _ => True) (marked q) (fun a => u (cut a)) f v)
    {x : Block n} (hx : x ∈ q.F) (hflip : ∀ x, (p x).1.1 ≠ x.1.1)
    {i j : Fin d} (hi : i ∈ marks q x) (hj : j ∈ marks q x) :
    f (x,i) ↔ f (x,j) := by
  have diff : (opposite q x).1 ≠ false := by
    rw [← q.left _ hx]
    exact hflip _
  have l : ¬ gate (fun _ => True) (opposite q x,false) := fun h => diff h.1
  have r : ¬ gate (fun _ => True) (opposite q x,true) := fun h => diff h.1
  have middle := Pulse.middle (hor (opposite q x)) l r
  have hit (k) (hk : k ∈ marks q x) :
      (p (x,k)).2 ∈ slots (marked q) (opposite q x) := by
    rw [mem_slots,← side q hk hx]
    exact backward q hx hk
  have tie := middle _ (hit _ hi) _ (hit _ hj)
  dsimp only at tie
  have peel (k) (hk : k ∈ marks q x) :
      (opposite q x,(p (x,k)).2) = p (x,k) := Prod.ext (side q hk hx).symm rfl
  rw [peel i hi,peel j hj] at tie
  exact (m _ (forward q hx hi)).trans (tie.trans (m _ (forward q hx hj)).symm)

include inv flip in
def board : Board p where
  F := marked q
  mask := fun _ => True
  wrap := Iff.rfl
  closed := closed q inv
  shape := shape q inv flip
  join u _ _ f matchers hor := by
    have all (i : Fin n) :
        (u i.val ↔ u (i.val+1)) ∧
        ∀ j ∈ slots (marked q) (false,i), f ((false,i),j) ↔ u i.val := by
      let x : Block n := (false,i)
      have h := hor x
      have a : gate (fun _ => True) (x,false) := ⟨rfl,trivial⟩
      have b : gate (fun _ => True) (x,true) := ⟨rfl,trivial⟩
      by_cases hx : x ∈ q.F
      · have eq : slots (marked q) x = marks q x := by
          rw [left_row _ flip rfl,ite_eq_left hx]
        have ne : (slots (marked q) x).Nonempty :=
          card_pos.mp (by rw [eq,marks_card q hx];omega)
        let l := (slots (marked q) x).min' ne
        let r := (slots (marked q) x).max' ne
        have hl : l ∈ slots (marked q) x := min'_mem _ _
        have hr : r ∈ slots (marked q) x := max'_mem _ _
        have low : u i.val ↔ f (x,l) := Pulse.left h a l hl (fun j hj => min'_le _ _ hj)
        have high : u (i.val+1) ↔ f (x,r) := Pulse.right h b r hr (fun j hj => le_max' _ _ hj)
        have common (j) (hj : j ∈ slots (marked q) x) : f (x,j) ↔ u i.val :=
          (twin q f matchers u hor hx flip (eq ▸ hj) (eq ▸ hl)).trans low.symm
        exact ⟨(common r hr).symm.trans high.symm,common⟩
      have eq : slots (marked q) x = ∅ := by rw [left_row _ flip rfl,ite_eq_right hx]
      refine ⟨Pulse.through h eq a b,?_⟩
      change ∀ j ∈ slots (marked q) x, _
      simp [eq]
    have origin (k : ℕ) (hk : k ≤ n) : u k ↔ u 0 := by
      induction k with
      | zero => rfl
      | succ k ih => exact (all ⟨k,hk⟩).1.symm.trans (ih (by omega))
    have seed (x : Block n) (hx : x ∈ q.F) (i) (hi : i ∈ marks q x) : f (x,i) ↔ u 0 := by
      have left := q.left _ hx
      rcases x with ⟨s,j⟩
      change s = false at left
      subst s
      exact ((all j).2 i (mem_slots.mpr (forward q hx hi))).trans (origin _ j.isLt.le)
    have same (e) (he : e ∈ marked q) : f e ↔ u 0 := by
      obtain ⟨x,hx,i,hi,rfl|rfl⟩ := (mem_marked q).mp he
      · exact seed x hx i hi
      exact (matchers _ (forward q hx hi)).symm.trans (seed x hx i hi)
    exact fun a ha b hb => (same a ha).trans (same b hb).symm

end Repeat

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

open Sparse

/-! ## The two rails at the power scale -/

theorem words : Words := by
  intro J t n L hJ ht mass hL hN ht' p invol flip
  have square : 32^2 ≤ J^2 := Nat.pow_le_pow_left hJ _
  have high : 128 ≤ t := by omega
  have pos : 0 < t := by omega
  have low : t^4 ≤ t^(2*J) := Nat.pow_le_pow_right pos (by omega)
  have bound : 8 ≤ t^(2*J) := le_trans (show 8 ≤ t^4 from
    (by norm_num : 8 ≤ 128^4).trans (Nat.pow_le_pow_left high _)) low
  have cond : Conditions p L t := ⟨invol,flip,high,low,hL,hN,ht'⟩
  rcases Sparse.split p invol flip bound hL hN with r|r
  · obtain ⟨q⟩ := r
    refine ⟨(Repeat.board q invol flip).word ?_⟩
    have power : (t^(2*J))^3 ≤ t^(14*J) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right pos (by omega)
    exact q.lower.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (by decide : 2 ≤ 128) power) (Repeat.gain q))
  obtain ⟨q⟩ := r
  obtain ⟨R⟩ := frame q invol flip J t hJ ht rfl mass
  obtain ⟨a⟩ := expand cond R R.parts Subset.rfl
  exact ⟨a.complete.word (a.complete_gain rfl)⟩

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## A connectivity test for replacing intervals of the rail

At an odd prefix there is no surviving rail edge across the cut. The
parity of the number of selected ends of a colour must therefore agree
with the colour of the start. If those conditions force every detour to
have the same colour, there is just one connected piece.
-/

variable {V I : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {r w : ℕ}

def Detours.pos (D : Detours P I r w) (a : I × Fin r) : ℕ :=
  P.support.idxOf (D.contact a.1 a.2)

/-- Odd-prefix test. -/
def Woven [Fintype I] (z : I × Fin 2 → ℕ) : Prop :=
  ∀ (c : I → Prop) (b : Prop),
    (∀ k, (before univ z k).card % 2 = 1 →
      count (before univ z k) (fun a => c a.1) % 2 = bit b) →
    ∀ i, c i ↔ b

/-- Realising a switching pattern in a graph. The last clause specifies
exactly which vertices of the original path remain. -/
def Overlay : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {x y : V} {w : ℕ} {P : G.Walk x y},
    P.IsPath → ∀ D : Detours P I 2 w, Woven D.pos →
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support.toFinset ⊆ D.allowed ∧
      w * Fintype.card I ≤ Q.length ∧
      ∀ v ∈ P.support, (v ∈ Q.support ↔
        (before univ D.pos (P.support.idxOf v)).card % 2 = 0 ∨
        ∃ i a, D.contact i a = v)

end LargeTransversals.Upper.Rail

end

section

namespace LargeTransversals.Upper.Rail

open Finset SimpleGraph
open scoped Classical

/-! ## Taking successive pairs of marked vertices on a physical path -/

variable {I : Type} [DecidableEq I] {S : Finset I} {x y : I}
    {z : I → ℕ} {c : I → Prop}

theorem first_two (ne : S.Nonempty) (even : S.card % 2 = 0) (inj : Function.Injective z) :
    ∃ (x y : I) (T : Finset I), x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ S = insert x (insert y T) ∧
      z x < z y ∧ (∀ i ∈ T, z y < z i) ∧ T ⊂ S ∧ T.card % 2 = 0 := by
  obtain ⟨x,hx,minx⟩ := exists_min_image S z ne
  have pos := card_pos.mpr ne
  have ne' : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx];omega)
  obtain ⟨y,hy,miny⟩ := exists_min_image (S.erase x) z ne'
  let T := (S.erase x).erase y
  have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨d,hy'⟩ := mem_erase.mp hy
  refine ⟨x,y,T,d.symm,(fun h => notMem_erase x S (mem_erase.mp h).2),notMem_erase _ _,
    ?_,lt_of_le_of_ne (minx y hy') (fun e => d (inj e).symm),?_,
    ⟨sub,fun s => notMem_erase _ _ (s hy')⟩,?_⟩
  · rw [show insert y T = S.erase x from insert_erase hy,insert_erase hx]
  · intro i hi
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (miny i h) (fun e => ne (inj e).symm)
  unfold T
  rw [card_erase_of_mem hy,card_erase_of_mem hx]
  omega

theorem Paired.cons (ne : x ≠ y) (hx : x ∉ S) (hy : y ∉ S) (ord : z x < z y)
    (later : ∀ i ∈ S, z y < z i) (same : c x ↔ c y) (back : Paired S z c) :
    Paired (insert x (insert y S)) z c := by
  intro k
  by_cases h : z y < k
  · have eq : before (insert x (insert y S)) z k =
        insert x (insert y (before S z k)) := by
      ext i
      simp only [mem_before,mem_insert]
      by_cases e : i = x
      · subst i
        simp [ord.trans h]
      by_cases f : i = y
      · subst i
        simp [h]
      simp [e,f]
    have fy : y ∉ before S z k := fun he => hy (mem_before.mp he).1
    have fx : x ∉ insert y (before S z k) := fun he =>
      (mem_insert.mp he).elim ne fun hf => hx (mem_before.mp hf).1
    rw [eq,card_insert_of_notMem fx,card_insert_of_notMem fy,
      count_insert fx,count_insert fy,propext same]
    intro e
    have := back k (by omega)
    omega
  have eq : before (insert x (insert y S)) z k =
      if z x < k then {x} else ∅ := by
    ext i
    by_cases e : i = x
    · subst i
      split <;> simp_all
    have no : i ∈ S → ¬ z i < k := fun hi => mt (later i hi).trans h
    split <;> simp only [mem_before,mem_insert,mem_singleton,notMem_empty,e,false_or]
    all_goals
      constructor
      · rintro ⟨rfl|hi,hk⟩
        · exact (h hk).elim
        exact (no hi hk).elim
      simp
  rw [eq]
  split <;> simp

end LargeTransversals.Upper.Rail

end
