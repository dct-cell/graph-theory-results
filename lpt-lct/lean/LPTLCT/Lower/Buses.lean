module

public import LPTLCT.Lower.Changes
public import LPTLCT.Lower.Optimality

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph Comparison Gadget Switching

noncomputable section

/-! ## Physical representatives of the links of the graph of blocks -/

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Each link has exactly one physical edge. All contacts are distinct,
and precisely the main tours may contact an original gadget vertex. -/
structure Bus (s : Scale) (I : Type) [DecidableEq I] [Fintype I] (G : SimpleGraph V) where
  P : Aux.Raw I s.r
  L : Plus.Locations I s.r s.k
  good : Plus.Good P L s.len
  c : Aux.V I → Cell s V
  owner : V → Plus.Block I s.k
  region : ∀ e x, owner x = .inl e ↔ x ∈ (c e).region
  left : Plus.Link I s.r s.k → V
  right : Plus.Link I s.r s.k → V
  leftOwner : ∀ l, owner (left l) = (Plus.network P L).left l
  rightOwner : ∀ l, owner (right l) = (Plus.network P L).right l
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  apart : ∀ l m, left l ≠ right m
  edge : ∀ l, G.Adj (left l) (right l)
  only : ∀ x y, owner x ≠ owner y → G.Adj x y →
    ∃ l, (left l = x ∧ right l = y) ∨ (left l = y ∧ right l = x)
  outTour : ∀ i (a : Aux.Visit i),
    left (Census.tour i a) = (c a.1.val).node (outPort (Tour.slot i a))
  inTour : ∀ i (a : Aux.Visit i),
    right (Census.tour i a) =
      (c (P i none a).1.val).node (inPort (Tour.slot i (P i none a)))
  onlyTour : ∀ e a l, left l = (c e).node a ∨ right l = (c e).node a →
    ∃ i b, l = Census.tour i b

namespace Bus

variable {I : Type} [DecidableEq I] [Fintype I] {s : Scale} {G : SimpleGraph V}
    (u : Bus s I G)

def links (Q : Route V) : Finset (Plus.Link I s.r s.k) :=
  univ.filter fun l => 0 < Q.wt (u.left l) (u.right l)

def block (v : Plus.Block I s.k) : Finset V :=
  univ.filter fun x => u.owner x = v

def ends (b : Option (V × V)) : Option (Plus.Block I s.k × Plus.Block I s.k) :=
  b.map fun p => (u.owner p.1, u.owner p.2)

def ins (Q : Route V) (e : Aux.V I) (p : Gadget.Visit) : ℕ :=
  if Census.tour (Tour.index e p) ((u.P (Tour.index e p) none).symm (Tour.visit e p))
    ∈ u.links Q then 1 else 0

def outs (Q : Route V) (e : Aux.V I) (p : Gadget.Visit) : ℕ :=
  if Census.tour (Tour.index e p) (Tour.visit e p) ∈ u.links Q then 1 else 0

omit [Fintype V] in
@[simp] lemma mem_links {Q : Route V} {l : Plus.Link I s.r s.k} :
    l ∈ u.links Q ↔ 0 < Q.wt (u.left l) (u.right l) := by simp [links]

@[simp] lemma mem_block {x : V} {v : Plus.Block I s.k} :
    x ∈ u.block v ↔ u.owner x = v := by simp [block]

@[simp] lemma block_eq (e : Aux.V I) : u.block (.inl e) = (u.c e).region := by
  ext x
  rw [u.mem_block,u.region]

omit [Fintype V] in
lemma owner_ne (l : Plus.Link I s.r s.k) : u.owner (u.left l) ≠ u.owner (u.right l) := by
  rw [u.leftOwner,u.rightOwner]
  exact Aux.no_loop u.good.clear (by have := s.length_lower; omega) l

end Bus
end
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph Comparison Gadget Switching

noncomputable section

/-!
## Counting actual crossing edges

Each physical contact has exactly one possible external neighbor.
A used contact contributes one to the outward flux, including for a
competitor that visits only two vertices.
-/

namespace Bus
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {s : Scale} {G : SimpleGraph V} (u : Bus s I G)
    {Q : Route V} {b : Option (V × V)}

/-- Physical vertices in the contacts used by Q. -/
def contacts (Q : Route V) : Finset V :=
  (u.links Q).image u.left ∪ (u.links Q).image u.right

omit [Fintype V] in
lemma mem_contacts {x : V} : x ∈ u.contacts Q ↔
    ∃ l ∈ u.links Q, u.left l = x ∨ u.right l = x := by
  constructor
  · intro hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨l,hl,eq⟩ := mem_image.mp a
      exact ⟨l,hl,.inl eq⟩
    · obtain ⟨l,hl,eq⟩ := mem_image.mp a
      exact ⟨l,hl,.inr eq⟩
  · rintro ⟨l,hl,hx|hx⟩
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨l,hl,hx⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨l,hl,hx⟩))

lemma actual (p : Play G Q b) {x y : V} (ne : u.owner x ≠ u.owner y)
    (pos : 0 < Q.wt x y) :
    ∃ l ∈ u.links Q, (u.left l = x ∧ u.right l = y) ∨ (u.left l = y ∧ u.right l = x) := by
  obtain ⟨l,matchEnds⟩ := u.only x y ne (p.legal.2 x y pos)
  refine ⟨l,u.mem_links.mpr ?_,matchEnds⟩
  rcases matchEnds with ⟨a,c⟩ | ⟨a,c⟩
  · rw [a,c]; exact pos
  rw [a,c,p.legal.flip]; exact pos

omit [Fintype V] in
lemma outer_unique {x y z : V} (ny : u.owner x ≠ u.owner y) (nz : u.owner x ≠ u.owner z)
    (ey : G.Adj x y) (ez : G.Adj x z) : y = z := by
  obtain ⟨l,ha⟩ := u.only _ _ ny ey
  obtain ⟨m,hb⟩ := u.only _ _ nz ez
  rcases ha with ⟨a,b⟩|⟨a,b⟩ <;> rcases hb with ⟨c,d⟩|⟨c,d⟩
  · have : l = m := u.left_inj (a.trans c.symm)
    exact b.symm.trans ((congrArg u.right this).trans d)
  · exact (u.apart _ _ (a.trans d.symm)).elim
  · exact (u.apart _ _ (c.trans b.symm)).elim
  · have : l = m := u.right_inj (b.trans d.symm)
    exact a.symm.trans ((congrArg u.left this).trans c)

lemma has_crossing (p : Play G Q b) {x : V} (mem : x ∈ u.contacts Q) :
    ∃ y, u.owner x ≠ u.owner y ∧ Q.wt x y = 1 := by
  obtain ⟨l,hl,h⟩ := u.mem_contacts.mp mem
  have one : Q.wt (u.left l) (u.right l) = 1 :=
    le_antisymm (Route.wt_le _ _ _) (u.mem_links.mp hl)
  rcases h with rfl|rfl
  · exact ⟨_,u.owner_ne l,one⟩
  exact ⟨_,(u.owner_ne l).symm,(p.legal.flip _ _).trans one⟩

lemma single_external (p : Play G Q b) {v : Plus.Block I s.k} {x : V}
    (inside : x ∈ u.block v) :
    (∑ y ∈ (u.block v)ᶜ, Q.wt x y) = if x ∈ u.contacts Q then 1 else 0 := by
  have inside' := u.mem_block.mp inside
  have outside (y : V) (hy : y ∈ (u.block v)ᶜ) : u.owner x ≠ u.owner y := by
    intro eq
    exact mem_compl.mp hy (u.mem_block.mpr (eq.symm.trans inside'))
  by_cases contact : x ∈ u.contacts Q
  · obtain ⟨y,ne,one⟩ := u.has_crossing p contact
    have hy : y ∈ (u.block v)ᶜ := mem_compl.mpr fun mem =>
      ne (inside'.trans (u.mem_block.mp mem).symm)
    rw [ite_eq_left contact,sum_eq_single y _ (fun no => (no hy).elim),one]
    intro z hz diff
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact diff (u.outer_unique (outside z hz) ne (p.legal.2 _ _ pos)
      (p.legal.2 _ _ (by rw [one]; decide)))
  rw [ite_eq_right contact]
  apply sum_eq_zero
  intro y hy
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨l,hl,ends⟩ := u.actual p (outside y hy) pos
  exact contact (u.mem_contacts.mpr ⟨l,hl,ends.imp And.left And.right⟩)

/-- One formula handles the whole block and any subset of it. -/
theorem external (p : Play G Q b) (v : Plus.Block I s.k) (S : Finset V)
    (sub : S ⊆ u.block v) :
    flux Q.wt S (u.block v)ᶜ =
      ((u.links Q).filter (fun l => u.left l ∈ S)).card +
      ((u.links Q).filter (fun l => u.right l ∈ S)).card := by
  have eq : flux Q.wt S (u.block v)ᶜ = (S ∩ u.contacts Q).card := by
    rw [← filter_mem_eq_inter,card_filter]
    exact sum_congr rfl (fun _ hx => u.single_external p (sub hx))
  rw [eq,inter_comm,← filter_mem_eq_inter,contacts,filter_union,filter_image,filter_image,
      card_union_of_disjoint _,card_image_of_injective _ u.left_inj,
      card_image_of_injective _ u.right_inj]
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨l,_,a⟩ := mem_image.mp hx
  obtain ⟨m,_,c⟩ := mem_image.mp hy
  exact u.apart _ _ (a.trans c.symm)

/-- This identity is independent of whether the route is a cycle. -/
theorem rim_eq (p : Play G Q b) (v : Plus.Block I s.k) :
    (Plus.network u.P u.L).cutDegree (u.links Q) v = rim Q.wt (u.block v) := by
  rw [rim,u.external p v _ (subset_refl _)]
  simp only [Network.cutDegree,u.mem_block,u.leftOwner,u.rightOwner]

theorem ends_eq (b : Option (V × V)) (v : Plus.Block I s.k) :
    Network.endDegree (u.ends b) v = mouths b (u.block v) := by
  rcases b with _|⟨x,y⟩ <;> simp [ends,Network.endDegree]

theorem parity (p : Play G Q b) (v : Plus.Block I s.k) :
    (Plus.network u.P u.L).cutDegree (u.links Q) v % 2 =
      Network.endDegree (u.ends b) v % 2 := by
  rw [u.rim_eq p,u.ends_eq]
  exact p.legal.parity p.degree _

theorem nonTour_le (p : Play G Q b) (v : Plus.Block I s.k) (S : Finset V)
    (sub : S ⊆ u.block v)
    (left : ∀ l ∈ Census.nonTour (u.links Q), u.owner (u.left l) = v → u.left l ∈ S)
    (right : ∀ l ∈ Census.nonTour (u.links Q), u.owner (u.right l) = v → u.right l ∈ S) :
    (Plus.network u.P u.L).cutDegree (Census.nonTour (u.links Q)) v ≤
      flux Q.wt S (u.block v)ᶜ := by
  rw [u.external p v S sub, Network.cutDegree]
  apply Nat.add_le_add <;> apply card_le_card <;> intro l hl
  · obtain ⟨ht,hv⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨(Census.mem_nonTour.mp ht).1,left l ht ((u.leftOwner l).trans hv)⟩
  · obtain ⟨ht,hv⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨(Census.mem_nonTour.mp ht).1,right l ht ((u.rightOwner l).trans hv)⟩

omit [Fintype V] in
lemma no_attachment (Q : Route V) (v : Plus.Block I s.k)
    (no : (Plus.network u.P u.L).cutDegree (Census.attachments (u.links Q)) v = 0)
    (l : Plus.Link I s.r s.k) (hl : l ∈ u.links Q)
    (touch : u.owner (u.left l) = v ∨ u.owner (u.right l) = v) :
    ¬Census.isAttachment l := by
  intro ha
  rw [u.leftOwner,u.rightOwner] at touch
  let T := Census.attachments (u.links Q)
  have ht : l ∈ T := Census.mem_attachments.mpr ⟨hl,ha⟩
  unfold Network.cutDegree at no
  rcases touch with h|h
  · have pos : 0 < (T.filter fun z => (Plus.network u.P u.L).left z = v).card :=
      card_pos.mpr ⟨l,mem_filter.mpr ⟨ht,h⟩⟩
    unfold T at pos
    omega
  · have pos : 0 < (T.filter fun z => (Plus.network u.P u.L).right z = v).card :=
      card_pos.mpr ⟨l,mem_filter.mpr ⟨ht,h⟩⟩
    unfold T at pos
    omega

theorem without_attachment (p : Play G Q b) (e : Aux.V I)
    (no : (Plus.network u.P u.L).cutDegree (Census.attachments (u.links Q)) (.inl e) = 0)
    {x y : V} (hx : x ∈ (u.c e).region) (hy : y ∉ (u.c e).region) (pos : 0 < Q.wt x y) :
    ∃ l ∈ u.links Q, ¬ Census.isAttachment l ∧
      ((u.left l = x ∧ u.right l = y) ∨ (u.left l = y ∧ u.right l = x)) := by
  have src := (u.region _ _).mpr hx
  have ne : u.owner x ≠ u.owner y := fun eq => hy ((u.region _ _).mp (eq.symm.trans src))
  obtain ⟨l,hl,ends⟩ := u.actual p ne pos
  refine ⟨l,hl,u.no_attachment Q _ no l hl ?_,ends⟩
  rcases ends with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact .inl src
  · exact .inr src

end Bus
end
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph Comparison Gadget Switching

noncomputable section

/-! ## Recovering the main-tour status from the four port signals -/

namespace Bus
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {s : Scale} {G : SimpleGraph V} (u : Bus s I G)
    {Q : Route V} {b : Option (V × V)}

omit [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V] in
lemma site_slot (i : I) (a : Aux.Visit i) :
    (⟨Tour.index a.1.val (Tour.slot i a),
      Tour.visit a.1.val (Tour.slot i a)⟩ : Σ i : I, Aux.Visit i) = ⟨i,a⟩ := by
  apply (Tour.coordinates I).injective
  exact Prod.ext rfl (Tour.slot_visit _ _)

omit [Fintype V] in
lemma outs_slot (Q : Route V) (i : I) (a : Aux.Visit i) :
    u.outs Q a.1.val (Tour.slot i a) =
      if Census.tour i a ∈ u.links Q then 1 else 0 :=
  congrArg (fun z : Σ i : I, Aux.Visit i =>
    if Census.tour z.1 z.2 ∈ u.links Q then 1 else 0) (site_slot i a)

omit [Fintype V] in
lemma ins_slot (Q : Route V) (i : I) (a : Aux.Visit i) :
    u.ins Q a.1.val (Tour.slot i a) =
      if Census.tour i ((u.P i none).symm a) ∈ u.links Q then 1 else 0 :=
  congrArg (fun z : Σ i : I, Aux.Visit i =>
    if Census.tour z.1 ((u.P z.1 none).symm z.2) ∈ u.links Q then 1 else 0) (site_slot i a)

omit [Fintype V] in
theorem uniform (Q : Route V) (e : Aux.V I)
    (synced : ∀ j : Bool, u.ins Q e (j,true) = u.ins Q e (j,false) ∧
      u.outs Q e (j,true) = u.ins Q e (j,false) ∧
      u.outs Q e (j,false) = u.ins Q e (j,false)) :
    Census.Uniform u.P (u.links Q) e := by
  intro i hi
  let j := (Tour.sides e).symm ⟨i,hi⟩
  refine ⟨u.ins Q e (j,false) = 1,fun b => ?_⟩
  have pairs : u.outs Q e (j,b) = u.ins Q e (j,false) ∧
      u.ins Q e (j,b) = u.ins Q e (j,false) := by
    cases b
    · exact ⟨(synced j).2.2,rfl⟩
    · exact ⟨(synced j).2.1,(synced j).1⟩
  let a : Aux.Visit i := (⟨e,hi⟩,b)
  have ho : (if Census.tour i a ∈ u.links Q then 1 else 0) = u.ins Q e (j,false) :=
    (u.outs_slot Q i a).symm.trans pairs.1
  have hi' : (if Census.tour i ((u.P i none).symm a) ∈ u.links Q then 1 else 0) =
      u.ins Q e (j,false) := (u.ins_slot Q i a).symm.trans pairs.2
  constructor
  · rw [← ho]
    simp only [a,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  · rw [← hi']
    simp only [a,ite_eq_left_iff,zero_ne_one,imp_false,not_not]

omit [Fintype V] in
theorem clean (Q : Route V) (b : Option (V × V)) (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected u.P u.L (u.links Q) (u.ends b)) :
    u.ins Q e = active (Tour.enabled (Census.omitted (u.links Q)) e) ∧
    u.outs Q e = active (Tour.enabled (Census.omitted (u.links Q)) e) := by
  have all (p : Gadget.Visit) := (Census.clean free).2 (Tour.index e p)
    (Tour.index_mem e p) p.2
  constructor
  · funext p
    have eq := (all p).2
    change (Census.tour _ ((u.P _ none).symm (Tour.visit e p)) ∈ u.links Q ↔ _) at eq
    rw [ins,active]
    by_cases on : Tour.index e p ∉ Census.omitted (u.links Q)
    · rw [ite_eq_left (eq.mpr on),(Tour.enabled_iff _ _ _).mpr on]; rfl
    · rw [ite_eq_right (mt eq.mp on),
        Bool.eq_false_iff.mpr (mt (Tour.enabled_iff _ _ _).mp on)]; rfl
  · funext p
    have eq := (all p).1
    change (Census.tour _ (Tour.visit e p) ∈ u.links Q ↔ _) at eq
    rw [outs,active]
    by_cases on : Tour.index e p ∉ Census.omitted (u.links Q)
    · rw [ite_eq_left (eq.mpr on),(Tour.enabled_iff _ _ _).mpr on]; rfl
    · rw [ite_eq_right (mt eq.mp on),
        Bool.eq_false_iff.mpr (mt (Tour.enabled_iff _ _ _).mp on)]; rfl

end Bus
end
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph Comparison Gadget Switching

noncomputable section

/-! ## The actual boundary seen from an original vertex -/

namespace Bus
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {s : Scale} {G : SimpleGraph V} (u : Bus s I G)
    {Q : Route V} {b : Option (V × V)}

omit [Fintype V] in
lemma owner_node (e : Aux.V I) (a : Node) : u.owner ((u.c e).node a) = .inl e :=
  (u.region e _).mpr ((u.c e).node_mem a)

omit [Fintype V] in
lemma nodes_equal {e d : Aux.V I} {a w : Node} (eq : (u.c e).node a = (u.c d).node w) :
    a = w := by
  have h : e = d := Sum.inl.inj ((u.owner_node e a).symm.trans
    ((congrArg u.owner eq).trans (u.owner_node d w)))
  subst d
  exact (u.c e).inj eq

omit [Fintype V] in
lemma left_contact (l : Plus.Link I s.r s.k) :
    u.left l ∈ u.contacts Q ↔ l ∈ u.links Q := by
  rw [u.mem_contacts]
  constructor
  · rintro ⟨m,hm,eq|eq⟩
    · exact u.left_inj eq ▸ hm
    exact (u.apart _ _ eq.symm).elim
  exact fun hl => ⟨l,hl,.inl rfl⟩

omit [Fintype V] in
lemma right_contact (l : Plus.Link I s.r s.k) :
    u.right l ∈ u.contacts Q ↔ l ∈ u.links Q := by
  rw [u.mem_contacts]
  constructor
  · rintro ⟨m,hm,eq|eq⟩
    · exact (u.apart _ _ eq).elim
    exact u.right_inj eq ▸ hm
  exact fun hl => ⟨l,hl,.inr rfl⟩

omit [Fintype V] in
lemma incoming (e : Aux.V I) (p : Gadget.Visit) :
    u.right (Census.tour (Tour.index e p)
      ((u.P (Tour.index e p) none).symm (Tour.visit e p))) = (u.c e).node (inPort p) := by
  rw [u.inTour,Equiv.apply_symm_apply]
  change (u.c e).node (inPort (Tour.slot (Tour.index e p) (Tour.visit e p))) = _
  rw [Tour.slot_visit]

omit [Fintype V] in
lemma outgoing (e : Aux.V I) (p : Gadget.Visit) :
    u.left (Census.tour (Tour.index e p) (Tour.visit e p)) = (u.c e).node (outPort p) := by
  rw [u.outTour]
  change (u.c e).node (outPort (Tour.slot (Tour.index e p) (Tour.visit e p))) = _
  rw [Tour.slot_visit]

omit [Fintype V] in
lemma contact_port (e : Aux.V I) (a : Node) (hx : (u.c e).node a ∈ u.contacts Q) :
    ∃ p : Gadget.Visit, inPort p = a ∨ outPort p = a := by
  obtain ⟨l,_,atNode⟩ := u.mem_contacts.mp hx
  obtain ⟨i,b,rfl⟩ := u.onlyTour e a l atNode
  rcases atNode with h|h
  · rw [u.outTour] at h
    exact ⟨_,.inr (u.nodes_equal h)⟩
  rw [u.inTour] at h
  exact ⟨_,.inl (u.nodes_equal h)⟩

lemma ports_in (i o : Gadget.Visit → ℕ) (p : Gadget.Visit) :
    portsAt i o (inPort p) = i p := by
  rw [portsAt,sum_eq_single p _ (by simp)]
  · simp [Wire.atom,(in_ne_out p p).symm]
  intro q _ ne
  have neq : inPort q ≠ inPort p := fun h => ne (in_inj h)
  simp [Wire.atom,neq,(in_ne_out p q).symm]

lemma ports_out (i o : Gadget.Visit → ℕ) (p : Gadget.Visit) :
    portsAt i o (outPort p) = o p := by
  rw [portsAt,sum_eq_single p _ (by simp)]
  · simp [Wire.atom,in_ne_out]
  intro q _ ne
  have neq : outPort q ≠ outPort p := fun h => ne (out_inj h)
  simp [Wire.atom,neq,in_ne_out]

omit [Fintype V] in
lemma port_indicator (Q : Route V) (e : Aux.V I) (a : Node) :
    (if (u.c e).node a ∈ u.contacts Q then 1 else 0) =
      portsAt (u.ins Q e) (u.outs Q e) a := by
  by_cases site : ∃ p : Gadget.Visit, inPort p = a ∨ outPort p = a
  · obtain ⟨p,rfl|rfl⟩ := site
    · rw [ports_in,← u.incoming]
      simp only [u.right_contact,ins]
    rw [ports_out,← u.outgoing]
    simp only [u.left_contact,outs]
  have none : (u.c e).node a ∉ u.contacts Q := fun hx => site (u.contact_port e a hx)
  rw [ite_eq_right none,portsAt]
  symm
  apply sum_eq_zero
  intro p _
  have noIn : inPort p ≠ a := fun eq => site ⟨p,.inl eq⟩
  have noOut : outPort p ≠ a := fun eq => site ⟨p,.inr eq⟩
  simp [Wire.atom,noIn,noOut]

theorem ports (p : Play G Q b) (e : Aux.V I) (a : Node) :
    flux Q.wt {(u.c e).node a} (u.c e).regionᶜ = portsAt (u.ins Q e) (u.outs Q e) a := by
  have inside : (u.c e).node a ∈ u.block (.inl e) :=
    u.mem_block.mpr (u.owner_node e a)
  rw [← u.block_eq,singleton_flux,u.single_external p inside,u.port_indicator]

end Bus
end
end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph Comparison Gadget Switching

noncomputable section

/-! ## Unvisited ordinary blocks contribute no active ports -/

namespace Bus
variable {V I : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {s : Scale} {G : SimpleGraph V} (u : Bus s I G)
    {Q : Route V} {b : Option (V × V)}

theorem uniform_empty (p : Play G Q b) (e : Aux.V I)
    (miss : ∀ x ∈ (u.c e).region, x ∉ Q.verts) :
    Census.Uniform u.P (u.links Q) e := by
  intro i hi
  refine ⟨False, fun j => ⟨iff_false_intro ?_,iff_false_intro ?_⟩⟩
  · intro hit
    have hx := p.degree.active (u.mem_links.mp hit)
    apply miss _ _ hx
    rw [← u.region,u.leftOwner]
    rfl
  · intro hit
    have pos := u.mem_links.mp hit
    rw [p.legal.flip] at pos
    have hx := p.degree.active pos
    apply miss _ _ hx
    rw [← u.region,u.rightOwner]
    change Sum.inl ((u.P i none) ((u.P i none).symm (⟨e,hi⟩,j))).1.val = _
    rw [Equiv.apply_symm_apply]

end Bus
end
end LargeTransversals

end
