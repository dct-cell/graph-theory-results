module

public import LPTLCT.Lower.Board
public import LPTLCT.Lower.PieceGirth

@[expose] public section

section

/-!
# Installing the local graphs on the common vertex set

A piece is indexed by a key of the board. Its internal vertices and its
listed centers embed into the ambient graph. Attachments are counted at
the first large piece of the corresponding terminal.
-/

namespace LargeTransversals.Board

open Finset SimpleGraph Comparison Plus Site Gadget

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n d h : ℕ}
    (z : Board s I V n)

lemma entry_center {u : z.Key} {x : V} (hx : z.entry u = some x) : x ∈ z.centers u :=
  z.mem_centers.mpr (.inl (.inr hx))

lemma exit_center {u : z.Key} {x : V} (hx : z.exit u = some x) : x ∈ z.centers u :=
  z.mem_centers.mpr (.inr hx)

lemma peg_center {u : z.Key} {x : V} (hx : x ∈ z.pegs (Site.block u)) : x ∈ z.centers u :=
  z.mem_centers.mpr (.inl (.inl hx))

/-- Only the first large terminal piece can have a center in another piece. -/
lemma center_cases {u : z.Key} {x : V} (hx : x ∈ z.centers u) :
    x ∈ z.pegs (Site.block u) ∨
    (∃ e a, Site.block u = .inl e ∧ x = z.orig e a) ∨
    (∃ t : Term s.k, u = z.strip (.inr t) 0 ∧ x = z.gap (z.L.anchor t.1) t.2) := by
  rcases z.mem_centers.mp hx with (h|e)|e
  · exact .inl h
  · rcases u with ⟨v,i⟩ | (⟨a,j⟩ | l)
    · have eq : z.orig v (src i.val) = x := Option.some.inj e
      exact .inr (.inl ⟨v,_,rfl,eq.symm⟩)
    · simp only [entry,Option.some.injEq] at e
      split at e
      next hj =>
        cases a with
        | inl v => exact .inr (.inl ⟨v,src special,rfl,e.symm⟩)
        | inr t =>
          have eq : j = 0 := Fin.ext hj
          subst j
          exact .inr (.inr ⟨t,rfl,e.symm⟩)
      next =>
        left
        exact z.mem_pegs.mpr ⟨_,e⟩
    · contradiction
  · rcases u with ⟨v,i⟩ | (⟨a,j⟩ | l)
    · have eq : z.orig v (dst i.val) = x := Option.some.inj e
      exact .inr (.inl ⟨v,_,rfl,eq.symm⟩)
    · simp only [exit] at e
      split at e
      · exact .inl (z.mem_pegs.mpr ⟨_,Option.some.inj e⟩)
      · cases a with
        | inl v => exact .inr (.inl ⟨v,dst special,rfl,(Option.some.inj e).symm⟩)
        | inr t => contradiction
    · contradiction

lemma position_center {u v : z.Key} {x : V} (hx : x ∈ z.bin u) (he : x ∈ z.centers v) :
    ∃ t : Term s.k, v = z.strip (.inr t) 0 ∧
      u = z.plain (z.L.anchor t.1) seam ∧ x = z.gap (z.L.anchor t.1) t.2 := by
  rcases z.center_cases he with a | ⟨e,j,_,rfl⟩ | ⟨t,hv,rfl⟩
  · exact False.elim (Finset.disjoint_left.mp (z.pegs_bin _ _) a hx)
  · obtain ⟨i,eq⟩ := z.mem_bin.mp hx
    exact False.elim (z.pos_ne_orig _ _ _ _ eq)
  · exact ⟨t,hv,z.bins_equal hx (z.gap_mem _ _),rfl⟩

lemma centers_disjoint (u : z.Key) : Disjoint (z.bin u) (z.centers u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hc
  obtain ⟨t,h1,h2,_⟩ := z.position_center hx hc
  have := h1.symm.trans h2
  contradiction

def asCenter (A : Finset V) (o : Option V) (hit : ∀ x, o = some x → x ∈ A) : Option A :=
  match o with
  | none => none
  | some x => some ⟨x,hit _ rfl⟩

omit [DecidableEq V] in
lemma asCenter_some {A : Finset V} {o : Option V} {hit : ∀ x, o = some x → x ∈ A} {x : A} :
    asCenter A o hit = some x ↔ o = some x.val := by
  cases o <;> simp [asCenter,Subtype.ext_iff]

omit [DecidableEq V] in
lemma asCenter_none {A : Finset V} {o : Option V} {hit : ∀ x, o = some x → x ∈ A} :
    asCenter A o hit = none ↔ o = none := by
  cases o <;> simp [asCenter]

def spec (u : z.Key) : Piece.Spec (z.centers u) (z.Len u) where
  shade x := z.paint x.val
  first := Site.first u
  single x := z.lone u x.val
  entry := asCenter _ (z.entry u) (fun _ e => z.entry_center e)
  exit := asCenter _ (z.exit u) (fun _ e => z.exit_center e)

@[simp] lemma spec_entry (u : z.Key) (x : z.centers u) :
    (z.spec u).entry = some x ↔ z.entry u = some x.val := asCenter_some
@[simp] lemma spec_exit (u : z.Key) (x : z.centers u) :
    (z.spec u).exit = some x ↔ z.exit u = some x.val := asCenter_some
@[simp] lemma spec_entry_none (u : z.Key) :
    (z.spec u).entry = none ↔ z.entry u = none := asCenter_none
@[simp] lemma spec_exit_none (u : z.Key) :
    (z.spec u).exit = none ↔ z.exit u = none := asCenter_none

def embed (u : z.Key) : Fin (z.Len u) ⊕ ↥(z.centers u) ↪ V where
  toFun := Sum.elim (z.pos u) Subtype.val
  inj' := by
    rintro (i|x) (j|y) e
    · exact congrArg Sum.inl (z.pos_inj _ e)
    · have eq : z.pos u i = y.val := e
      exact False.elim (Finset.disjoint_left.mp (z.centers_disjoint u)
        (z.pos_mem _ _) (eq.symm ▸ y.property))
    · have eq : x.val = z.pos u j := e
      exact False.elim (Finset.disjoint_left.mp (z.centers_disjoint u)
        (z.pos_mem _ _) (eq ▸ x.property))
    · exact congrArg Sum.inr (Subtype.ext e)

@[simp] lemma embed_pos (u : z.Key) (i : Fin (z.Len u)) :
    z.embed u (.inl i) = z.pos u i := rfl

@[simp] lemma embed_center (u : z.Key) (x : z.centers u) :
    z.embed u (.inr x) = x.val := rfl

structure Base (z : Board s I V n) (bottom : SimpleGraph V) : Prop where
  matching : ∀ x y z, bottom.Adj x y → bottom.Adj x z → y = z
  outside : ∀ u i y, ¬bottom.Adj (z.pos u i) y
  bip : Girth.TwoColors bottom z.paint
  cross : ∀ x y, bottom.Adj x y → z.owner x ≠ z.owner y

structure Works (z : Board s I V n) (d h : ℕ) where
  part : ∀ u, Piece.Result (z.spec u) s.r d h

namespace Works

variable {z} (w : z.Works d h) (bottom : SimpleGraph V)

/-- The graph includes all mapped incidences and the fixed interblock matching. -/
def graph : SimpleGraph V where
  Adj x y := bottom.Adj x y ∨ ∃ u, ((w.part u).graph.map (z.embed u)).Adj x y
  symm := by
    constructor
    rintro x y (e|⟨u,e⟩)
    · exact .inl e.symm
    · exact .inr ⟨u,e.symm⟩
  loopless := by
    constructor
    rintro x (e|⟨u,e⟩) <;> exact e.ne rfl

theorem adj (x y : V) : (w.graph bottom).Adj x y ↔
    bottom.Adj x y ∨ ∃ u, ((w.part u).graph.map (z.embed u)).Adj x y := Iff.rfl

theorem bottom_le : bottom ≤ w.graph bottom := fun _ _ e => .inl e

theorem part_le (u : z.Key) : (w.part u).graph.map (z.embed u) ≤ w.graph bottom :=
  fun _ _ e => .inr ⟨u,e⟩

theorem chain (u : z.Key) (i j : Fin (z.Len u)) (step : i.val+1 = j.val) :
    (w.graph bottom).Adj (z.pos u i) (z.pos u j) :=
  w.part_le bottom u (((w.part u).map_inner (z.embed u) i j).mpr ((w.part u).chain i j step))

theorem enter (u : z.Key) (x : V) (hx : z.entry u = some x) :
    (w.graph bottom).Adj x (z.front u) := by
  let c : z.centers u := ⟨x,z.entry_center hx⟩
  refine w.part_le bottom u (((w.part u).map_contact (z.embed u) c _).mpr ?_)
  exact (w.part u).enter c ((z.spec_entry _ c).mpr hx) _ rfl

theorem leave (u : z.Key) (x : V) (hx : z.exit u = some x) :
    (w.graph bottom).Adj (z.back u) x := by
  let c : z.centers u := ⟨x,z.exit_center hx⟩
  apply Adj.symm
  refine w.part_le bottom u (((w.part u).map_contact (z.embed u) c _).mpr ?_)
  apply (w.part u).leave c ((z.spec_exit _ c).mpr hx)
  change z.Len u-1+1=z.Len u
  have : 4 ≤ z.Len u := long z.d u
  omega

end Works

end LargeTransversals.Board

end

section

/-! # Internal exits, exceptional incidences and the interblock edge classification -/

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Plus Site Gadget

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n d h : ℕ}
    {z : Board s I V n}

lemma lone_end {u : z.Key} {y : V} (hy : y ∈ z.centers u) (one : z.lone u y = true) :
    z.entry u = some y ∨ z.exit u = some y := by
  rcases z.mem_centers.mp hy with (peg|e)|e
  · cases u <;> simp [lone,peg] at one
  · exact .inl e
  · exact .inr e

lemma terminal_exit_peg {t : Term s.k} {j : Place s} {y : V}
    (h : z.exit (z.strip (.inr t) j) = some y) : y ∈ z.pegs (.inr t) := by
  simp only [strip,exit] at h
  split at h
  · exact z.mem_pegs.mpr ⟨_,Option.some.inj h⟩
  · contradiction

namespace Works

variable (w : z.Works d h)

theorem part_cases (u : z.Key) (x y : V) (edge : ((w.part u).graph.map (z.embed u)).Adj x y) :
    (x ∈ z.bin u ∧ y ∈ z.bin u) ∨ (x ∈ z.bin u ∧ y ∈ z.centers u) ∨
      (x ∈ z.centers u ∧ y ∈ z.bin u) := by
  rcases ((w.part u).map_adj _ _ _).mp edge with
    ⟨i,j,_,rfl,rfl⟩ | ⟨c,i,_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
  · exact .inl ⟨z.pos_mem u i,z.pos_mem u j⟩
  · exact .inr (.inr ⟨c.property,z.pos_mem u i⟩)
  · exact .inr (.inl ⟨z.pos_mem u i,c.property⟩)

theorem leak (u : z.Key) (x : V) (_hx : x ∈ z.bin u) (y : V) (hy : y ∉ z.bin u)
    (edge : ((w.part u).graph.map (z.embed u)).Adj x y) : y ∈ z.centers u := by
  rcases w.part_cases u _ _ edge with h|h|h
  · exact False.elim (hy h.2)
  · exact h.2
  · exact False.elim (hy h.2)

theorem lone (u : z.Key) (x : V) (hx : x ∈ z.bin u) (y : V) (hy : y ∉ z.bin u)
    (edge : ((w.part u).graph.map (z.embed u)).Adj x y) (one : z.lone u y = true) :
    (x = z.front u ∧ z.entry u = some y) ∨ (x = z.back u ∧ z.exit u = some y) := by
  have cy := w.leak u x hx y hy edge
  let c : z.centers u := ⟨y,cy⟩
  obtain ⟨i,rfl⟩ := z.mem_bin.mp hx
  have hit : i ∈ (w.part u).contact c :=
    ((w.part u).map_contact (z.embed u) c i).mp edge.symm
  have unique : ((w.part u).contact c).card ≤ 1 := by
    rw [(w.part u).size, Piece.Spec.demand]
    exact (ite_eq_left one).le
  rcases lone_end cy one with e|e
  · refine .inl ⟨?_,e⟩
    unfold front
    apply congrArg (z.pos u)
    exact card_le_one.mp unique i hit _
      ((w.part u).enter c ((z.spec_entry u c).mpr e) _ rfl)
  · refine .inr ⟨?_,e⟩
    unfold back
    apply congrArg (z.pos u)
    apply card_le_one.mp unique i hit _
    apply (w.part u).leave c ((z.spec_exit u c).mpr e)
    change z.Len u-1+1 = z.Len u
    have : 4 ≤ z.Len u := long z.d u
    omega

variable {bottom : SimpleGraph V}

theorem external (base : z.Base bottom) (u : z.Key) (x : V) (hx : x ∈ z.bin u)
    (y : V) (hy : y ∉ z.bin u) (edge : (w.graph bottom).Adj x y) :
    (((w.part u).graph.map (z.embed u)).Adj x y ∧ y ∈ z.centers u) ∨
      ∃ v, x ∈ z.centers v ∧ y ∈ z.bin v ∧ ((w.part v).graph.map (z.embed v)).Adj x y := by
  rcases edge with e | ⟨v,e⟩
  · obtain ⟨i,rfl⟩ := z.mem_bin.mp hx
    exact False.elim (base.outside u i y e)
  by_cases eq : u=v
  · subst v
    exact .inl ⟨e,w.leak u x hx y hy e⟩
  have no : x ∉ z.bin v := fun h => eq (z.bins_equal hx h)
  rcases w.part_cases _ _ _ e with h|h|h
  · exact False.elim (no h.1)
  · exact False.elim (no h.1)
  · exact .inr ⟨v,h.1,h.2,e⟩

lemma cross_center {u : z.Key} {x y : V} (ne : z.owner x ≠ z.owner y)
    (e : ((w.part u).graph.map (z.embed u)).Adj x y)
    (hx : x ∈ z.bin u) (hy : y ∈ z.centers u) :
    ∃ t : Term s.k, x = z.front (z.strip (.inr t) 0) ∧ y = z.gap (z.L.anchor t.1) t.2 := by
  have own := z.bin_owner hx
  rcases z.center_cases hy with peg | ⟨v,j,b,eq⟩ | ⟨t,rfl,eq⟩
  · exact False.elim (ne (own.trans (z.peg_owner peg).symm))
  · exact False.elim (ne (by rw [own,b,eq,z.owner_orig]))
  · let u := z.strip (.inr t) 0
    have notpeg : y ∉ z.pegs (Site.block u) := fun h => ne (own.trans (z.peg_owner h).symm)
    have one : z.lone u y = true := decide_eq_true notpeg
    have outside : y ∉ z.bin u := fun h => Finset.disjoint_left.mp (z.centers_disjoint u) h hy
    refine ⟨t,?_,eq⟩
    rcases w.lone u x hx y outside e one with h | ⟨_,last⟩
    · exact h.1
    exact False.elim (notpeg (terminal_exit_peg last))

theorem crossing (bottom : SimpleGraph V) {x y : V} (ne : z.owner x ≠ z.owner y)
    (edge : (w.graph bottom).Adj x y) :
    bottom.Adj x y ∨ ∃ t : Term s.k,
      (x = z.front (z.strip (.inr t) 0) ∧ y = z.gap (z.L.anchor t.1) t.2) ∨
      (y = z.front (z.strip (.inr t) 0) ∧ x = z.gap (z.L.anchor t.1) t.2) := by
  rcases edge with e | ⟨u,e⟩
  · exact .inl e
  right
  rcases w.part_cases _ _ _ e with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact False.elim (ne ((z.bin_owner hx).trans (z.bin_owner hy).symm))
  · obtain ⟨t,h⟩ := w.cross_center ne e hx hy
    exact ⟨t,.inl h⟩
  · obtain ⟨t,h⟩ := w.cross_center ne.symm e.symm hy hx
    exact ⟨t,.inr h⟩

end Works

end LargeTransversals.Board

end

section

/-! # Portals and the possible exits from each kind of piece -/

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Plus Site Gadget

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n d h : ℕ}
    (z : Board s I V n)

/-- The two bypasses of an ordinary strip, or the one terminal attachment. -/
def portals : Block I s.k → Finset V
  | .inl e => {z.orig e (src special),z.orig e (dst special)}
  | .inr t => {z.gap (z.L.anchor t.1) t.2}

/-- Includes the padding pieces, all located at the designated terminal. -/
def bankAll (b : Block I s.k) : Finset V :=
  z.bank b ∪ (if b = Site.pad s.k then univ.biUnion (fun j => z.bin (z.spare j)) else ∅)

lemma in_bankAll {b : Block I s.k} {x : V} :
    x ∈ z.bankAll b ↔
      ∃ u : z.Key, Site.block u = b ∧ (∀ e a, u ≠ z.plain e a) ∧ x ∈ z.bin u := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj⟩ := z.bank_mem.mp h
      exact ⟨z.strip b j,rfl,by intro _ _ e; contradiction,hj⟩
    split at h
    next e =>
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      exact ⟨z.spare j,e.symm,by intro _ _ eq; contradiction,hj⟩
    next => contradiction
  · rintro ⟨u,rfl,kind,hx⟩
    rcases u with ⟨e,a⟩|(⟨b,j⟩|j)
    · exact False.elim (kind e a rfl)
    · exact mem_union_left _ (z.bank_mem.mpr ⟨j,hx⟩)
    · apply mem_union_right
      split
      · exact mem_biUnion.mpr ⟨j,mem_univ _,hx⟩
      · contradiction

lemma bank_sub (b : Block I s.k) : z.bank b ⊆ z.bankAll b := subset_union_left

lemma bankAll_owner {b : Block I s.k} {x : V} (hx : x ∈ z.bankAll b) : z.owner x = b := by
  obtain ⟨u,rfl,_,h⟩ := z.in_bankAll.mp hx
  exact z.bin_owner h

lemma portal_start (b : Block I s.k) : z.start b ∈ z.portals b := by
  cases b <;> simp [start,portals]

lemma portal_stop {b : Block I s.k} {y : V} (he : z.stop b = some y) : y ∈ z.portals b := by
  cases b with
  | inl e =>
    have eq : z.orig e (dst special) = y := Option.some.inj he
    simp [portals,← eq]
  | inr t => contradiction

lemma portal_card (e : Aux.V I) : (z.portals (.inl e)).card = 2 := by
  simp [portals,Gadget.ends_ne]

lemma terminal_portal_card (t : Term s.k) : (z.portals (.inr t)).card = 1 := by
  simp [portals]

lemma portal_not_peg {b : Block I s.k} {x : V} (hx : x ∈ z.portals b) :
    x ∉ z.pegs b := by
  cases b with
  | inl e =>
    simp only [portals,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [z.mem_pegs]
  | inr t =>
    simp only [portals,mem_singleton] at hx
    subst x
    simp [z.mem_pegs,gap]

lemma portal_not_bank {b : Block I s.k} {x : V} (hx : x ∈ z.portals b) :
    x ∉ z.bankAll b := by
  intro inside
  obtain ⟨u,hu,_,h⟩ := z.in_bankAll.mp inside
  cases b with
  | inl e =>
    simp only [portals,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [z.mem_bin] at h
  | inr t =>
    simp only [portals,mem_singleton] at hx
    have eq := z.bankAll_owner inside
    rw [hx,z.owner_gap] at eq
    contradiction

lemma enter_without_peg {u : z.Key} (kind : ∀ e a, u ≠ z.plain e a) {y : V}
    (hy : y ∉ z.pegs (Site.block u)) (he : z.entry u = some y) :
    u = z.strip (Site.block u) 0 ∧ y = z.start (Site.block u) := by
  rcases u with ⟨e,a⟩|(⟨b,j⟩|j)
  · exact False.elim (kind e a rfl)
  · simp only [entry,Option.some.injEq] at he
    split at he
    next h =>
      have eq : j = 0 := Fin.ext h
      subst j
      exact ⟨rfl,he.symm⟩
    next => exact False.elim (hy (z.mem_pegs.mpr ⟨_,he⟩))
  · contradiction

lemma exit_without_peg {u : z.Key} (kind : ∀ e a, u ≠ z.plain e a) {y : V}
    (hy : y ∉ z.pegs (Site.block u)) (he : z.exit u = some y) :
    u = z.strip (Site.block u) (Fin.last (10*s.r)) ∧ z.stop (Site.block u) = some y := by
  rcases u with ⟨e,a⟩|(⟨b,j⟩|j)
  · exact False.elim (kind e a rfl)
  · simp only [exit] at he
    split at he
    · exact False.elim (hy (z.mem_pegs.mpr ⟨_,Option.some.inj he⟩))
    next h =>
      have eq : j = Fin.last (10*s.r) := by
        apply Fin.ext
        change j.val = 10*s.r
        have : j.val < 10*s.r + 1 := j.isLt
        omega
      subst j
      exact ⟨rfl,he⟩
  · contradiction

omit [DecidableEq V] in
lemma no_loop (b : Block I s.k) : z.stop b ≠ some (z.start b) := by
  cases b with
  | inl e =>
    simp [stop,start,(Gadget.ends_ne special).symm]
  | inr t => simp [stop]

namespace Works

variable {z} (w : z.Works d h) {bottom : SimpleGraph V}

lemma local_exit (base : z.Base bottom) (u : z.Key) (kind : ∀ e a, u ≠ z.plain e a)
    (x : V) (hx : x ∈ z.bin u) (y : V) (hy : y ∉ z.bin u)
    (edge : (w.graph bottom).Adj x y) :
    ((w.part u).graph.map (z.embed u)).Adj x y ∧ y ∈ z.centers u := by
  rcases w.external base u x hx y hy edge with h|⟨v,hv,_⟩
  · exact h
  obtain ⟨_,_,plain,_⟩ := z.position_center hx hv
  exact False.elim (kind _ _ plain)

theorem bin_exit (base : z.Base bottom) (u : z.Key) (kind : ∀ e a, u ≠ z.plain e a)
    (x : V) (hx : x ∈ z.bin u) (y : V) (hy : y ∉ z.bin u)
    (edge : (w.graph bottom).Adj x y) :
    y ∈ z.pegs (Site.block u) ∪ z.portals (Site.block u) := by
  obtain ⟨_,hc⟩ := w.local_exit base u kind x hx y hy edge
  by_cases peg : y ∈ z.pegs (Site.block u)
  · exact mem_union_left _ peg
  apply mem_union_right
  rcases z.mem_centers.mp hc with (h|e)|e
  · contradiction
  · rw [(z.enter_without_peg kind peg e).2]
    exact z.portal_start _
  · exact z.portal_stop (z.exit_without_peg kind peg e).2

lemma portal_side (base : z.Base bottom) (b : Block I s.k) (y : V) (hy : y ∈ z.portals b)
    (x : V) (hx : x ∈ z.bankAll b) (edge : (w.graph bottom).Adj y x) :
    (x=z.front (z.strip b 0) ∧ y=z.start b) ∨
    (x=z.back (z.strip b (Fin.last (10*s.r))) ∧ z.stop b=some y) := by
  obtain ⟨u,hb,kind,hpos⟩ := z.in_bankAll.mp hx
  subst b
  have outside : y ∉ z.bin u := fun h => z.portal_not_bank hy
    (z.in_bankAll.mpr ⟨u,rfl,kind,h⟩)
  obtain ⟨edge,_⟩ := w.local_exit base u kind x hpos y outside edge.symm
  have free := z.portal_not_peg hy
  have one : z.lone u y = true := by
    rcases u with ⟨e,a⟩ | v
    · exact False.elim (kind e a rfl)
    · exact decide_eq_true free
  rcases w.lone u x hpos y outside edge one with ⟨hx,e⟩|⟨hx,e⟩
  · obtain ⟨eq,a⟩ := z.enter_without_peg kind free e
    exact .inl ⟨hx.trans (congrArg z.front eq),a⟩
  · obtain ⟨eq,a⟩ := z.exit_without_peg kind free e
    exact .inr ⟨hx.trans (congrArg z.back eq),a⟩

theorem single_port (base : z.Base bottom) (b : Block I s.k) (y : V) (hy : y ∈ z.portals b)
    (x : V) (hx : x ∈ z.bankAll b) (a : V) (ha : a ∈ z.bankAll b)
    (e₁ : (w.graph bottom).Adj y x) (e₂ : (w.graph bottom).Adj y a) : x = a := by
  rcases w.portal_side base b y hy x hx e₁ with ⟨p,m⟩|⟨p,m⟩ <;>
    rcases w.portal_side base b y hy a ha e₂ with ⟨q,n⟩|⟨q,n⟩
  · exact p.trans q.symm
  · exact False.elim (z.no_loop b (m ▸ n))
  · exact False.elim (z.no_loop b (n ▸ m))
  · exact p.trans q.symm

lemma nonpositions (base : z.Base bottom) {x y : V} (same : z.owner x = z.owner y)
    (hx : ∀ u, x ∉ z.bin u) (hy : ∀ u, y ∉ z.bin u) : ¬(w.graph bottom).Adj x y := by
  rintro (e|⟨u,e⟩)
  · exact base.cross x y e same
  rcases w.part_cases _ _ _ e with h|h|h
  · exact hx _ h.1
  · exact hx _ h.1
  · exact hy _ h.2

theorem old_independent (base : z.Base bottom) (e : Aux.V I) (i j : Node) :
    ¬ (w.graph bottom).Adj (z.orig e i) (z.orig e j) :=
  w.nonpositions base (by simp) (by simp [z.mem_bin]) (by simp [z.mem_bin])

theorem mark_forced (base : z.Base bottom) (e : Aux.V I) (x : V)
    (hx : x ∈ z.room e special) (edge : (w.graph bottom).Adj x (z.orig e (src special))) :
    x = (z.cell e).mark := by
  rw [z.room_special] at hx
  rcases mem_union.mp hx with peg|bank
  · obtain ⟨i,rfl⟩ := z.mem_pegs.mp peg
    exact False.elim (w.nonpositions base (by simp) (by simp [z.mem_bin])
      (by simp [z.mem_bin]) edge)
  · have portal : z.orig e (src special) ∈ z.portals (.inl e) := by simp [portals]
    let u := z.strip (.inl e) 0
    have entry : z.entry u = some (z.orig e (src special)) := by simp [u,strip,entry,start]
    exact w.single_port base (.inl e) _ portal x (z.bank_sub _ bank)
      (z.front u) (z.bank_sub _ (z.bank_mem.mpr ⟨0,z.front_mem _⟩)) edge.symm
      (w.enter bottom u _ entry)

theorem plain_exit (base : z.Base bottom) (e : Aux.V I) (a : Ordinary)
    (x : V) (hx : x ∈ z.bin (z.plain e a)) (y : V) (hy : y ∉ z.bin (z.plain e a))
    (edge : (w.graph bottom).Adj x y) :
    y = z.orig e (src a.val) ∨ y = z.orig e (dst a.val) ∨ y ∈ z.pegs (.inl e) ∨
      ∃ t : Term s.k, e=z.L.anchor t.1 ∧ x=z.gap e t.2 ∧
        y=z.front (z.strip (.inr t) 0) := by
  rcases w.external base _ x hx y hy edge with ⟨_,hc⟩|⟨v,hv,inV,adj⟩
  · rcases z.mem_centers.mp hc with (h|e')|e'
    · exact .inr (.inr (.inl h))
    · exact .inl (Option.some.inj e').symm
    · exact .inr (.inl (Option.some.inj e').symm)
  · obtain ⟨t,rfl,eq,atGap⟩ := z.position_center hx hv
    have et : e = z.L.anchor t.1 := congrArg Prod.fst (Sum.inl.inj eq)
    have ne : z.owner y ≠ z.owner x := by
      rw [z.bin_owner inV,z.bin_owner hx,z.block_strip,z.block_plain]
      simp
    obtain ⟨t',front,atGap'⟩ := w.cross_center ne adj.symm inV hv
    have anchor : e=z.L.anchor t'.1 := et.trans (z.gap_eq.mp (atGap.symm.trans atGap')).1
    exact .inr (.inr (.inr ⟨t',anchor,by rw [atGap',anchor],front⟩))

end Works

end LargeTransversals.Board

end

section

/-! # Degrees and connectivity inside every surviving block -/

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Plus Site Gadget Connectivity

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n d h : ℕ}
    (z : Board s I V n)

/-- A full list of incidences to a center of the same block. -/
structure Served (z : Board s I V n) (u : z.Key) (x : V) : Prop where
  center : x ∈ z.centers u
  many : z.lone u x = false
  owner : z.owner x = Site.block u

lemma serve_peg {u : z.Key} {x : V} (hx : x ∈ z.pegs (Site.block u)) : z.Served u x := by
  refine ⟨z.peg_center hx,?_,z.peg_owner hx⟩
  cases u <;> simp [lone,hx]

lemma serve_orig (e : Aux.V I) (i : Node) : ∃ u, z.Served u (z.orig e i) := by
  obtain ⟨a,ne,eq⟩ := Gadget.adjacent i
  let u := z.plain e ⟨a,ne⟩
  refine ⟨u,?_,rfl,by rw [z.owner_orig]; rfl⟩
  rcases eq with eq|eq
  · apply z.entry_center
    change some (z.orig e (src a)) = _
    rw [eq]
  · apply z.exit_center
    change some (z.orig e (dst a)) = _
    rw [eq]

theorem positions_or_served (x : V) :
    (∃ u i, x = z.pos u i) ∨ ∃ u, z.Served u x := by
  refine z.cases_pos (P := fun v => (∃ u i, v = z.pos u i) ∨ ∃ u, z.Served u v) x (fun e i => .inr (z.serve_orig e i)) ?_ (fun u i => .inl ⟨u,i,rfl⟩)
  exact fun b j => .inr ⟨z.strip b 0,z.serve_peg (z.peg_mem b j)⟩

lemma live_peg (b : Block I s.k) (S : Finset V) (small : S.card < s.r) :
    ∃ x ∈ z.pegs b, x ∉ S := by
  apply exists_mem_notMem_of_card_lt_card
  rw [z.peg_size]
  omega

namespace Works

variable {z} (w : z.Works d h) (bottom : SimpleGraph V)

theorem degree (x : V) : ∃ N : Finset V, d ≤ N.card ∧ ∀ y ∈ N, (w.graph bottom).Adj x y := by
  rcases z.positions_or_served x with ⟨u,i,rfl⟩ | ⟨u,serv⟩
  · exact (w.part u).degree_image (z.embed u) (w.part_le bottom u) i
  · let c : z.centers u := ⟨x,serv.center⟩
    obtain ⟨N,count,sub⟩ := (w.part u).center_image (z.embed u) (w.part_le bottom u) c
    refine ⟨N,?_,sub⟩
    rw [count]
    change d ≤ if z.lone u x then 1 else d
    simp [serv.many]

lemma living_neighbor (hd : s.r ≤ d) (S : Finset V) (small : S.card < s.r)
    {u : z.Key} {x : V} (serv : z.Served u x) :
    ∃ i, z.pos u i ∉ S ∧ (w.graph bottom).Adj x (z.pos u i) := by
  let c : z.centers u := ⟨x,serv.center⟩
  have count : S.card < (z.spec u).demand d c := by
    change S.card < if z.lone u x then 1 else d
    simp [serv.many]
    omega
  obtain ⟨i,hi,live⟩ := (w.part u).live_contact (z.embed u) c S count
  exact ⟨i,live,w.part_le bottom u (((w.part u).map_contact (z.embed u) c i).mpr hi)⟩

lemma to_peg (hd : s.r ≤ d) (S : Finset V) (small : S.card < s.r)
    (u : z.Key) (i : Fin (z.Len u)) (hi : z.pos u i ∉ S)
    (x : V) (hx : x ∈ z.pegs (Site.block u)) (alive : x ∉ S) :
    (rest (w.graph bottom) S).Reachable ⟨z.pos u i,hi⟩ ⟨x,alive⟩ := by
  obtain ⟨j,hj,e⟩ := w.living_neighbor bottom hd S small (z.serve_peg hx)
  have step : (rest (w.graph bottom) S).Adj ⟨x,alive⟩ ⟨z.pos u j,hj⟩ := e
  exact ((w.part u).reachable (z.embed u) (w.part_le bottom u) S small i j hi hj).trans
    step.symm.reachable

lemma any_to_peg (hd : s.r ≤ d) (S : Finset V) (small : S.card < s.r)
    (v : {x // x ∉ S}) (x : V) (hx : x ∈ z.pegs (z.owner v.val)) (alive : x ∉ S) :
    (rest (w.graph bottom) S).Reachable v ⟨x,alive⟩ := by
  rcases v with ⟨v,hv⟩
  change x ∈ z.pegs (z.owner v) at hx
  rcases z.positions_or_served v with ⟨u,i,rfl⟩ | ⟨u,serv⟩
  · rw [z.owner_pos] at hx
    exact w.to_peg bottom hd S small u i hv x hx alive
  · rw [serv.owner] at hx
    obtain ⟨i,hi,e⟩ := w.living_neighbor bottom hd S small serv
    have step : (rest (w.graph bottom) S).Adj ⟨v,hv⟩ ⟨z.pos u i,hi⟩ := e
    exact step.reachable.trans (w.to_peg bottom hd S small u i hi x hx alive)

theorem connected (hd : s.r ≤ d) (S : Finset V) (small : S.card < s.r)
    (x y : {v // v ∉ S}) (eq : z.owner x.val = z.owner y.val) :
    (rest (w.graph bottom) S).Reachable x y := by
  obtain ⟨p,hp,alive⟩ := z.live_peg (z.owner x.val) S small
  have x_to := w.any_to_peg bottom hd S small x p hp alive
  rw [eq] at hp
  exact x_to.trans (w.any_to_peg bottom hd S small y p hp alive).symm

end Works

end LargeTransversals.Board

end

section

/-! # Realizing every local specification on a board -/

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Plus Site Gadget

variable {s : Scale} {I V : Type} [DecidableEq I] {n d h : ℕ}
    (z : Board s I V n)

lemma start_color (b : Block I s.k) : z.paint (z.start b) ≠ initial (s:=s) b := by
  cases b with
  | inl e =>
    rw [start,z.paint_orig]
    exact (by decide : shade (src special) ≠ false)
  | inr t => simp [start,initial]

lemma stop_color (b : Block I s.k) (x : V) (e : z.stop b = some x) :
    z.paint x = initial (s:=s) b := by
  cases b with
  | inl v =>
    have eq : z.orig v (dst special) = x := Option.some.inj e
    rw [← eq,z.paint_orig]
    rfl
  | inr => contradiction

lemma entry_color (u : z.Key) (x : V) (e : z.entry u = some x) :
    z.paint x ≠ Site.first u := by
  rcases u with ⟨v,i⟩| (⟨b,j⟩|l)
  · have eq : z.orig v (src i.val) = x := Option.some.inj e
    rw [← eq]
    simp [first]
  · simp only [entry,Option.some.injEq] at e
    rw [Site.first]
    split at e
    next zero =>
      rw [← e,zero]
      exact z.start_color b
    next nonzero =>
      rw [← e,z.paint_peg]
      unfold tone
      simp only
      split_ifs <;> first | omega | simp
  · contradiction

lemma exit_color (u : z.Key) (x : V) (e : z.exit u = some x) :
    z.paint x = Site.first u := by
  rcases u with ⟨v,i⟩| (⟨b,j⟩|l)
  · have eq : z.orig v (dst i.val) = x := Option.some.inj e
    rw [← eq,z.paint_orig]
    exact Bool.eq_not_iff.mpr (Gadget.proper _).symm
  · simp only [exit] at e
    rw [Site.first]
    split at e
    · rw [← Option.some.inj e,z.paint_peg]
    next last =>
      have endj : j.val = 10*s.r := by have := j.isLt; unfold Place at j; omega
      rw [z.stop_color _ _ e,endj,tone,ite_eq_left (by omega)]
  · contradiction

lemma live_even (even : s.D%2 = 0) (u : z.Key) (odd : z.Len u % 2 ≠ 0) :
    z.entry u = none ∧ z.exit u = none := by
  rcases u with ⟨v,i⟩| (⟨b,j⟩|l)
  · change sizeOfEdge s i.val % 2 ≠ 0 at odd
    unfold sizeOfEdge at odd
    split at odd
    · unfold heavySize at odd
      rw [Nat.mul_assoc] at odd
      omega
    · contradiction
  · cases b with
    | inl e => exact False.elim (odd (z.d.even j))
    | inr t =>
      change 50*s.k*s.W % 2 ≠ 0 at odd
      rw [Nat.mul_assoc] at odd
      omega
  · exact ⟨rfl,rfl⟩

variable [DecidableEq V]

theorem valid (even : s.D%2 = 0) (u : z.Key) : (z.spec u).Valid := by
  constructor
  · intro x hx
    exact z.entry_color u x.val ((z.spec_entry _ _).mp hx)
  · intro x hx
    have e := (z.spec_exit _ _).mp hx
    have ev : z.Len u % 2 = 0 := by
      by_contra odd
      have none := (z.live_even even u odd).2
      rw [none] at e
      contradiction
    have many : 4 ≤ z.Len u := long z.d u
    have ne : (z.Len u - 1)%2 ≠ 0 := by omega
    change z.paint x.val ≠ (if (z.Len u-1)%2 = 0 then Site.first u else !(Site.first u))
    rw [z.exit_color _ _ e,ite_eq_right ne]
    simp
  · intro odd
    rw [spec_entry_none,spec_exit_none]
    exact z.live_even even u odd

lemma num_centers (u : z.Key) : Fintype.card ↥(z.centers u) ≤ 10*s.r+2 := by
  have bound (o : Option V) : o.toFinset.card ≤ 1 := by cases o <;> simp
  rw [Fintype.card_coe,centers]
  have first := (card_union_le _ _).trans
    (Nat.add_le_add (z.peg_size (Site.block u)).le (bound (z.entry u)))
  have fits := (card_union_le _ _).trans (Nat.add_le_add first (bound (z.exit u)))
  exact fits

theorem dense (even : s.D%2=0) (bound : s.r ≤ s.D/2) :
    Nonempty (z.Works (s.D/2) 0) :=
  ⟨⟨fun u => Classical.choice
    (Piece.dense (z.spec u) (z.valid even u) s.dpos (enough z.d u) bound)⟩⟩

theorem sparse (even : s.D%2=0) (hd : max 3 s.r ≤ d) (hh : 4 ≤ h) (ev : h%2=0)
    (size : 10^6*s.r^2*(d-1)^(h-3) ≤ s.D) : Nonempty (z.Works d h) :=
  ⟨⟨fun u => Classical.choice
    (Piece.sparse (z.spec u) (z.valid even u) s.rpos hd hh ev (z.num_centers u)
      (size.trans (enough z.d u)))⟩⟩

end LargeTransversals.Board

end

section

/-! # Global coloring and girth after pasting the board -/

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Plus Site Gadget

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V]
    {n d h : ℕ} {z : Board s I V n} {bottom : SimpleGraph V}

lemma center_owner {u : z.Key} {x : V} (hx : x ∈ z.centers u) :
    z.owner x = Site.block u ∨
      ∃ t : Term s.k, u = z.strip (.inr t) 0 ∧ x = z.gap (z.L.anchor t.1) t.2 := by
  rcases z.center_cases hx with h|⟨e,i,h,rfl⟩|h
  · exact .inl (z.peg_owner h)
  · exact .inl ((z.owner_orig e i).trans h.symm)
  · exact .inr h

lemma Base.no_centers (base : z.Base bottom) {u : z.Key} {x y : V}
    (hx : x ∈ z.centers u) (hy : y ∈ z.centers u) : ¬bottom.Adj x y := by
  intro e
  rcases center_owner hx with a|⟨t,_,rfl⟩
  · rcases center_owner hy with b|⟨t,_,rfl⟩
    · exact base.cross _ _ e (a.trans b.symm)
    · exact base.outside _ _ _ e.symm
  · exact base.outside _ _ _ e

lemma other_terminal_center {t : Term s.k} {x : V}
    (hx : x ∈ z.centers (z.strip (.inr t) 0))
    (ne : x ≠ z.gap (z.L.anchor t.1) t.2) : z.owner x = .inr t := by
  rcases center_owner hx with own|⟨v,eq,rfl⟩
  · exact own
  · have same : t = v := by simpa [strip] using eq
    subst v
    contradiction

lemma plain_center {e : Aux.V I} {a : Ordinary} {x : V}
    (hx : x ∈ z.centers (z.plain e a)) : z.owner x = .inl e := by
  rcases center_owner hx with own|⟨t,eq,_⟩
  · exact own
  · contradiction

lemma embed_color (z : Board s I V n) (u : z.Key) (a : Fin (z.Len u) ⊕ ↥(z.centers u)) :
    z.paint (z.embed u a) = Sum.elim (z.spec u).color (z.spec u).shade a := by
  cases a with
  | inl i => exact z.paint_pos _ _
  | inr => rfl

namespace Works

variable (w : z.Works d h)

lemma part_independent {u v : z.Key} {x y : V}
    (hx : x ∈ z.centers u) (hy : y ∈ z.centers u)
    (inV : x ∈ z.bin v) (other : y ∈ z.bin v ∨ y ∈ z.centers v)
    (ne : x ≠ y) : False := by
  obtain ⟨t,rfl,rfl,rfl⟩ := z.position_center inV hx
  have a := other_terminal_center hy ne.symm
  have b : z.owner y = .inl (z.L.anchor t.1) := by
    rcases other with h|h
    · exact z.bin_owner h
    · exact plain_center h
  have := a.symm.trans b
  contradiction

theorem centers_independent (base : z.Base bottom) {u : z.Key} {x y : V}
    (hx : x ∈ z.centers u) (hy : y ∈ z.centers u) : ¬(w.graph bottom).Adj x y := by
  rintro (e|⟨v,e⟩)
  · exact base.no_centers hx hy e
  rcases w.part_cases _ _ _ e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact part_independent hx hy a (.inl b) e.ne
  · exact part_independent hx hy a (.inr b) e.ne
  · exact part_independent hy hx b (.inr a) e.ne.symm

theorem bip (base : z.Base bottom) : Girth.TwoColors (w.graph bottom) z.paint := by
  rintro x y (e|⟨u,e⟩)
  · exact base.bip _ _ e
  obtain ⟨i,j,adj,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp e
  rw [z.embed_color,z.embed_color]
  exact (w.part u).proper _ _ adj

end Works

variable [Fintype I]

/-- Use ordinary keys before all terminal keys. The particular order
within each of these two groups is immaterial. -/
noncomputable def priority (z : Board s I V n) (u : z.Key) : ℕ :=
  match Site.block u with
  | .inl _ => ((Fintype.equivFin z.Key) u).val + 1
  | .inr _ => Fintype.card z.Key + ((Fintype.equivFin z.Key) u).val + 1

omit [DecidableEq V] in
lemma priority_pos (z : Board s I V n) (u : z.Key) : 0 < z.priority u := by
  unfold priority
  split <;> omega

omit [DecidableEq V] in
lemma priority_inj (z : Board s I V n) : Function.Injective z.priority := by
  intro u v eq
  apply (Fintype.equivFin z.Key).injective
  apply Fin.ext
  have := (Fintype.equivFin z.Key u).isLt
  have := (Fintype.equivFin z.Key v).isLt
  unfold priority at eq
  split at eq <;> split at eq <;> omega

lemma priority_lt {u v : z.Key} {x : V} (hx : x ∈ z.bin u) (hc : x ∈ z.centers v) :
    z.priority u < z.priority v := by
  obtain ⟨t,rfl,rfl,_⟩ := z.position_center hx hc
  have := (Fintype.equivFin z.Key (z.plain (z.L.anchor t.1) seam)).isLt
  simp only [priority,block_strip,block_plain]
  omega

namespace Works

variable (w : z.Works d h)

lemma unused {u v : z.Key} (lt : z.priority v < z.priority u)
    (i : Fin (z.Len u)) (y : V) :
    ¬ ((w.part v).graph.map (z.embed v)).Adj (z.pos u i) y := by
  intro e
  have out : z.pos u i ∉ z.bin v := by
    intro inside
    exact lt.ne (congrArg z.priority (z.bins_equal inside (z.pos_mem u i)))
  rcases w.part_cases v _ _ e with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact out h
  · exact out h
  · exact lt.asymm (priority_lt (z.pos_mem _ _) h)

theorem paste (base : z.Base bottom) :
    Piece.Paste (w.graph bottom) bottom w.part z.embed z.priority where
  positive := z.priority_pos
  inj := z.priority_inj
  matching := base.matching
  cover := fun _ _ e => e
  base := base.outside
  earlier := fun _ i _ lt y => w.unused lt i y
  independent := fun _ x y => w.centers_independent base x.property y.property

noncomputable def pieces (base : z.Base bottom) : Girth.Pieces (w.graph bottom) h :=
  (w.paste base).pieces

theorem girth (base : z.Base bottom) (ev : h%2 = 0) :
    Girth.AtLeast (w.graph bottom) h := (w.pieces base).girth (w.bip base) ev

end Works
end LargeTransversals.Board

end
