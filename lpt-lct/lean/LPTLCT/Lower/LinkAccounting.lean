module

public import LPTLCT.Lower.Buses

@[expose] public section

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Slot allocation for the external edges

Layer j reserves eight consecutive pegs of each ordinary block.
For each of its four visits the odd peg is a departure and the
even peg is an arrival. Terminal links use only later pegs, except
for the two attachments which are actual tile entrances.
-/

variable {s : Scale}

def rankVisit (p : Gadget.Visit) := 2 * p.1.toNat + p.2.toNat

lemma rank_small : ∀ p, rankVisit p < 4 := by decide

lemma rank_inj : Function.Injective rankVisit := by
  intro p q
  exact (by decide : ∀ p q, rankVisit p = rankVisit q → p = q) p q

lemma bit_small : ∀ b : Bool, b.toNat ≤ 1 := by decide

def layerPeg (j : Fin s.r) (p : Gadget.Visit) (b : Bool) : Peg s :=
  ⟨8*j.val + 2*rankVisit p + b.toNat, by
    have := rank_small p
    have := bit_small b
    omega⟩

def satPeg (s : Scale) : Peg s :=
  ⟨8*s.r, by have := s.rpos; omega⟩

def termPeg (t : Term s.k) (j : Fin (s.r-1)) : Peg s :=
  ⟨8*s.r + 2*j.val + t.2.toNat,by have := bit_small t.2; omega⟩

lemma layer_reserve (j : Fin s.r) (p : Gadget.Visit) (b : Bool) :
    (layerPeg j p b).val < 8*s.r := by
  change 8*j.val + 2*rankVisit p + b.toNat < _
  have := rank_small p
  have := bit_small b
  omega

lemma layer_ne_sat (j : Fin s.r) (p : Gadget.Visit) (b : Bool) : layerPeg j p b ≠ satPeg s :=
  fun h => (layer_reserve j p b).ne (congrArg Fin.val h)

lemma layer_unique {j k : Fin s.r} {p q : Gadget.Visit} {a b : Bool}
    (eq : layerPeg j p a = layerPeg k q b) : j=k ∧ p=q ∧ a=b := by
  have h : 8*j.val + 2*rankVisit p + a.toNat = 8*k.val + 2*rankVisit q + b.toNat :=
    congrArg Fin.val eq
  have := rank_small p
  have := rank_small q
  have := bit_small a
  have := bit_small b
  exact ⟨Fin.ext (by omega),rank_inj (by omega),
    (by decide : ∀ x y : Bool, x.toNat = y.toNat → x = y) a b (by omega)⟩

lemma term_unique (t : Term s.k) {i j : Fin (s.r-1)}
    (eq : termPeg (s:=s) t i = termPeg t j) : i=j := by
  have h : 8*s.r + 2*i.val + t.2.toNat = 8*s.r + 2*j.val + t.2.toNat :=
    congrArg Fin.val eq
  exact Fin.ext (by omega)

variable {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

/-- A contact in an ordinary row, indexed by its current visit. -/
def socket (e : Aux.V I) (p : Gadget.Visit) (out : Bool) : Option (Fin s.r) → V
  | none => z.orig e (if out then outPort p else inPort p)
  | some j => z.peg (.inl e) (layerPeg j p out)

def port (out : Bool) (a : Aux.Edge I s.r) : V :=
  z.socket a.2.2.1.val (Tour.slot a.1 a.2.2) out a.2.1

def left : Link I s.r s.k → V
  | .inl a => z.port true a
  | .inr (t,none) => z.front (z.strip (.inr t) 0)
  | .inr (t,some j) => z.peg (.inr t) (termPeg t j)

def right : Link I s.r s.k → V
  | .inl a => z.port false (Aux.join_perm z.P a)
  | .inr (t,none) => z.gap (z.L.anchor t.1) t.2
  | .inr (t,some j) => z.peg (.inl (z.L.sat t j)) (satPeg s)

@[simp] lemma left_tour (i : I) (a : Aux.Visit i) :
    z.left (Census.tour i a) = z.orig a.1.val (outPort (Tour.slot i a)) := rfl

@[simp] lemma right_tour (i : I) (a : Aux.Visit i) :
    z.right (Census.tour i a) =
      z.orig (z.P i none a).1.val (inPort (Tour.slot i (z.P i none a))) := rfl

@[simp] lemma left_attachment (t : Term s.k) :
    z.left (Census.attachment t) = z.front (z.strip (.inr t) 0) := rfl

@[simp] lemma right_attachment (t : Term s.k) :
    z.right (Census.attachment t) = z.gap (z.L.anchor t.1) t.2 := rfl

lemma left_layer (i : I) (j : Fin s.r) (a : Aux.Visit i) :
    z.left (.inl ⟨i,some j,a⟩) = z.peg (.inl a.1.val) (layerPeg j (Tour.slot i a) true) :=
  rfl

lemma right_layer (i : I) (j : Fin s.r) (a : Aux.Visit i) :
    z.right (.inl ⟨i,some j,a⟩) = z.peg (.inl (z.P i (some j) a).1.val)
      (layerPeg j (Tour.slot i (z.P i (some j) a)) false) :=
  rfl

lemma left_sat (t : Term s.k) (j : Fin (s.r-1)) :
    z.left (.inr (t,some j)) = z.peg (.inr t) (termPeg t j) := rfl

lemma right_sat (t : Term s.k) (j : Fin (s.r-1)) :
    z.right (.inr (t,some j)) = z.peg (.inl (z.L.sat t j)) (satPeg s) := rfl

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Injectivity of the ordinary row contacts -/

lemma node_port_unique : ∀ (p q : Gadget.Visit) (a b : Bool),
    (if a then outPort p else inPort p) = (if b then outPort q else inPort q) →
      p = q ∧ a = b := by decide

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

lemma socket_unique {e f : Aux.V I} {p q : Gadget.Visit} {a b : Bool}
    {j k : Option (Fin s.r)} (eq : z.socket e p a j = z.socket f q b k) :
    e=f ∧ p=q ∧ a=b ∧ j=k := by
  cases j with
  | none =>
    cases k with
    | none =>
      obtain ⟨same,h⟩ := z.orig_eq.mp eq
      obtain ⟨hp,ha⟩ := node_port_unique p q a b h
      exact ⟨same,hp,ha,rfl⟩
    | some _ => exact (z.orig_ne_peg _ _ _ _ eq).elim
  | some j =>
    cases k with
    | none => exact (z.peg_ne_orig _ _ _ _ eq).elim
    | some k =>
      obtain ⟨same,h⟩ := z.peg_eq.mp eq
      obtain ⟨hj,hp,ha⟩ := layer_unique h
      exact ⟨Sum.inl.inj same,hp,ha,congrArg some hj⟩

lemma port_unique {l m : Aux.Edge I s.r} {a b : Bool} (eq : z.port a l = z.port b m) :
    l = m ∧ a = b := by
  rcases l with ⟨i,j,x⟩
  rcases m with ⟨k,u,y⟩
  obtain ⟨e,p,same,jk⟩ := z.socket_unique eq
  have coords : (⟨i,x⟩ : Σ i : I, Aux.Visit i) = ⟨k,y⟩ :=
    (Tour.coordinates I).injective (Prod.ext e p)
  obtain rfl : i = k := congrArg Sigma.fst coords
  obtain rfl : x = y := by simpa using coords
  have : j = u := jk
  subst u
  exact ⟨rfl,same⟩

lemma port_inj (a : Bool) : Function.Injective (z.port a) :=
  fun _ _ h => (z.port_unique h).1

lemma owner_port (a : Bool) (l : Aux.Edge I s.r) :
    z.owner (z.port a l) = .inl l.2.2.1.val := by
  rcases l with ⟨i,_|j,x⟩
  · exact z.owner_orig _ _
  · exact z.owner_peg _ _

lemma port_disjoint (a : Bool) (l : Aux.Edge I s.r) (u : z.Key) (x : Fin (z.Len u)) :
    z.port a l ≠ z.pos u x := by
  rcases l with ⟨i,_|j,b⟩
  · exact z.orig_ne_pos _ _ _ _
  · exact z.peg_ne_pos _ _ _ _

lemma port_ne_sat (a : Bool) (l : Aux.Edge I s.r) (e : Aux.V I) :
    z.port a l ≠ z.peg (.inl e) (satPeg s) := by
  rcases l with ⟨i,_|j,b⟩
  · exact z.orig_ne_peg _ _ _ _
  intro eq
  exact layer_ne_sat j (Tour.slot i b) a (z.peg_eq.mp eq).2

lemma leftOwner (l : Link I s.r s.k) : z.owner (z.left l) = (Plus.network z.P z.L).left l := by
  rcases l with a|⟨t,_|j⟩
  · exact z.owner_port true a
  · exact z.owner_front _
  · exact z.owner_peg _ _

lemma rightOwner (l : Link I s.r s.k) : z.owner (z.right l) = (Plus.network z.P z.L).right l := by
  rcases l with a|⟨t,_|j⟩
  · exact z.owner_port false (Aux.join_perm z.P a)
  · exact z.owner_gap _ _
  · exact z.owner_peg _ _

lemma outer_cross (good : Plus.Good z.P z.L s.len) (l : Link I s.r s.k) :
    z.owner (z.left l) ≠ z.owner (z.right l) := by
  rw [z.leftOwner,z.rightOwner]
  exact Aux.no_loop good.clear (by have := s.length_lower; omega) _

lemma left_ordinary (a : Aux.Edge I s.r) (i : Term s.k × Option (Fin (s.r-1))) :
    z.left (.inl a) ≠ z.left (.inr i) := by
  intro eq
  have hh := congrArg z.owner eq
  rw [z.leftOwner,z.leftOwner] at hh
  change Sum.inl a.2.2.1.val = (Sum.inr i.1 : Block I s.k) at hh
  contradiction

lemma right_ordinary (a : Aux.Edge I s.r) (i : Term s.k × Option (Fin (s.r-1))) :
    z.right (.inl a) ≠ z.right (.inr i) := by
  rcases i with ⟨t,_|j⟩
  · exact z.port_disjoint _ _ _ _
  · exact z.port_ne_sat _ _ _

lemma row_ne_terminal (l : Aux.Edge I s.r) (i : Term s.k × Option (Fin (s.r-1))) :
    z.left (.inl l) ≠ z.right (.inr i) := by
  rcases i with ⟨t,_|j⟩
  · exact z.port_disjoint _ _ _ _
  · exact z.port_ne_sat _ _ _

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## The external contacts form a matching -/

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

lemma left_terminal {i j : Term s.k × Option (Fin (s.r-1))}
    (eq : z.left (.inr i) = z.left (.inr j)) : i = j := by
  rcases i with ⟨t,i⟩
  rcases j with ⟨u,j⟩
  have owner := congrArg z.owner eq
  rw [z.leftOwner,z.leftOwner] at owner
  have same : t=u := Sum.inr.inj owner
  subst u
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (z.pos_ne_peg _ _ _ _ eq).elim
  | some i =>
    cases j with
    | none => exact (z.peg_ne_pos _ _ _ _ eq).elim
    | some j =>
      have sameIndex := term_unique t (z.peg_eq.mp eq).2
      rw [sameIndex]

lemma right_terminal {i j : Term s.k × Option (Fin (s.r-1))}
    (eq : z.right (.inr i) = z.right (.inr j)) : i = j := by
  rcases i with ⟨t,i⟩
  rcases j with ⟨u,j⟩
  have owner := congrArg z.owner eq
  rw [z.rightOwner,z.rightOwner] at owner
  have same : z.L.target t i = z.L.target u j := Sum.inl.inj owner
  cases i with
  | some i =>
    obtain ⟨ht,hj⟩ := z.L.sat_unique (i:=i) same
    exact Prod.ext ht hj
  | none =>
    cases j with
    | some j => exact (z.L.other u j t.1 same.symm).elim
    | none =>
      have index := z.L.number_eq same
      have parity : t.2 = u.2 := (z.gap_eq.mp eq).2
      exact Prod.ext (Prod.ext index parity) rfl

theorem left_inj : Function.Injective z.left := by
  rintro (l|l) (m|m) eq
  · exact congrArg Sum.inl (z.port_inj true eq)
  · exact (z.left_ordinary _ _ eq).elim
  · exact (z.left_ordinary _ _ eq.symm).elim
  · exact congrArg Sum.inr (z.left_terminal eq)

theorem right_inj : Function.Injective z.right := by
  rintro (l|l) (m|m) eq
  · exact congrArg Sum.inl ((Aux.join_perm z.P).injective (z.port_inj false eq))
  · exact (z.right_ordinary _ _ eq).elim
  · exact (z.right_ordinary _ _ eq.symm).elim
  · exact congrArg Sum.inr (z.right_terminal eq)

theorem apart (l m : Link I s.r s.k) : z.left l ≠ z.right m := by
  intro eq
  rcases l with a|t
  · rcases m with b|u
    · have no : true = false := (z.port_unique eq).2
      contradiction
    · exact z.row_ne_terminal a u eq
  · have h := congrArg z.owner eq
    rw [z.leftOwner,z.rightOwner] at h
    obtain ⟨e,he⟩ := Census.right_ordinary z.P z.L m
    rw [he] at h
    change Sum.inr t.1 = (Sum.inl e : Block I s.k) at h
    contradiction

theorem onlyTour (e : Aux.V I) (a : Node) (l : Link I s.r s.k)
    (hit : z.left l = z.orig e a ∨ z.right l = z.orig e a) :
    ∃ i b, l = Census.tour i b := by
  rcases l with ⟨i,_|j,b⟩ | ⟨t,_|j⟩
  · exact ⟨i,b,rfl⟩
  · rw [z.left_layer,z.right_layer] at hit
    exact (hit.elim (z.peg_ne_orig _ _ _ _) (z.peg_ne_orig _ _ _ _)).elim
  · exact (hit.elim (z.pos_ne_orig _ _ _ _) (z.pos_ne_orig _ _ _ _)).elim
  · rw [z.left_sat,z.right_sat] at hit
    exact (hit.elim (z.peg_ne_orig _ _ _ _) (z.peg_ne_orig _ _ _ _)).elim

variable [DecidableEq V]

lemma nonTour_left (l : Link I s.r s.k) (h : Census.isNonTour l) :
    z.left l ∈ z.pegs (z.owner (z.left l)) := by
  rcases l with ⟨i,_|j,a⟩ | ⟨t,_|j⟩
  · contradiction
  · rw [z.left_layer,z.owner_peg]; exact z.peg_mem _ _
  · contradiction
  · rw [z.left_sat,z.owner_peg]; exact z.peg_mem _ _

lemma nonTour_right (l : Link I s.r s.k) (h : Census.isNonTour l) :
    z.right l ∈ z.pegs (z.owner (z.right l)) := by
  rcases l with ⟨i,_|j,a⟩ | ⟨t,_|j⟩
  · contradiction
  · rw [z.right_layer,z.owner_peg]; exact z.peg_mem _ _
  · contradiction
  · rw [z.right_sat,z.owner_peg]; exact z.peg_mem _ _

lemma nonTour_left_at (l : Link I s.r s.k) (h : Census.isNonTour l)
    {v : Block I s.k} (hv : z.owner (z.left l) = v) : z.left l ∈ z.pegs v :=
  hv ▸ z.nonTour_left l h

lemma nonTour_right_at (l : Link I s.r s.k) (h : Census.isNonTour l)
    {v : Block I s.k} (hv : z.owner (z.right l) = v) : z.right l ∈ z.pegs v :=
  hv ▸ z.nonTour_right l h

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## The matching below the piece graphs -/

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

lemma paint_layer (e : Aux.V I) (j : Fin s.r) (p : Gadget.Visit) (b : Bool) :
    z.paint (z.peg (.inl e) (layerPeg j p b)) = b := by
  rw [z.paint_peg]
  cases b <;> unfold tone
  · rw [ite_eq_left (by change (8*j.val+2*rankVisit p+0)%2 = 0; omega)]
    rfl
  · rw [ite_eq_right (by change (8*j.val+2*rankVisit p+1)%2 ≠ 0; omega)]
    rfl

lemma paint_sat (e : Aux.V I) : z.paint (z.peg (.inl e) (satPeg s)) = false := by
  rw [z.paint_peg]
  unfold tone satPeg
  rw [ite_eq_left (by dsimp; omega)]
  rfl

lemma paint_term (t : Term s.k) (j : Fin (s.r-1)) :
    z.paint (z.peg (.inr t) (termPeg t j)) = true := by
  rw [z.paint_peg]
  rcases t with ⟨i,_|_⟩ <;> unfold tone
  · rw [ite_eq_left (by change (8*s.r+2*j.val+0)%2 = 0; omega)]
    rfl
  · rw [ite_eq_right (by change (8*s.r+2*j.val+1)%2 ≠ 0; omega)]
    rfl

lemma link_color (l : Link I s.r s.k) : z.paint (z.left l) ≠ z.paint (z.right l) := by
  rcases l with ⟨i,_|j,a⟩ | ⟨t,_|j⟩
  · change z.paint (z.left (Census.tour i a)) ≠ z.paint (z.right (Census.tour i a))
    rw [z.left_tour,z.right_tour,z.paint_orig,z.paint_orig,(Gadget.ports _).2,(Gadget.ports _).1]
    decide
  · rw [z.left_layer,z.right_layer,z.paint_layer,z.paint_layer]
    decide
  · change z.paint (z.left (Census.attachment t)) ≠ z.paint (z.right (Census.attachment t))
    rw [z.left_attachment,z.right_attachment,z.paint_front,z.paint_gap]
    change (!t.2) ≠ t.2
    cases t.2 <;> decide
  · rw [z.left_sat,z.right_sat,z.paint_term,z.paint_sat]
    decide

/-- The only links involving a tile position are the attachments. -/
lemma left_off_tile (l : Link I s.r s.k) (clean : ¬Census.isAttachment l)
    (u : z.Key) (a : Fin (z.Len u)) : z.left l ≠ z.pos u a := by
  rcases l with e|⟨t,_|j⟩
  · exact z.port_disjoint _ _ _ _
  · exact (clean rfl).elim
  · exact z.peg_ne_pos _ _ _ _

lemma right_off_tile (l : Link I s.r s.k) (clean : ¬Census.isAttachment l)
    (u : z.Key) (a : Fin (z.Len u)) : z.right l ≠ z.pos u a := by
  rcases l with e|⟨t,_|j⟩
  · exact z.port_disjoint _ _ _ _
  · exact (clean rfl).elim
  · exact z.peg_ne_pos _ _ _ _

/-- The two attachments at an anchor are the entry edges of the first
two terminal tiles. All other external edges form a separate matching. -/
def bottom : SimpleGraph V where
  Adj x y := ∃ l, ¬Census.isAttachment l ∧
    ((z.left l = x ∧ z.right l = y) ∨ (z.left l = y ∧ z.right l = x))
  symm := ⟨by
    rintro x y ⟨l,ok,ends⟩
    exact ⟨l,ok,ends.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨l,_,h|h⟩ <;> exact z.apart _ _ (h.1.trans h.2.symm)⟩

theorem bottom_adj {x y : V} :
    z.bottom.Adj x y ↔ ∃ l, ¬Census.isAttachment l ∧
      ((z.left l = x ∧ z.right l = y) ∨ (z.left l = y ∧ z.right l = x)) :=
  Iff.rfl

theorem bottom_link (l : Link I s.r s.k) (clean : ¬Census.isAttachment l) :
    z.bottom.Adj (z.left l) (z.right l) :=
  ⟨l,clean,.inl ⟨rfl,rfl⟩⟩

lemma bottom_matching (x y w : V) (yhit : z.bottom.Adj x y) (whit : z.bottom.Adj x w) :
    y = w := by
  obtain ⟨l,_,yl⟩ := z.bottom_adj.mp yhit
  obtain ⟨m,_,wm⟩ := z.bottom_adj.mp whit
  rcases yl with ⟨a,b⟩|⟨a,b⟩ <;> rcases wm with ⟨c,d⟩|⟨c,d⟩
  · have same := z.left_inj (a.trans c.symm)
    exact b.symm.trans ((congrArg z.right same).trans d)
  · exact (z.apart _ _ (a.trans d.symm)).elim
  · exact (z.apart _ _ (c.trans b.symm)).elim
  · have same := z.right_inj (b.trans d.symm)
    exact a.symm.trans ((congrArg z.left same).trans c)

lemma bottom_pos (u : z.Key) (i : Fin (z.Len u)) (y : V) :
    ¬ z.bottom.Adj (z.pos u i) y := by
  rintro ⟨l,ok,h|h⟩
  · exact z.left_off_tile l ok u i h.1
  exact z.right_off_tile l ok u i h.2

lemma bottom_bip : Girth.TwoColors z.bottom z.paint := by
  rintro x y ⟨l,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact z.link_color _
  exact (z.link_color _).symm

lemma bottom_diff (good : Plus.Good z.P z.L s.len) (x y : V) (adj : z.bottom.Adj x y) :
    z.owner x ≠ z.owner y := by
  obtain ⟨l,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := z.bottom_adj.mp adj
  · exact z.outer_cross good _
  exact (z.outer_cross good _).symm

theorem base (good : Plus.Good z.P z.L s.len) : z.Base z.bottom where
  matching := z.bottom_matching
  outside := z.bottom_pos
  bip := z.bottom_bip
  cross := z.bottom_diff good

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## From the physical contacts to the full graph of blocks -/

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

variable [DecidableEq V] {d h : ℕ}

omit [DecidableEq V] in
lemma entry_term (t : Term s.k) :
    z.entry (z.strip (.inr t) 0) = some (z.gap (z.L.anchor t.1) t.2) := by
  simp [entry,strip,start]

lemma attachment_edge (w : z.Works d h) (t : Term s.k) :
    (w.graph z.bottom).Adj (z.left (Census.attachment t)) (z.right (Census.attachment t)) :=
  (w.enter z.bottom _ _ (z.entry_term t)).symm

theorem external_edge (w : z.Works d h) (l : Link I s.r s.k) :
    (w.graph z.bottom).Adj (z.left l) (z.right l) := by
  by_cases clean : Census.isAttachment l
  · rcases l with a|⟨t,_|j⟩
    · contradiction
    · exact z.attachment_edge w t
    · contradiction
  exact w.bottom_le z.bottom (z.bottom_link l clean)

theorem tour_edge (w : z.Works d h) (i : I) (a : Aux.Visit i) :
    (w.graph z.bottom).Adj ((z.cell a.1.val).node (outPort (Tour.slot i a)))
      ((z.cell (z.P i none a).1.val).node (inPort (Tour.slot i (z.P i none a)))) :=
  z.external_edge w (Census.tour i a)

theorem external_only (w : z.Works d h) (x y : V) (ne : z.owner x ≠ z.owner y)
    (adj : (w.graph z.bottom).Adj x y) :
    ∃ l, (z.left l = x ∧ z.right l = y) ∨ (z.left l = y ∧ z.right l = x) := by
  rcases w.crossing z.bottom ne adj with bottom | ⟨t,h⟩
  · obtain ⟨l,_,ends⟩ := z.bottom_adj.mp bottom
    exact ⟨l,ends⟩
  refine ⟨Census.attachment t,?_⟩
  rw [z.left_attachment,z.right_attachment]
  exact h.imp (And.imp Eq.symm Eq.symm) (And.imp Eq.symm Eq.symm)

variable [Fintype I]

/-- Coordinates, labels and all physical representatives for the
change-graph count. These data are uniform over the piece choices. -/
def bus (good : Plus.Good z.P z.L s.len) (w : z.Works d h) :
    Bus s I (w.graph z.bottom) where
  P := z.P
  L := z.L
  good := good
  c := z.cell
  owner := z.owner
  region := z.mem_cell
  left := z.left
  right := z.right
  leftOwner := z.leftOwner
  rightOwner := z.rightOwner
  left_inj := z.left_inj
  right_inj := z.right_inj
  apart := z.apart
  edge := z.external_edge w
  only := z.external_only w
  outTour := z.left_tour
  inTour := z.right_tour
  onlyTour := z.onlyTour

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Physical cut and contact estimates for a competitor -/

lemma tour_of_kind {I : Type} {r k : ℕ} (l : Link I r k)
    (notAux : ¬ Census.isNonTour l) (notAtt : ¬ Census.isAttachment l) :
    ∃ i a, l = Census.tour i a := by
  rcases l with ⟨i,_|j,a⟩|⟨t,_|j⟩
  · exact ⟨i,a,rfl⟩
  · exact (notAux rfl).elim
  · exact (notAtt rfl).elim
  · exact (notAux rfl).elim

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} (z : Board s I V n) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) {Q : Route V} {b : Option (V × V)} (p : Play (w.graph z.bottom) Q b)

include p

theorem nonTour_flux (e : Aux.V I) :
    (Plus.network z.P z.L).cutDegree (Census.nonTour ((z.bus good w).links Q)) (.inl e) ≤
      flux Q.wt (z.pegs (.inl e)) (z.cell e).regionᶜ := by
  let u := z.bus good w
  have sub : z.pegs (.inl e) ⊆ u.block (.inl e) :=
    fun _ h => u.mem_block.mpr (z.peg_owner h)
  have h := u.nonTour_le p _ _ sub
    (fun l hl own => z.nonTour_left_at l (Census.mem_nonTour.mp hl).2 own)
    (fun l hl own => z.nonTour_right_at l (Census.mem_nonTour.mp hl).2 own)
  rw [u.block_eq] at h
  exact h

theorem old_or_peg (e : Aux.V I)
    (no : (Plus.network z.P z.L).cutDegree
      (Census.attachments ((z.bus good w).links Q)) (.inl e) = 0)
    {x y : V} (hx : x ∈ (z.cell e).region) (hy : y ∉ (z.cell e).region)
    (pos : 0 < Q.wt x y) : x ∈ (z.cell e).old ∨ x ∈ z.pegs (.inl e) := by
  have own := (z.mem_cell e x).mpr hx
  obtain ⟨l,_,natt,edge⟩ := (z.bus good w).without_attachment p e no hx hy pos
  change (z.left l = x ∧ z.right l = y) ∨ (z.left l = y ∧ z.right l = x) at edge
  by_cases aux : Census.isNonTour l
  · right
    rcases edge with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact z.nonTour_left_at l aux own
    · exact z.nonTour_right_at l aux own
  left
  obtain ⟨i,a,rfl⟩ := tour_of_kind l aux natt
  rw [z.left_tour,z.right_tour] at edge
  rcases edge with ⟨rfl,_⟩|⟨_,rfl⟩
  · rw [z.owner_orig,Sum.inl.injEq] at own
    subst e
    exact (z.cell _).node_old _
  · rw [z.owner_orig,Sum.inl.injEq] at own
    subst e
    exact (z.cell _).node_old _

/-- The complement of the replacement pieces differs from the outside
of a block only by original vertices, which are pairwise nonadjacent. -/
theorem intact_port (e : Aux.V I) (a : Node) :
    flux Q.wt {(z.cell e).node a} ((z.cell e).parts univ)ᶜ =
      portsAt ((z.bus good w).ins Q e) ((z.bus good w).outs Q e) a := by
  have sub : (z.cell e).regionᶜ ⊆ ((z.cell e).parts univ)ᶜ :=
    fun _ hy => mem_compl.mpr fun h => mem_compl.mp hy (mem_union_right _ h)
  have enlarge := equal_targets Q.wt {(z.cell e).node a} _ _ sub
  refine Eq.trans (enlarge ?_).symm ((z.bus good w).ports p e a)
  intro x hx y hy pos
  rw [mem_singleton.mp hx] at pos
  apply mem_compl.mpr
  intro inside
  have old := (mem_union.mp inside).resolve_right (mem_compl.mp hy)
  obtain ⟨j,rfl⟩ := ((z.cell e).mem_old _).mp old
  exact w.old_independent (z.base good) e a j (p.legal.2 _ _ pos)

/-- In the absence of any used attachment in the block, no seam endpoint
is joined along the competitor to the first vertex of its terminal. -/
theorem no_seam_leg (e : Aux.V I)
    (no : (Plus.network z.P z.L).cutDegree
      (Census.attachments ((z.bus good w).links Q)) (.inl e) = 0)
    (t : Term s.k) (he : z.L.anchor t.1 = e) :
    ¬0 < Q.wt (z.gap e t.2) (z.front (z.strip (.inr t) 0)) := by
  subst e
  intro pos
  rw [p.legal.flip] at pos
  have hit : Census.attachment t ∈ (z.bus good w).links Q :=
    (z.bus good w).mem_links.mpr pos
  exact (z.bus good w).no_attachment Q _ no _ hit (.inr (z.owner_gap _ _)) rfl

end
end LargeTransversals.Board

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Consequences of traversing all the matching pieces -/

open Comparison Gadget Route Wire

private theorem square_incidence : ∀ b : Bool,
    (∀ e ∈ ({(b,2),(b,3),(b,4),(b,10)} : Finset Edge),
      src e ∈ ({(b,2),(b,3),(b,4),(b,5)} : Finset Node) ∧
      dst e ∈ ({(b,2),(b,3),(b,4),(b,5)} : Finset Node)) ∧
    (∀ e ∈ ({(b,4),(b,5),(b,6),(b,11)} : Finset Edge),
      src e ∈ ({(b,4),(b,5),(b,6),(b,7)} : Finset Node) ∧
      dst e ∈ ({(b,4),(b,5),(b,6),(b,7)} : Finset Node)) := by decide +kernel

namespace Intact
variable {V : Type} [DecidableEq V] [Fintype V] {s : Scale} {c : Cell s V}
    {G : SimpleGraph V} {Q : Route V} {b : Option (V × V)} {i o : Visit → ℕ}
    (h : Intact c G Q b i o)
include h

lemma solid (e : Edge) (big : heavy e) : c.signal Q e = 1 := by
  simp [Cell.signal,h.matchUsed _ big]

lemma no_squares (j : Bool) :
    c.signal Q (j,10)+c.signal Q (j,3) ≤ 1 ∧
    c.signal Q (j,11)+c.signal Q (j,5) ≤ 1 := by
  have h₂ := h.matchUsed (j,2) (by cases j <;> decide)
  have h₄ := h.matchUsed (j,4) (by cases j <;> decide)
  have h₆ := h.matchUsed (j,6) (by cases j <;> decide)
  constructor
  · by_contra! bad
    obtain ⟨h₁₀,h₃⟩ : (j,10) ∈ c.filled Q ∧ (j,3) ∈ c.filled Q := by
      unfold Cell.signal at bad
      split_ifs at bad <;> trivial
    have small := h.forest _ _ (by simp) (by
      simp [insert_subset_iff,h₂,h₃,h₄,h₁₀]) (square_incidence j).1
    cases j <;> exact absurd small (by decide)
  · by_contra! bad
    obtain ⟨h₁₁,h₅⟩ : (j,11) ∈ c.filled Q ∧ (j,5) ∈ c.filled Q := by
      unfold Cell.signal at bad
      split_ifs at bad <;> trivial
    have small := h.forest _ _ (by simp) (by
      simp [insert_subset_iff,h₄,h₅,h₆,h₁₁]) (square_incidence j).2
    cases j <;> exact absurd small (by decide)

theorem ports (j : Bool) :
    i (j,true) = i (j,false) ∧ o (j,true) = i (j,false) ∧ o (j,false) = i (j,false) :=
  synchronized _ _ _ h.degree h.solid h.no_squares j

/-- The full degree calculation implies the advertised local allowance. -/
theorem bound (rows : Bool → Bool) (inRows : i = active rows) (outRows : o = active rows) :
    (c.region ∩ Q.verts).card + 2*s.D*nLive rows ≤ s.W := by
  have used := c.limited (S:=c.filled Q) h.matchUsed
  have cap := card_le_card (Cell.seen_sub (c:=c) (Q:=Q))
  have sum := sum_congr (s₁:=univ) rfl (fun v _ => h.degree v)
  rw [sum_add_distrib,inside_sum,ports_sum,inRows,outRows,port_total,Cell.signal_sum,
    sum_const,card_univ,show Fintype.card Node = 20 by decide,smul_eq_mul] at sum
  have cnt : (c.filled Q).card + 2*nLive rows = 20 := by omega
  have mul := congrArg (fun y => y*s.D) cnt
  linarith only [cap,used,mul]

end Intact
end LargeTransversals

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Detection and size of a block outside the change graph -/

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} (z : Board s I V n) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) {Q : Route V} {b : Option (V × V)} (p : Play (w.graph z.bottom) Q b)

include p

/-- Every visit to a block that is smaller than the competitor uses an
external edge. The ends of the competitor may be in arbitrary blocks. -/
lemma visible (v : Block I s.k) (sm : (z.house v).card < Q.order)
    (hit : ∃ x ∈ Q.verts, x ∈ z.house v) :
    0 < (Plus.network z.P z.L).cutDegree ((z.bus good w).links Q) v := by
  let u := z.bus good w
  change 0 < (Plus.network u.P u.L).cutDegree (u.links Q) v
  rw [u.rim_eq p]
  obtain ⟨x,hx,y,hy,pos⟩ := p.together.crosses (z.house v) hit
    (outside_of_large (U:=Q.verts) sm)
  exact pos.trans_le (flux_one _ hx (mem_compl.mpr hy))

lemma present_of_visible (v : Block I s.k)
    (vis : 0 < (Plus.network z.P z.L).cutDegree ((z.bus good w).links Q) v) :
    ∃ x ∈ Q.verts, x ∈ z.house v := by
  let u := z.bus good w
  change 0 < (Plus.network u.P u.L).cutDegree (u.links Q) v at vis
  rw [u.rim_eq p] at vis
  by_contra absent
  have zero : rim Q.wt (u.block v) = 0 :=
    flux_zero (fun x hx _ _ pos => absent ⟨x,p.degree.active pos,hx⟩)
  exact (Nat.ne_of_gt vis) zero

lemma ordinary_visible (e : Aux.V I) (beyond : (z.cell e).region.card < Q.order)
    (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) :
    0 < (Plus.network z.P z.L).cutDegree ((z.bus good w).links Q) (.inl e) := by
  apply z.visible good w p (.inl e)
  · rwa [z.house_cell]
  · rwa [z.house_cell]

theorem quiet_present (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b))
    (outside : ¬e.val ⊆ Census.omitted ((z.bus good w).links Q)) :
    ∃ x ∈ Q.verts, x ∈ (z.cell e).region := by
  rw [← z.house_cell]
  apply z.present_of_visible good w p
  rw [Census.clean_degree free,Census.selected_degree]
  obtain ⟨i,mem,off⟩ := not_subset.mp outside
  have pos : 0 < (e.val \ Census.omitted ((z.bus good w).links Q)).card :=
    card_pos.mpr ⟨i,mem_sdiff.mpr ⟨mem,off⟩⟩
  omega

theorem quiet_outside (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b))
    (beyond : (z.cell e).region.card < Q.order)
    (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) :
    ¬e.val ⊆ Census.omitted ((z.bus good w).links Q) :=
  fun inside => free (Census.extra_affected inside (z.ordinary_visible good w p e beyond hit))

/-- An intact, unchanged block has its ordinary row quota. -/
theorem quiet (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b))
    (intact : Intact (z.cell e) (w.graph z.bottom) Q b
      ((z.bus good w).ins Q e) ((z.bus good w).outs Q e)) :
    ¬ e.val ⊆ Census.omitted ((z.bus good w).links Q) ∧
      (((z.cell e).region ∩ Q.verts).card : ℝ) ≤
        quota s (Census.omitted ((z.bus good w).links Q)) e.val := by
  have hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region :=
    ⟨_,intact.originals ((z.cell e).node_old (false,0)),(z.cell e).node_mem _⟩
  have outside := z.quiet_outside good w p e free intact.beyond hit
  obtain ⟨inRows,outRows⟩ := (z.bus good w).clean Q b e free
  have bound := intact.bound _ inRows outRows
  rw [Tour.live_count] at bound
  refine ⟨outside,?_⟩
  rw [quota,ite_eq_right outside,le_sub_iff_add_le]
  exact_mod_cast bound

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## Pair labels, designated edges and possible closing edges -/

open Comparison Gadget Plus Site
variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n : ℕ}
  (z : Board s I V n)

def indexOf (x : V) : Aux.V I :=
  match z.owner x with
  | .inl e => e
  | .inr t => z.L.anchor t.1

def pick (a : Finset I) : Aux.V I :=
  if h : a.card = 2 then ⟨a,h⟩ else z.L.anchor 0

omit [DecidableEq V] in
@[simp] lemma pick_eq (e : Aux.V I) : z.pick e.val = e :=
  dite_eq_left e.property

lemma index_region (e : Aux.V I) (x : V) (h : x ∈ (z.cell e).region) : z.indexOf x = e := by
  rw [indexOf, (z.mem_cell _ _).mpr h]

omit [DecidableEq V] in
lemma index_terminal (t : Term s.k) (x : V) (h : z.owner x = .inr t) :
    z.indexOf x = z.L.anchor t.1 := by rw [indexOf,h]

variable [Fintype I]

def labelling : Labelling V I where
  lab x := (z.indexOf x).val
  mark a := (z.cell (z.pick a)).token
  originals a := (z.cell (z.pick a)).old
  seams := univ.image (fun e => (z.cell e).joint)
  twenty a _ := (z.cell (z.pick a)).old_size
  labelled a ha x hx := by
    let e : Aux.V I := ⟨a,Pairs.label_iff.mp ha⟩
    change x ∈ (z.cell (z.pick e.val)).old at hx
    rw [z.pick_eq] at hx
    rw [z.index_region e x (mem_union_left _ hx)]
  pair v := (z.indexOf v).property
  same a ha x hx := by
    let e : Aux.V I := ⟨a,Pairs.label_iff.mp ha⟩
    change x ∈ (z.cell (z.pick e.val)).token at hx
    rw [z.pick_eq] at hx
    suffices x ∈ (z.cell e).region by rw [z.index_region e x this]
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (z.cell e).node_mem _
    exact (z.cell e).box_region _ (z.cell e).marked

@[simp] theorem marked_at (e : Aux.V I) : z.labelling.mark e.val = (z.cell e).token :=
  congrArg (fun u => (z.cell u).token) (z.pick_eq e)

@[simp] theorem originals_at (e : Aux.V I) :
    z.labelling.originals e.val = (z.cell e).old :=
  congrArg (fun u => (z.cell u).old) (z.pick_eq e)

lemma marked_injective_tag (e : Aux.V I) (t : Finset I) (ht : t ∈ Pairs.labels I) :
    z.labelling.mark t ≠ (z.cell e).joint := by
  intro eq
  have mem := z.labelling.same t ht (z.gap e false) (by rw [eq]; exact Sym2.mem_mk_left ..)
  change (z.indexOf (z.gap e false)).val = t at mem
  rw [z.index_region e _ ((z.mem_cell _ _).mp (z.owner_gap e false))] at mem
  subst t
  rw [z.marked_at] at eq
  exact (z.cell e).token_ne_joint eq

omit [Fintype I] in
lemma region_separate (a b : Aux.V I) (h : a ≠ b) :
    Disjoint (z.cell a).region (z.cell b).region := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact h ((z.index_region _ _ hx).symm.trans (z.index_region _ _ hy))

omit [Fintype I] in
lemma tail_separate (a b : Term s.k) (h : a ≠ b) : Disjoint (z.tail a) (z.tail b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact h (Sum.inr.inj ((z.tail_owner hx).symm.trans (z.tail_owner hy)))

omit [Fintype I] in
lemma region_tail (e : Aux.V I) (t : Term s.k) : Disjoint (z.cell e).region (z.tail t) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have := ((z.mem_cell _ _).mpr hx).symm.trans (z.tail_owner hy)
  contradiction

end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-!
## Local inputs to the global report

The loss f at each ordinary pair counts missed matching pieces. For a
terminal, T records the actual contribution of the visited pieces. The
remaining fields refer only to the physical graph, its auxiliary
networks, and the behavior of the given competitor at individual blocks.
-/

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ}

structure Score (z : Board s I V n) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) (Q : Route V) (b : Option (V × V))
    (f : Aux.V I → ℕ) (T : Term s.k → Comparison.Terminal s) : Prop where
  aGood : Aux.Good z.P s.len
  play : Play (w.graph z.bottom) Q b
  order : Fintype.card I = s.m
  beyond : s.W + 6*s.D < Q.order
  cap : s.T < Q.order
  mass : ∀ e, Nonempty (Mass s ((z.cell e).region ∩ Q.verts).card (f e))
  unvisited : ∀ e, ((z.cell e).region ∩ Q.verts).card = 0 → f e = 0
  budget : ∀ e, (Plus.network z.P z.L).cutDegree
    (Census.nonTour ((z.bus good w).links Q)) (.inl e) ≤
      2 * f e + Network.endDegree ((z.bus good w).ends b) (.inl e)
  intact : ∀ e, (∃ x ∈ Q.verts, x ∈ (z.cell e).region) → f e = 0 →
    Network.endDegree ((z.bus good w).ends b) (.inl e) = 0 →
    (Plus.network z.P z.L).cutDegree
      (Census.attachments ((z.bus good w).links Q)) (.inl e) = 0 →
    Intact (z.cell e) (w.graph z.bottom) Q b ((z.bus good w).ins Q e) ((z.bus good w).outs Q e)
  Tused : ∀ t, (T t).used = (z.house (.inr t) ∩ Q.verts).card
  Tends : ∀ t, (T t).ends = mouths b (z.house (.inr t))

variable (z : Board s I V n) (Q : Route V)

/-- Only terminals actually met by the competitor are included in the report. -/
def metTips : Finset (Term s.k) :=
  univ.filter fun t => 0 < (z.house (.inr t) ∩ Q.verts).card

omit [Fintype I] in
lemma mem_metTips {t : Term s.k} :
    t ∈ z.metTips Q ↔ 0 < (z.house (.inr t) ∩ Q.verts).card := by simp [metTips]

def tipIndex : Fin (z.metTips Q).card ≃ ↥(z.metTips Q) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe])

omit [Fintype I] in
lemma met_sum (g : Term s.k → ℕ) :
    (∑ j : Fin (z.metTips Q).card, g (z.tipIndex Q j).val) = ∑ t ∈ z.metTips Q, g t := by
  rw [Equiv.sum_comp (z.tipIndex Q) (fun t => g t.val)]
  exact (sum_subtype (z.metTips Q) (fun _ => Iff.rfl) g).symm

omit [Fintype V] [DecidableEq V] in
lemma picked_sum (g : Aux.V I → ℕ) :
    (∑ v ∈ Pairs.labels I, g (z.pick v)) = ∑ e : Aux.V I, g e := by
  symm
  apply sum_bij (fun e _ => e.val)
  · exact fun e _ => Pairs.label_iff.mpr e.property
  · exact fun _ _ _ _ eq => Subtype.ext eq
  · exact fun v hv => ⟨⟨v,Pairs.label_iff.mp hv⟩,mem_univ _,rfl⟩
  · exact fun e _ => congrArg g (z.pick_eq e).symm

omit [Fintype I] in
lemma house_fiber (v : Block I s.k) :
    z.house v ∩ Q.verts = Q.verts.filter (fun x => z.owner x = v) := by
  ext x
  simp only [mem_inter,z.in_house,mem_filter,and_comm]

/-- The partition counts every visited vertex exactly once. -/
theorem split_count :
    (∑ e : Aux.V I, ((z.cell e).region ∩ Q.verts).card) +
      (∑ t ∈ z.metTips Q, (z.house (.inr t) ∩ Q.verts).card) = Q.order := by
  have cut : (∑ t ∈ z.metTips Q, (z.house (.inr t) ∩ Q.verts).card) =
      ∑ t : Term s.k, (z.house (.inr t) ∩ Q.verts).card := by
    refine sum_subset (subset_univ _) ?_
    intro t _ no
    exact Nat.eq_zero_of_not_pos (mt (z.mem_metTips Q).mpr no)
  rw [cut]
  simp_rw [← z.house_cell, z.house_fiber]
  have h := sum_card_fiberwise_eq_card_filter Q.verts univ z.owner
  rw [Fintype.sum_sum_type] at h
  simpa [Route.order] using h

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Filling the ledger from the local data -/

namespace Score
variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n} {good : Plus.Good z.P z.L s.len}
    {w : z.Works d h} {Q : Route V} {b : Option (V × V)}
    {f : Aux.V I → ℕ} {T : Term s.k → Comparison.Terminal s}
    (sc : z.Score good w Q b f T)

include sc

theorem regular_size (e : Aux.V I) : (z.cell e).region.card < Q.order := by
  rw [Cell.region_size]; exact sc.beyond

theorem localData : Census.Local z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b) f := by
  refine ⟨(z.bus good w).parity sc.play,sc.budget,?_⟩
  intro e loss ep af
  by_cases hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region
  · exact (z.bus good w).uniform Q e (sc.intact e hit loss ep af).ports
  exact (z.bus good w).uniform_empty sc.play e (fun x hx hq => hit ⟨x,hq,hx⟩)

theorem intact_of_clean (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b))
    (loss : f e = 0) (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) :
    Intact (z.cell e) (w.graph z.bottom) Q b ((z.bus good w).ins Q e) ((z.bus good w).outs Q e) :=
  sc.intact e hit loss (Census.clean_end free) (Census.clean_attachment free)

theorem quota_clean (e : Aux.V I)
    (free : Sum.inl e ∉ Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b))
    (loss : f e = 0) :
    (((z.cell e).region ∩ Q.verts).card : ℝ) ≤
      quota s (Census.omitted ((z.bus good w).links Q)) e.val := by
  by_cases hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region
  · exact (z.quiet good w sc.play e free (sc.intact_of_clean e free loss hit)).2
  have zero : ((z.cell e).region ∩ Q.verts).card = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact hit ⟨x,(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩
  rw [zero,Nat.cast_zero]
  exact Ledger.quota_nonneg _ _ _ (Pairs.label_iff.mpr e.property)

/-- The terminal may have arbitrarily many additional pieces. Its
contribution, rather than its full order, is less than the competitor. -/
theorem tip_visible (t : Term s.k) (ht : t ∈ z.metTips Q) :
    0 < (Plus.network z.P z.L).cutDegree ((z.bus good w).links Q) (.inr t) := by
  let H := z.house (.inr t)
  have less : (H ∩ Q.verts).card < Q.order := by
    rw [← sc.Tused t]
    exact (T t).cap.trans_lt sc.cap
  have outside : ∃ x ∈ Q.verts, x ∉ H := by
    by_contra! sub
    have inside : Q.verts ⊆ H := fun _ hx => sub _ hx
    rw [inter_eq_right.mpr inside] at less
    exact (Nat.lt_irrefl _ less).elim
  obtain ⟨x,hx⟩ := card_pos.mp ((z.mem_metTips Q).mp ht)
  obtain ⟨v,hv,y,hy,pos⟩ := sc.play.together.crosses H
    ⟨x,(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩ outside
  have le : 0 < rim Q.wt H := pos.trans_le (flux_one _ hv (mem_compl.mpr hy))
  exact le.trans_eq ((z.bus good w).rim_eq sc.play (.inr t)).symm

/-- All entries use the actual visited vertices and the missed pieces
of their own block. The ordering of the met terminals is arbitrary. -/
def rows : Ledger s I where
  omitted := Census.omitted ((z.bus good w).links Q)
  used a := ((z.cell (z.pick a)).region ∩ Q.verts).card
  missed a := f (z.pick a)
  affected := Census.ordinaryMarks z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b)
  terminals := (z.metTips Q).card
  terminalOrder := ∑ t ∈ z.metTips Q, (z.house (.inr t) ∩ Q.verts).card
  blocks j := T (z.tipIndex Q j).val
  byPieces := by
    rw [z.met_sum Q (fun t => (T t).used)]
    exact sum_congr rfl (fun t _ => (sc.Tused t).symm)
  pieces a _ := Classical.choice (sc.mass (z.pick a))
  clean := by
    intro a ha outside loss
    let e : Aux.V I := ⟨a,Pairs.label_iff.mp ha⟩
    have h : z.pick a = e := z.pick_eq e
    rw [h] at loss ⊢
    exact sc.quota_clean e (mt (Census.mem_ordinaryMarks e).mpr outside) loss
  unvisited a := sc.unvisited (z.pick a)

lemma rows_used (e : Aux.V I) :
    sc.rows.used e.val = ((z.cell e).region ∩ Q.verts).card := by
  change ((z.cell (z.pick e.val)).region ∩ Q.verts).card = _
  rw [z.pick_eq]

theorem row_exit (e : Aux.V I) (hit : 0 < sc.rows.used e.val) :
    0 < (Plus.network z.P z.L).cutDegree ((z.bus good w).links Q) (.inl e) := by
  rw [sc.rows_used] at hit
  obtain ⟨x,hx⟩ := card_pos.mp hit
  exact z.ordinary_visible good w sc.play e (sc.regular_size e)
    ⟨x,(mem_inter.mp hx).2,(mem_inter.mp hx).1⟩

lemma charge : sc.rows.deficit = ∑ e, f e := z.picked_sum f

lemma touch : sc.rows.affected.card ≤
    (Census.affected z.P z.L ((z.bus good w).links Q) ((z.bus good w).ends b)).card :=
  Census.ordinaryMarks_card _ _ _ _

lemma total : sc.rows.ordinary + sc.rows.terminalOrder = Q.order := by
  have ord : sc.rows.ordinary = ∑ e : Aux.V I, ((z.cell e).region ∩ Q.verts).card :=
    z.picked_sum (fun e => ((z.cell e).region ∩ Q.verts).card)
  rw [ord]
  exact z.split_count Q

end Score
end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## The report and the two equality cases -/

namespace Score
variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n} {good : Plus.Good z.P z.L s.len}
    {w : z.Works d h} {Q : Route V} {b : Option (V × V)}
    {f : Aux.V I → ℕ} {T : Term s.k → Comparison.Terminal s}
    (sc : z.Score good w Q b f T)

include sc

theorem no_change (closed : b = none)
    (zero : (Census.changed ((z.bus good w).links Q)).card = 0)
    (paid : sc.rows.deficit = 0) :
    z.labelling.marked sc.rows.omitted Q ∧ z.labelling.trace sc.rows.omitted Q := by
  have clear (e : Aux.V I) : Sum.inl e ∉ Census.affected z.P z.L
      ((z.bus good w).links Q) ((z.bus good w).ends b) := by
    rw [closed]
    simp [Census.affected,Network.changedVertices,Bus.ends,card_eq_zero.mp zero]
  have none (e : Aux.V I) : f e = 0 := by
    have le := single_le_sum (s:=univ) (f:=f) (fun i _ => Nat.zero_le _) (mem_univ e)
    rw [← sc.charge,paid] at le
    exact Nat.eq_zero_of_le_zero le
  have intact (e : Aux.V I) (out : ¬ e.val ⊆ sc.rows.omitted) :
      Intact (z.cell e) (w.graph z.bottom) Q b
        ((z.bus good w).ins Q e) ((z.bus good w).outs Q e) :=
    sc.intact_of_clean e (clear e) (none e) (z.quiet_present good w sc.play e (clear e) out)
  constructor
  · intro a ha live
    let e : Aux.V I := ⟨a,Pairs.label_iff.mp ha⟩
    change z.labelling.mark e.val ∈ Q.links
    rw [z.marked_at]
    exact (intact e live).token
  intro a ha v hv
  let e : Aux.V I := ⟨a,Pairs.label_iff.mp ha⟩
  change v ∈ z.labelling.originals e.val at hv
  rw [z.originals_at] at hv
  exact ⟨fun hit => z.quiet_outside good w sc.play e (clear e) (sc.regular_size e)
      ⟨v,hit,mem_union_left _ hv⟩,
    fun live => (intact e live).originals hv⟩

/-- If two visited terminals lie at the same anchor then both of
its Boolean choices occur, and their estimates are the estimates
of the two numbered entries of the ledger. -/
theorem full_pair
    (same : ∀ t ∈ z.metTips Q, ∀ u ∈ z.metTips Q, t.1 = u.1)
    (two : sc.rows.terminals = 2)
    (large : ∀ j, 10*s.r+1 ≤ (sc.rows.blocks j).large) :
    ∃ i : Fin (s.k+1), ∀ j : Bool,
      (i,j) ∈ z.metTips Q ∧ 10*s.r+1 ≤ (T (i,j)).large := by
  have count : (z.metTips Q).card = 2 := two
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (z.metTips Q).card by omega)
  let A : Finset (Term s.k) := {(t.1,false),(t.1,true)}
  have sub : z.metTips Q ⊆ A := by
    rintro ⟨i,j⟩ hi
    have eq : i = t.1 := same _ hi t ht
    subst i
    cases j <;> simp [A]
  have acard : A.card = 2 := card_pair (by simp)
  have all := eq_of_subset_of_card_le sub (by omega)
  refine ⟨t.1,fun j => ?_⟩
  have met : (t.1,j) ∈ z.metTips Q := by rw [all]; cases j <;> simp [A]
  obtain ⟨a,ha⟩ := (z.tipIndex Q).surjective ⟨(t.1,j),met⟩
  have many : 10*s.r+1 ≤ (T (z.tipIndex Q a).val).large := large a
  rw [ha] at many
  exact ⟨met,many⟩

/-- The physical counts, the combinatorial change graph, and the order
estimates are all for the given competitor. The cycle conclusion uses
absence of changes and of losses. The path conclusion requires two full
terminal blocks and a change graph shorter than the girth threshold. -/
theorem report :
    ∃ a : Report s I, a.cut.oddPath = b.isSome ∧ a.account.total = Q.order ∧
      Nonempty (a.account.LocalCover a.cut.count) ∧
      (b = none → a.cut.edges = 0 → a.rows.deficit = 0 →
        z.labelling.marked a.rows.omitted Q ∧ z.labelling.trace a.rows.omitted Q) ∧
      (a.cut.edges < s.len → a.rows.terminals = 2 →
        (∀ j, 10*s.r+1 ≤ (a.rows.blocks j).large) →
        ∃ i : Fin (s.k+1), ∀ j : Bool, 10*s.r+1 ≤ (T (i,j)).large) := by
  obtain ⟨a,rows,mode,count,cover,same⟩ :=
    sc.localData.assemble sc.order sc.aGood good sc.rows sc.charge sc.touch rfl
      (z.metTips Q) rfl sc.row_exit sc.tip_visible
  refine ⟨a,mode.trans ?_,?_,cover,?_,?_⟩
  · cases b <;> rfl
  · change a.rows.ordinary + a.rows.terminalOrder = Q.order
    rw [rows]; exact sc.total
  · rw [rows,count]
    exact sc.no_change
  · rw [rows]
    intro small two large
    obtain ⟨i,hi⟩ := sc.full_pair (same small) two large
    exact ⟨i,fun j => (hi j).2⟩

end Score
end
end LargeTransversals.Board

end
