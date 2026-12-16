module

public import LPTLCT.Lower.PieceGeometry
public import LPTLCT.Lower.Tours

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
## The common vertex coordinates of the construction

Each ordinary replacement occupies a single tile, except for the special
matching edge. A divided replacement or a terminal has a strip of tiles
numbered 0 through 10r, with a peg between each consecutive pair.
Extra tiles all lie in one terminal block. No adjacency is specified here.
-/

open Plus Gadget Comparison
namespace Site

abbrev Ordinary := {e : Edge // e ≠ special}
abbrev Peg (s : Scale) := Fin (10*s.r)
abbrev Place (s : Scale) := Fin (10*s.r+1)
abbrev Tile (s : Scale) (I : Type) (p : ℕ) :=
  (Aux.V I × Ordinary) ⊕ ((Block I s.k × Place s) ⊕ Fin p)

variable {s : Scale} {I : Type} {n : ℕ}

def seam : Ordinary := ⟨seamEdge,seam_ne⟩

def pad (k : ℕ) : Block I k := .inr (0,false)

def block {p : ℕ} : Tile s I p → Block I s.k
  | .inl (v,_) => .inl v
  | .inr (.inl (b,_)) => b
  | .inr (.inr _) => pad _

def count (d : Piece.Division s n) : Tile s I d.extra → ℕ
  | .inl (_,e) => sizeOfEdge s e.val
  | .inr (.inl (.inl _,j)) => d.special j
  | .inr (.inl (.inr _,_)) => 50*s.k*s.W
  | .inr (.inr j) => d.padding j

abbrev Points (I : Type) (d : Piece.Division s n) :=
  (Aux.V I × Node) ⊕ ((Block I s.k × Peg s) ⊕
    (Σ u : Tile s I d.extra, Fin (count d u)))

def home (d : Piece.Division s n) : Points I d → Block I s.k
  | .inl (v,_) => .inl v
  | .inr (.inl (b,_)) => b
  | .inr (.inr ⟨u,_⟩) => block u

def initial : Block I s.k → Bool
  | .inl _ => false
  | .inr t => !t.2

def tone (b : Block I s.k) (j : ℕ) :=
  if j % 2 = 0 then initial (s:=s) b else !(initial (s:=s) b)

def first {p : ℕ} : Tile s I p → Bool
  | .inl (_,e) => !(shade (src e.val))
  | .inr (.inl (b,j)) => tone (s:=s) b j.val
  | .inr (.inr _) => false

def color (d : Piece.Division s n) : Points I d → Bool
  | .inl (_,u) => shade u
  | .inr (.inl (b,j)) => tone (s:=s) b j.val
  | .inr (.inr ⟨t,i⟩) => if i.val % 2 = 0 then first t else !(first t)

theorem enough (d : Piece.Division s n) (u : Tile s I d.extra) :
    s.D ≤ count d u := by
  rcases u with ⟨x,e⟩ | (⟨b,j⟩ | j)
  · change s.D ≤ sizeOfEdge s e.val
    unfold sizeOfEdge
    split
    · exact heavySize_large _
    exact le_rfl
  · cases b with
    | inl => exact d.big j
    | inr =>
      change s.D ≤ 50*s.k*s.W
      have := s.piece_gap
      omega
  exact (d.bounds j).1

theorem long (d : Piece.Division s n) (u : Tile s I d.extra) :
    4 ≤ count d u := s.dpos.trans (enough _ _)

end Site

open Site

structure Board (s : Scale) (I V : Type) [DecidableEq I] (n : ℕ) where
  d : Piece.Division s n
  label : Points I d ≃ V
  P : Aux.Raw I s.r
  L : Locations I s.r s.k

namespace Board
variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

abbrev Key := Tile s I z.d.extra
abbrev Len (u : z.Key) := count z.d u

def orig (e : Aux.V I) (u : Node) : V := z.label (.inl (e,u))
def peg (b : Block I s.k) (j : Peg s) : V := z.label (.inr (.inl (b,j)))
def pos (u : z.Key) (i : Fin (z.Len u)) : V := z.label (.inr (.inr ⟨u,i⟩))

def owner (x : V) := home z.d (z.label.symm x)
def paint (x : V) := color z.d (z.label.symm x)
def strip (b : Block I s.k) (j : Place s) : z.Key := .inr (.inl (b,j))
def plain (e : Aux.V I) (a : Ordinary) : z.Key := .inl (e,a)
def spare (j : Fin z.d.extra) : z.Key := .inr (.inr j)

def front (u : z.Key) : V :=
  z.pos u ⟨0,by have := long z.d u; unfold Len; omega⟩

def back (u : z.Key) : V :=
  z.pos u ⟨z.Len u-1,by have := long z.d u; unfold Len; omega⟩

def gap (e : Aux.V I) (b : Bool) : V :=
  z.pos (z.plain e seam) ⟨b.toNat,by
    have h := long z.d (z.plain e seam)
    unfold Len
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega⟩

def start : Block I s.k → V
  | .inl e => z.orig e (src special)
  | .inr t => z.gap (z.L.anchor t.1) t.2

def stop : Block I s.k → Option V
  | .inl e => some (z.orig e (dst special))
  | .inr _ => none

def entry : z.Key → Option V
  | .inl (e,a) => some (z.orig e (src a.val))
  | .inr (.inl (b,j)) =>
      some (if h : j.val = 0 then z.start b else z.peg b ⟨j.val-1,by unfold Place at j; omega⟩)
  | .inr (.inr _) => none

def exit : z.Key → Option V
  | .inl (e,a) => some (z.orig e (dst a.val))
  | .inr (.inl (b,j)) =>
      if h : j.val < 10*s.r then some (z.peg b ⟨j.val,h⟩) else z.stop b
  | .inr (.inr _) => none

variable [DecidableEq V]

def pegs (b : Block I s.k) : Finset V := univ.image (z.peg b)
def bin (u : z.Key) : Finset V := univ.image (z.pos u)
def bank (b : Block I s.k) : Finset V := univ.biUnion fun j => z.bin (z.strip b j)

def centers (u : z.Key) : Finset V :=
  z.pegs (Site.block u) ∪ (z.entry u).toFinset ∪ (z.exit u).toFinset

def lone (u : z.Key) (x : V) : Bool :=
  match u with
  | .inl _ => false
  | .inr _ => decide (x ∉ z.pegs (Site.block u))

def room (e : Aux.V I) (a : Edge) : Finset V :=
  if h : a = special then z.pegs (.inl e) ∪ z.bank (.inl e)
  else z.bin (z.plain e ⟨a,h⟩)

def tail (t : Term s.k) : Finset V := z.pegs (.inr t) ∪ z.bank (.inr t)

def house [Fintype V] (b : Block I s.k) : Finset V := univ.filter fun x => z.owner x = b

end Board
end LargeTransversals

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

open Gadget Comparison Plus Site
variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

@[simp] lemma owner_orig (e : Aux.V I) (u : Node) : z.owner (z.orig e u) = .inl e := by
  simp [owner,orig,home]
@[simp] lemma owner_peg (b : Block I s.k) (j : Peg s) : z.owner (z.peg b j) = b := by
  simp [owner,peg,home]
@[simp] lemma owner_pos (u : z.Key) (i : Fin (z.Len u)) :
    z.owner (z.pos u i) = Site.block u := by simp [owner,pos,home]

@[simp] lemma block_strip (b : Block I s.k) (j : Place s) : Site.block (z.strip b j) = b := rfl
@[simp] lemma block_plain (e : Aux.V I) (a : Ordinary) :
    Site.block (z.plain e a) = .inl e := rfl
@[simp] lemma block_spare (j : Fin z.d.extra) : Site.block (z.spare j) = Site.pad s.k := rfl

@[simp] lemma owner_front (u : z.Key) : z.owner (z.front u) = Site.block u := z.owner_pos _ _
@[simp] lemma owner_back (u : z.Key) : z.owner (z.back u) = Site.block u := z.owner_pos _ _
@[simp] lemma owner_gap (e : Aux.V I) (b : Bool) : z.owner (z.gap e b) = .inl e :=
  z.owner_pos _ _

@[simp] lemma paint_orig (e : Aux.V I) (a : Node) : z.paint (z.orig e a) = shade a := by
  simp [paint,orig,color]
@[simp] lemma paint_peg (b : Block I s.k) (j : Peg s) :
    z.paint (z.peg b j) = tone (s:=s) b j.val := by simp [paint,peg,color]
@[simp] lemma paint_pos (u : z.Key) (i : Fin (z.Len u)) :
    z.paint (z.pos u i) = if i.val % 2 = 0 then first u else !(first u) := by
  simp [paint,pos,color]
@[simp] lemma paint_front (u : z.Key) : z.paint (z.front u) = first u := by simp [front]
@[simp] lemma paint_gap (e : Aux.V I) (b : Bool) : z.paint (z.gap e b) = b := by
  unfold gap
  rw [paint_pos]
  cases b <;> rfl

@[simp] lemma orig_eq {e f : Aux.V I} {a b : Node} :
    z.orig e a = z.orig f b ↔ e=f ∧ a=b := by simp [orig]
@[simp] lemma peg_eq {b c : Block I s.k} {i j : Peg s} :
    z.peg b i = z.peg c j ↔ b=c ∧ i=j := by simp [peg]

lemma pos_key {u v : z.Key} {i : Fin (z.Len u)} {j : Fin (z.Len v)}
    (eq : z.pos u i = z.pos v j) : u=v :=
  congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj (z.label.injective eq)))

lemma orig_inj (e : Aux.V I) : Function.Injective (z.orig e) :=
  fun _ _ h => (z.orig_eq.mp h).2
lemma peg_inj (b : Block I s.k) : Function.Injective (z.peg b) :=
  fun _ _ h => (z.peg_eq.mp h).2
lemma pos_inj (u : z.Key) : Function.Injective (z.pos u) := by
  intro i j eq
  simpa [pos] using eq

@[simp] lemma orig_ne_peg (e : Aux.V I) (a : Node) (b : Block I s.k) (i : Peg s) :
    z.orig e a ≠ z.peg b i := by simp [orig,peg]
@[simp] lemma orig_ne_pos (e : Aux.V I) (a : Node) (u : z.Key) (i : Fin (z.Len u)) :
    z.orig e a ≠ z.pos u i := by simp [orig,pos]
@[simp] lemma peg_ne_pos (b : Block I s.k) (j : Peg s) (u : z.Key) (i : Fin (z.Len u)) :
    z.peg b j ≠ z.pos u i := by simp [peg,pos]

@[simp] lemma peg_ne_orig (e : Aux.V I) (a : Node) (b : Block I s.k) (i : Peg s) :
    z.peg b i ≠ z.orig e a := (z.orig_ne_peg _ _ _ _).symm
@[simp] lemma pos_ne_orig (e : Aux.V I) (a : Node) (u : z.Key) (i : Fin (z.Len u)) :
    z.pos u i ≠ z.orig e a := (z.orig_ne_pos _ _ _ _).symm
@[simp] lemma pos_ne_peg (b : Block I s.k) (j : Peg s) (u : z.Key) (i : Fin (z.Len u)) :
    z.pos u i ≠ z.peg b j := (z.peg_ne_pos _ _ _ _).symm

@[simp] lemma gap_eq {e f : Aux.V I} {b c : Bool} :
    z.gap e b = z.gap f c ↔ e=f ∧ b=c := by
  constructor
  · intro eq
    have same := congrArg z.owner eq
    have h := Sum.inl.inj (by simpa only [owner_gap] using same : Sum.inl e = (Sum.inl f : Block I s.k))
    exact ⟨h,by simpa using congrArg z.paint eq⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- Eliminate a physical vertex into its three possible sorts. -/
theorem cases_pos {P : V → Prop} (x : V)
    (a : ∀ e j, P (z.orig e j)) (b : ∀ u j, P (z.peg u j))
    (c : ∀ u j, P (z.pos u j)) : P x := by
  obtain ⟨⟨e,j⟩ | (⟨u,j⟩ | ⟨u,j⟩),rfl⟩ := z.label.surjective x
  · exact a _ _
  · exact b _ _
  · exact c _ _

variable [DecidableEq V]

lemma mem_pegs {b : Block I s.k} {x : V} : x ∈ z.pegs b ↔ ∃ j, z.peg b j = x := by
  simp [pegs]

lemma mem_bin {u : z.Key} {x : V} : x ∈ z.bin u ↔ ∃ j, z.pos u j = x := by simp [bin]

lemma mem_centers {u : z.Key} {x : V} : x ∈ z.centers u ↔
    (x ∈ z.pegs (Site.block u) ∨ z.entry u = some x) ∨ z.exit u = some x := by
  simp [centers,or_assoc]

@[simp] lemma peg_mem (b : Block I s.k) (i : Peg s) :
    z.peg b i ∈ z.pegs b := z.mem_pegs.mpr ⟨i,rfl⟩
@[simp] lemma pos_mem (u : z.Key) (i : Fin (z.Len u)) :
    z.pos u i ∈ z.bin u := z.mem_bin.mpr ⟨i,rfl⟩
@[simp] lemma front_mem (u : z.Key) : z.front u ∈ z.bin u := z.pos_mem u _
@[simp] lemma back_mem (u : z.Key) : z.back u ∈ z.bin u := z.pos_mem u _
@[simp] lemma gap_mem (e : Aux.V I) (b : Bool) : z.gap e b ∈ z.bin (z.plain e seam) :=
  z.pos_mem _ _

lemma peg_owner {b : Block I s.k} {x : V} (h : x ∈ z.pegs b) : z.owner x = b := by
  obtain ⟨i,rfl⟩ := z.mem_pegs.mp h
  exact z.owner_peg _ _

lemma bin_owner {u : z.Key} {x : V} (h : x ∈ z.bin u) : z.owner x = Site.block u := by
  obtain ⟨i,rfl⟩ := z.mem_bin.mp h
  exact z.owner_pos _ _

lemma bin_size (u : z.Key) : (z.bin u).card = z.Len u := by
  simp [bin,card_image_of_injective _ (z.pos_inj _)]

lemma peg_size (b : Block I s.k) : (z.pegs b).card = 10*s.r := by
  simp [pegs,card_image_of_injective _ (z.peg_inj _),Peg]

lemma bins_disjoint {u v : z.Key} (ne : u ≠ v) : Disjoint (z.bin u) (z.bin v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,rfl⟩ := z.mem_bin.mp hx
  obtain ⟨j,eq⟩ := z.mem_bin.mp hy
  exact ne (z.pos_key eq.symm)

lemma bins_equal {u v : z.Key} {x : V} (a : x ∈ z.bin u) (b : x ∈ z.bin v) : u = v := by
  by_contra ne
  exact Finset.disjoint_left.mp (z.bins_disjoint ne) a b

lemma pegs_bin (b : Block I s.k) (u : z.Key) : Disjoint (z.pegs b) (z.bin u) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,rfl⟩ := z.mem_pegs.mp hx
  obtain ⟨j,e⟩ := z.mem_bin.mp hy
  exact z.pos_ne_peg _ _ _ _ e

omit [DecidableEq V] in
lemma strip_inj (b : Block I s.k) : Function.Injective (z.strip b) := by
  intro i j h
  simpa [strip] using h

lemma bank_mem {b : Block I s.k} {x : V} :
    x ∈ z.bank b ↔ ∃ j, x ∈ z.bin (z.strip b j) := by simp [bank]

lemma bank_owner {b : Block I s.k} {x : V} (h : x ∈ z.bank b) : z.owner x = b := by
  obtain ⟨j,hj⟩ := z.bank_mem.mp h
  rw [z.bin_owner hj,z.block_strip]

lemma pegs_bank (b c : Block I s.k) : Disjoint (z.pegs b) (z.bank c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩ := z.bank_mem.mp hy
  exact Finset.disjoint_left.mp (z.pegs_bin _ _) hx hj

omit [DecidableEq V] in
@[simp] lemma in_house [Fintype V] {b : Block I s.k} {x : V} :
    x ∈ z.house b ↔ z.owner x = b := by simp [house]

end LargeTransversals.Board

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## Realizing the ordinary block and the non-padding part of each terminal -/

open Gadget Comparison Plus Site
variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] {n : ℕ}
  (z : Board s I V n)

@[simp] theorem room_plain (e : Aux.V I) (a : Ordinary) :
    z.room e a.val = z.bin (z.plain e a) := by simp [room,a.property]

@[simp] theorem room_special (e : Aux.V I) :
    z.room e special = z.pegs (.inl e) ∪ z.bank (.inl e) := by simp [room]

lemma room_owner {e : Aux.V I} {a : Edge} {x : V} (mem : x ∈ z.room e a) :
    z.owner x = .inl e := by
  by_cases h : a=special
  · subst a
    rw [z.room_special] at mem
    exact (mem_union.mp mem).elim (fun m => z.peg_owner m) (fun m => z.bank_owner m)
  rw [show z.room e a = z.bin (z.plain e ⟨a,h⟩) from z.room_plain e ⟨a,h⟩] at mem
  exact z.bin_owner mem

lemma bank_size (b : Block I s.k) :
    (z.bank b).card = ∑ j, z.Len (z.strip b j) := by
  rw [bank,card_biUnion (fun i _ j _ ne => z.bins_disjoint ((z.strip_inj b).ne ne))]
  exact sum_congr rfl (fun _ _ => z.bin_size _)

lemma room_size (e : Aux.V I) (a : Edge) :
    (z.room e a).card = sizeOfEdge s a := by
  by_cases h : a = special
  · subst a
    rw [z.room_special,card_union_of_disjoint (z.pegs_bank _ _),z.peg_size,z.bank_size,
      sizeOfEdge,ite_eq_left heavy_special,add_comm]
    exact z.d.sum
  rw [show z.room e a = z.bin (z.plain e ⟨a,h⟩) from z.room_plain e ⟨a,h⟩, z.bin_size]
  rfl

lemma plain_bank (e : Aux.V I) (a : Ordinary) (b : Block I s.k) :
    Disjoint (z.bin (z.plain e a)) (z.bank b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj⟩ := z.bank_mem.mp hy
  have := z.bins_equal hx hj
  contradiction

lemma plain_special (e : Aux.V I) (a : Ordinary) :
    Disjoint (z.room e a.val) (z.room e special) := by
  rw [z.room_plain,z.room_special,Finset.disjoint_union_right]
  exact ⟨(z.pegs_bin _ _).symm,z.plain_bank _ _ _⟩

lemma room_disjoint (e : Aux.V I) (i j : Edge) (ne : i ≠ j) :
    Disjoint (z.room e i) (z.room e j) := by
  by_cases u : i = special
  · subst i
    exact (z.plain_special _ ⟨j,ne.symm⟩).symm
  by_cases v : j = special
  · subst j
    exact z.plain_special _ ⟨i,ne⟩
  rw [show z.room e i = _ from z.room_plain _ ⟨i,u⟩,
    show z.room e j = _ from z.room_plain _ ⟨j,v⟩]
  apply z.bins_disjoint
  intro eq
  exact ne (congrArg (fun x : Aux.V I × Ordinary => x.2.val) (Sum.inl.inj eq))

lemma orig_outside (v : Aux.V I) (u : Node) (e : Aux.V I) (j : Edge) :
    z.orig v u ∉ z.room e j := by
  by_cases h : j = special
  · subst j
    rw [z.room_special]
    simp [z.mem_pegs,z.mem_bin,z.bank_mem]
  rw [show z.room e j = _ from z.room_plain _ ⟨j,h⟩]
  simp [z.mem_bin]

def cell (e : Aux.V I) : Cell s V where
  node := z.orig e
  inj := z.orig_inj e
  box := z.room e
  size := z.room_size e
  separate := z.room_disjoint e
  external i := z.orig_outside e i e
  mark := z.front (z.strip (.inl e) 0)
  marked := by
    rw [z.room_special]
    exact mem_union_right _ (z.bank_mem.mpr ⟨0,z.front_mem _⟩)
  gap := z.gap e
  ends b := by
    change z.gap e b ∈ z.room e seam.val
    rw [z.room_plain]
    exact z.gap_mem e b
  distinct := fun h => Bool.false_ne_true (z.gap_eq.mp h).2

@[simp] lemma cell_node (e : Aux.V I) (i : Node) : (z.cell e).node i = z.orig e i := rfl
@[simp] lemma cell_box (e : Aux.V I) (a : Edge) : (z.cell e).box a = z.room e a := rfl
@[simp] lemma cell_mark (e : Aux.V I) : (z.cell e).mark = z.front (z.strip (.inl e) 0) := rfl
@[simp] lemma cell_gap (e : Aux.V I) (b : Bool) : (z.cell e).gap b = z.gap e b := rfl

lemma tail_owner {t : Term s.k} {x : V} (h : x ∈ z.tail t) : z.owner x = .inr t :=
  (mem_union.mp h).elim (fun m => z.peg_owner m) (fun m => z.bank_owner m)

lemma tail_size (t : Term s.k) : (z.tail t).card = s.T := by
  rw [tail,card_union_of_disjoint (z.pegs_bank _ _),z.peg_size,z.bank_size]
  change 10*s.r + (∑ _j : Place s, 50*s.k*s.W) = s.T
  rw [sum_const,card_univ,smul_eq_mul,Scale.T]
  simp only [Place,Fintype.card_fin]
  ring

lemma mem_cell (e : Aux.V I) (x : V) : z.owner x = .inl e ↔ x ∈ (z.cell e).region := by
  constructor
  · refine z.cases_pos (P:=fun x => z.owner x = .inl e → x ∈ (z.cell e).region) x ?_ ?_ ?_
    · intro f u same
      rw [z.owner_orig] at same
      have := Sum.inl.inj same
      subst f
      exact (z.cell e).node_mem u
    · intro b j same
      rw [z.owner_peg] at same
      subst b
      apply (z.cell e).box_region special
      rw [z.cell_box,z.room_special]
      exact mem_union_left _ (z.peg_mem _ _)
    intro u i same
    rw [z.owner_pos] at same
    rcases u with ⟨v,a⟩ | (⟨b,j⟩|j)
    · have eq : v=e := Sum.inl.inj same
      subst v
      apply (z.cell e).box_region a.val
      rw [z.cell_box,z.room_plain]
      exact z.pos_mem _ _
    · change b = .inl e at same
      subst b
      apply (z.cell e).box_region special
      rw [z.cell_box,z.room_special]
      exact mem_union_right _ (z.bank_mem.mpr ⟨j,z.pos_mem _ _⟩)
    contradiction
  intro h
  rcases mem_union.mp h with old | boxes
  · obtain ⟨j,rfl⟩ := ((z.cell e).mem_old _).mp old
    exact z.owner_orig e j
  obtain ⟨a,_,ha⟩ := (z.cell e).mem_parts.mp boxes
  exact z.room_owner ha

lemma house_cell [Fintype V] (e : Aux.V I) :
    z.house (.inl e) = (z.cell e).region := by ext; rw [z.in_house,z.mem_cell]

end LargeTransversals.Board

end

section

namespace LargeTransversals.Site
open Finset SimpleGraph
open scoped Sym2

/-! ## Counting all vertices before relabelling them by Fin n -/

open Gadget Comparison Plus
variable {s : Scale} {I : Type} [Fintype I] {n : ℕ}

lemma ordinary_order (s : Scale) :
    20 + (∑ a : Ordinary, sizeOfEdge s a.val) + heavySize s = s.W + 6*s.D := by
  have sub : ∑ a ∈ univ.erase special, sizeOfEdge s a =
      ∑ a : Ordinary, sizeOfEdge s a.val :=
    sum_subtype _ (fun _ => by simp) _
  have all := sum_erase_add univ (sizeOfEdge s) (mem_univ special)
  rw [sub,show sizeOfEdge s special = heavySize s from
        ite_eq_left heavy_special] at all
  have sum := sum_filter_add_sum_filter_not univ (fun e => heavy e = true) (sizeOfEdge s)
  have a : ∑ e ∈ univ.filter (fun e => heavy e = true), sizeOfEdge s e =
      10*heavySize s := by
    unfold sizeOfEdge
    rw [sum_ite_of_true (fun x hx => (mem_filter.mp hx).2),sum_const,
      count_heavy,smul_eq_mul]
  have b : ∑ e ∈ univ.filter (fun e => ¬heavy e = true), sizeOfEdge s e =
      16*s.D := by
    unfold sizeOfEdge
    rw [sum_ite_of_false (fun x hx => (mem_filter.mp hx).2),sum_const,smul_eq_mul]
    simp only [Bool.not_eq_true,count_light]
  have := heavySize_spec s
  omega

lemma tiles_size (d : Piece.Division s n) :
    (∑ u : Tile s I d.extra, count d u) =
    Fintype.card (Aux.V I) * (∑ a : Ordinary, sizeOfEdge s a.val) +
    Fintype.card (Aux.V I) * (∑ j, d.special j) +
    Fintype.card (Term s.k) * ((10*s.r+1)*(50*s.k*s.W)) +
    ∑ j, d.padding j := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [count,sum_const,card_univ,smul_eq_mul,Place,Fintype.card_fin]
  ring

theorem points_size (d : Piece.Division s n) (m : Fintype.card I = s.m) :
    Fintype.card (Points I d) = n := by
  unfold Points
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
    show Fintype.card Node = 20 by decide,Fintype.card_prod,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [tiles_size]
  unfold Block
  rw [Fintype.card_sum,Aux.card_V,m]
  have ord := ordinary_order s
  have spl := d.sum
  have total := d.total
  unfold Size.unpadded Scale.T at total
  rw [show Fintype.card (Term s.k) = 2*(s.k+1) by
        simp [Term,Fintype.card_prod,mul_comm]]
  linarith only [total,congrArg (fun x => s.m.choose 2*x) ord,
    congrArg (fun x => s.m.choose 2*x) spl]

end LargeTransversals.Site

end
