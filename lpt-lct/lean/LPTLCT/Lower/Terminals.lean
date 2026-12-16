module

public import LPTLCT.Lower.Candidates

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Removing two terminal portions and closing up the remaining route -/

open Route Wire
variable {V : Type*} [DecidableEq V] [Fintype V] {x y u v : V} {a : Flux V}
    {G : SimpleGraph V} {A B U : Finset V} {b : Option (V × V)}

def restrictTo (a : Flux V) (C : Finset V) : Flux V :=
  fun i j => if i ∉ C ∧ j ∉ C then a i j else 0

/-- The only way out of a used terminal is one edge to the specified base. -/
structure LastBlock (a : Flux V) (A : Finset V) (x : V) : Prop where
  out : x ∉ A
  unique : ∀ i ∈ A, ∀ j ∉ A, 0 < a i j → j=x
  one : rim a A = 1

lemma LastBlock.drain (e : LastBlock a A x) (leg : Legal G a) (v : V) (hv : v ∉ A) :
    ∑ i ∈ A, a v i = atom x v := by
  by_cases eq : x=v
  · subst v
    have eq : rim a A = ∑ i ∈ A, a x i := by
      unfold rim flux
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single x _ (fun h => (h (mem_compl.mpr hv)).elim)]
      · exact leg.flip i x
      exact fun j hj ne => Nat.eq_zero_of_not_pos fun pos =>
        ne (e.unique i hi j (mem_compl.mp hj) pos)
    rw [← eq,e.one,atom_same]
  rw [atom,ite_eq_right eq]
  exact sum_eq_zero (fun i hi => Nat.eq_zero_of_not_pos fun pos =>
    eq (e.unique i hi v hv (by rw [leg.flip]; exact pos)).symm)

omit [Fintype V] in
lemma restrict_legal (leg : Legal G a) (C : Finset V) : Legal G (restrictTo a C) := by
  constructor
  · intro i j
    simp only [restrictTo,and_comm,leg.flip i j]
  intro i j e
  unfold restrictTo at e
  split at e
  · exact leg.2 i j e
  contradiction

omit [Fintype V] in
lemma restriction_balance (b : Option (V × V)) (S : Finset V) (h : mouths b S = 2)
    (i : V) (out : i ∉ S) : tip b i = 0 := by
  cases b with
  | none => rfl
  | some p =>
    rcases p with ⟨x,y⟩
    rw [mouths_some] at h
    have hx : x ∈ S := by by_contra no; rw [ite_eq_right no] at h; split at h <;> omega
    have hy : y ∈ S := by by_contra no; rw [ite_eq_right no] at h; split at h <;> omega
    have ex : x ≠ i := by rintro rfl; contradiction
    have ey : y ≠ i := by rintro rfl; contradiction
    simp [tip,ex,ey]

theorem close_balance (leg : Legal G a) (bal : Balanced a U b)
    (e : LastBlock a A x) (f : LastBlock a B y)
    (apart : Disjoint A B) (ox : x ∉ A ∪ B) (oy : y ∉ A ∪ B)
    (lost : mouths b (A ∪ B) = 2) :
    Balanced (restrictTo a (A ∪ B) + bar x y) (U \ (A ∪ B)) none := by
  intro i
  rw [row_add,row_bar,tip,add_zero]
  by_cases inn : i ∈ A ∪ B
  · have ex : x ≠ i := by rintro rfl; contradiction
    have ey : y ≠ i := by rintro rfl; contradiction
    simp [row,restrictTo,atom,inn,ex,ey]
  have cut : row (restrictTo a (A ∪ B)) i = ∑ j ∈ (A ∪ B)ᶜ, a i j := by
    simp only [row,restrictTo,inn,not_false_eq_true,true_and]
    rw [← sum_filter]
    congr 1
    ext
    simp
  have sum := sum_add_sum_compl (A ∪ B) (a i)
  have out := not_or.mp (mt mem_union.mpr inn)
  rw [sum_union apart,e.drain leg i out.1,f.drain leg i out.2] at sum
  have orig := bal i
  rw [restriction_balance b _ lost i inn,add_zero] at orig
  rw [cut,Nat.add_comm,sum]
  simpa [inn,row] using orig

omit [Fintype V] in
lemma close_connected (con : United a U) (leg : Legal G a)
    (xy : G.Adj x y) (S : Finset V)
    (exits : ∀ i ∈ S, ∀ j ∉ S, 0 < a i j → j=x ∨ j=y) :
    United (restrictTo a S + bar x y) (U \ S) := by
  intro P h i hi j hj base
  obtain ⟨keep,seam⟩ := take_closed h
  have eq := across (bar_legal xy) seam (bar_pos x y)
  let R := fun u => if u ∈ S then P x else P u
  have closed : ClosedBy a R := by
    intro u v edge
    unfold R
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu,hv,ite_true,ite_false]
    · exact id
    · rcases exits u hu v hv edge with rfl | rfl
      · exact id
      exact eq.mp
    · rcases exits v hv u hu (by rw [leg.flip]; exact edge) with rfl | rfl
      · exact id
      exact eq.mpr
    exact keep u v (by simp [restrictTo,hu,hv,edge])
  obtain ⟨iu,io⟩ := mem_sdiff.mp hi
  obtain ⟨ju,jo⟩ := mem_sdiff.mp hj
  have atI : R i := by simpa [R,io] using base
  simpa [R,jo] using con R closed i iu j ju atI

/-- The structural closing lemma. The terminal sets may contain unused
vertices and the actual cycle need not be a preselected candidate. -/
theorem close_path {Q : Route V} (p : Route.Path G Q)
    (bal : Balanced Q.wt Q.verts b) (xy : G.Adj x y)
    (e : LastBlock Q.wt A x) (f : LastBlock Q.wt B y)
    (apart : Disjoint A B) (ox : x ∉ A ∪ B) (oy : y ∉ A ∪ B)
    (lost : mouths b (A ∪ B) = 2) (many : 3 ≤ (Q.verts \ (A ∪ B)).card) :
    ∃ R, Cycle G R ∧ R.verts = Q.verts \ (A ∪ B) ∧ s(x,y) ∈ R.links ∧
      s(x,y) ∉ Q.links ∧ ∀ t ∈ R.links, t ≠ s(x,y) → t ∈ Q.links := by
  have real : Legal G Q.wt ∧ United Q.wt Q.verts := by
    obtain ⟨u,v,w,_,rfl⟩ := p
    exact ⟨read_legal w,read_united w⟩
  let c := restrictTo Q.wt (A ∪ B) + bar x y
  have ok : Legal G c := add_legal (restrict_legal real.1 _) (bar_legal xy)
  have eq := close_balance real.1 bal e f apart ox oy lost
  have con : United c (Q.verts \ (A ∪ B)) := by
    apply close_connected real.2 real.1 xy
    intro i hi j hj pos
    have out := not_or.mp (mt mem_union.mpr hj)
    exact (mem_union.mp hi).imp
      (fun h => e.unique i h j out.1 pos) (fun h => f.unique i h j out.2 pos)
  obtain ⟨R,hR,verts,flow⟩ := con.cycle ok eq many
  refine ⟨R,hR,verts,?_,?_,?_⟩
  · rw [← wt_pos,flow]
    exact Nat.add_pos_right _ (bar_pos _ _)
  · rw [← wt_pos]
    have le := con.simple ok eq many x y
    change restrictTo Q.wt (A ∪ B) x y + bar x y x y ≤ 1 at le
    rw [restrictTo,ite_eq_left (And.intro ox oy)] at le
    have := bar_pos x y
    omega
  intro t
  induction t using Sym2.inductionOn with
  | _ i j =>
    rw [← wt_pos,flow,← wt_pos]
    intro edge neq
    have zero : bar x y i j = 0 := Nat.eq_zero_of_not_pos (mt bar_iff.mp neq.symm)
    change 0 < restrictTo Q.wt (A ∪ B) i j + bar x y i j at edge
    rw [zero,add_zero,restrictTo] at edge
    split at edge <;> omega

end LargeTransversals

end

section

/-!
# Geometry of all terminal vertices

The full terminal house includes its padding, whereas the prescribed
terminal path uses exactly the large pieces and the pegs.
-/

namespace LargeTransversals.Board

open Finset SimpleGraph Comparison Plus Site Gadget
open scoped Classical

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ}
    (z : Board s I V n)

/-- The keys of the large pieces of terminal t. -/
noncomputable def largeKeys (t : Term s.k) : Finset z.Key :=
  univ.image (z.strip (.inr t))

lemma mem_largeKeys {t : Term s.k} {u : z.Key} :
    u ∈ z.largeKeys t ↔ ∃ j, z.strip (.inr t) j = u := by simp [largeKeys]

lemma largeKeys_card (t : Term s.k) : (z.largeKeys t).card = 10*s.r+1 := by
  rw [largeKeys,card_image_of_injective _ (z.strip_inj _),card_univ]
  exact Fintype.card_fin _

lemma large_key_kind {t : Term s.k} {u : z.Key} (h : u ∈ z.largeKeys t) :
    Site.block u = .inr t ∧ (∀ e a, u ≠ z.plain e a) := by
  obtain ⟨j,rfl⟩ := z.mem_largeKeys.mp h
  exact ⟨rfl,by intro _ _ h; contradiction⟩

lemma small_key_kind {t : Term s.k} {u : z.Key}
    (block : Site.block u = .inr t) (small : u ∉ z.largeKeys t) :
    ∃ j, u = z.spare j := by
  rcases u with ⟨v,a⟩ | (⟨b,j⟩ | j)
  · contradiction
  · change b = .inr t at block
    subst b
    exact False.elim (small (z.mem_largeKeys.mpr ⟨j,rfl⟩))
  · exact ⟨j,rfl⟩

variable [DecidableEq V]

lemma large_bin_size {t : Term s.k} {u : z.Key} (large : u ∈ z.largeKeys t) :
    (z.bin u).card = 50*s.k*s.W := by
  obtain ⟨j,rfl⟩ := z.mem_largeKeys.mp large
  exact z.bin_size _

lemma small_bin_size {t : Term s.k} {u : z.Key}
    (block : Site.block u = .inr t) (small : u ∉ z.largeKeys t) :
    (z.bin u).card ≤ 2*s.D := by
  obtain ⟨j,rfl⟩ := z.small_key_kind block small
  rw [z.bin_size]
  exact (z.d.bounds j).2

lemma terminal_bin_size {t : Term s.k} {u : z.Key}
    (block : Site.block u = .inr t) : (z.bin u).card ≤ s.T := by
  have bound : (z.bin u).card ≤ 50*s.k*s.W := by
    by_cases large : u ∈ z.largeKeys t
    · exact (z.large_bin_size large).le
    have := z.small_bin_size block large
    have := s.piece_gap
    omega
  unfold Scale.T
  have hi : 50*s.k*s.W ≤ (10*s.r+1)*50*s.k*s.W :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by simp))
  omega

variable [Fintype V]

theorem terminal_house (t : Term s.k) :
    z.house (.inr t) = z.pegs (.inr t) ∪ z.bankAll (.inr t) := by
  ext x
  rw [z.in_house,mem_union]
  constructor
  · refine z.cases_pos (P := fun v => z.owner v = .inr t →
        v ∈ z.pegs (.inr t) ∨ v ∈ z.bankAll (.inr t)) x ?_ ?_ ?_
    · intro e i h
      simp at h
    · intro b j h
      rw [z.owner_peg] at h
      exact .inl (h ▸ z.peg_mem b j)
    · intro u i h
      rw [z.owner_pos] at h
      refine .inr (z.in_bankAll.mpr ⟨u,h,?_,z.pos_mem _ _⟩)
      intro e a he
      rw [he,z.block_plain] at h
      contradiction
  · exact fun h => h.elim (fun p => z.peg_owner p) (fun a => z.bankAll_owner a)

lemma terminal_bank_sub (t : Term s.k) :
    z.bankAll (.inr t) ⊆ z.house (.inr t) := by
  rw [z.terminal_house]
  exact subset_union_right

lemma terminal_bin_sub {t : Term s.k} {u : z.Key}
    (h : Site.block u = .inr t) : z.bin u ⊆ z.house (.inr t) :=
  fun _ m => z.in_house.mpr ((z.bin_owner m).trans h)

omit [DecidableEq V] in
lemma terminal_gap_out (t : Term s.k) :
    z.gap (z.L.anchor t.1) t.2 ∉ z.house (.inr t) := by simp

omit [DecidableEq V] in
lemma terminal_front_in (t : Term s.k) :
    z.front (z.strip (.inr t) 0) ∈ z.house (.inr t) := by simp

end LargeTransversals.Board

end

section

/-! # Counting the vertices that a single terminal can contribute -/

namespace LargeTransversals.Board

open Finset SimpleGraph Comparison Plus Site
open scoped Classical

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]
    {n : ℕ} (z : Board s I V n)

noncomputable def mainVisits (Q : Route V) (t : Term s.k) :=
  z.visits Q (.inr t) ∩ z.largeKeys t

noncomputable def padVisits (Q : Route V) (t : Term s.k) :=
  z.visits Q (.inr t) \ z.largeKeys t

lemma terminal_visit_sum (Q : Route V) (t : Term s.k) :
    (z.mainVisits Q t).card + (z.padVisits Q t).card = (z.visits Q (.inr t)).card := by
  rw [add_comm]
  exact card_sdiff_add_card_inter _ _

lemma terminal_piece_small {Q : Route V} (big : s.T < Q.order) (t : Term s.k) :
    ∀ u ∈ z.bankKeys (.inr t), (z.bin u).card < Q.order :=
  fun _ h => (z.terminal_bin_size (z.mem_bankKeys.mp h).1).trans_lt big

lemma terminal_large_visits (Q : Route V) (t : Term s.k) :
    ((z.mainVisits Q t).biUnion z.bin).card ≤ (z.mainVisits Q t).card * (50*s.k*s.W) :=
  card_biUnion_le_card_mul _ _ _ fun _ h => (z.large_bin_size (mem_inter.mp h).2).le

lemma terminal_extra_visits (Q : Route V) (t : Term s.k) :
    ((z.padVisits Q t).biUnion z.bin).card ≤ (z.padVisits Q t).card * (2*s.D) := by
  apply card_biUnion_le_card_mul
  intro u h
  obtain ⟨used,no⟩ := mem_sdiff.mp h
  exact z.small_bin_size (z.mem_bankKeys.mp (z.mem_visits.mp used).1).1 no

variable [Fintype V]

lemma terminal_covered (Q : Route V) (t : Term s.k) :
    z.house (.inr t) ∩ Q.verts ⊆
      (z.mainVisits Q t).biUnion z.bin ∪ (z.padVisits Q t).biUnion z.bin ∪ z.pegs (.inr t) := by
  intro x hx
  obtain ⟨block,used⟩ := mem_inter.mp hx
  rw [z.terminal_house,mem_union] at block
  rcases block with peg|bank
  · exact mem_union_right _ peg
  obtain ⟨u,home,kind,inside⟩ := z.in_bankAll.mp bank
  have key := z.mem_bankKeys.mpr ⟨home,kind⟩
  have visit : u ∈ z.visits Q (.inr t) :=
    z.mem_visits.mpr ⟨key,x,mem_inter.mpr ⟨inside,used⟩⟩
  apply mem_union_left
  by_cases main : u ∈ z.largeKeys t
  · exact mem_union_left _ (mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨visit,main⟩,inside⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_sdiff.mpr ⟨visit,main⟩,inside⟩)

theorem terminal_used_bound (Q : Route V) (t : Term s.k) :
    (z.house (.inr t) ∩ Q.verts).card ≤
      (z.mainVisits Q t).card * (50*s.k*s.W) + (z.padVisits Q t).card * (2*s.D) + 10*s.r := by
  have a := (card_union_le _ _).trans
    (Nat.add_le_add (z.terminal_large_visits Q t) (z.terminal_extra_visits Q t))
  exact (card_le_card (z.terminal_covered Q t)).trans
    ((card_union_le _ _).trans (Nat.add_le_add a (z.peg_size _).le))

end LargeTransversals.Board

end

section

/-! # A saturated terminal has just one attachment on the competitor -/

namespace LargeTransversals.Board.Works

open Finset SimpleGraph Comparison Plus Site

variable {s : Scale} {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n} {bottom : SimpleGraph V}
    {Q : Route V} {b : Option (V × V)} (w : z.Works d h)

lemma terminal_outside (base : z.Base bottom) (p : Play (w.graph bottom) Q b) (t : Term s.k)
    (tight : flux Q.wt (z.pegs (.inr t)) (z.bankAll (.inr t))ᶜ = 0)
    (x : V) (hx : x ∈ z.house (.inr t)) (y : V) (hy : y ∉ z.house (.inr t))
    (pos : 0 < Q.wt x y) :
    x = z.front (z.strip (.inr t) 0) ∧ y = z.gap (z.L.anchor t.1) t.2 := by
  have edge := p.legal.2 x y pos
  have bank : x ∈ z.bankAll (.inr t) := by
    rw [z.terminal_house,mem_union] at hx
    refine hx.resolve_left ?_
    intro peg
    have away : y ∈ (z.bankAll (.inr t))ᶜ :=
      mem_compl.mpr (fun m => hy (z.terminal_bank_sub _ m))
    exact (pos.trans_le (flux_one _ peg away)).ne tight.symm
  obtain ⟨u,hu,kind,inside⟩ := z.in_bankAll.mp bank
  have outside : y ∉ z.bin u := fun h => hy (z.terminal_bin_sub hu h)
  have both := w.bin_exit base u kind x inside y outside edge
  rw [hu,mem_union] at both
  have portal := both.resolve_left (fun m => hy (z.in_house.mpr (z.peg_owner m)))
  have gap : y = z.gap (z.L.anchor t.1) t.2 := by simpa [portals] using portal
  rcases w.portal_side base (.inr t) y portal x bank edge.symm with h | ⟨_,e⟩
  · exact ⟨h.1,gap⟩
  · contradiction

theorem terminal_last (base : z.Base bottom) (p : Play (w.graph bottom) Q b) (t : Term s.k)
    (tight : flux Q.wt (z.pegs (.inr t)) (z.bankAll (.inr t))ᶜ = 0)
    (one : mouths b (z.house (.inr t)) = 1) :
    LastBlock Q.wt (z.house (.inr t)) (z.gap (z.L.anchor t.1) t.2) := by
  have exit := w.terminal_outside base p t tight
  refine ⟨z.terminal_gap_out t,fun x hx y hy e => (exit x hx y hy e).2,?_⟩
  have eq := rim_single Q.wt (z.house (.inr t))
    (z.terminal_front_in t) (z.terminal_gap_out t) exit
  have bound := eq.le.trans (Q.wt_le _ _)
  have parity := p.legal.parity p.degree (z.house (.inr t))
  omega

end LargeTransversals.Board.Works

end

section

/-!
# The terminal count in Section 5

All large and padding pieces are counted, even at the terminal which
may contain arbitrarily many extra pieces. The contribution of the
visited vertices is bounded before requiring that the route leave
the terminal. Hence non-containment follows from the count itself.
-/

namespace LargeTransversals.Board.Works

open Finset SimpleGraph Comparison Plus Site
open scoped Classical

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n} {bottom : SimpleGraph V}
    {Q : Route V} {b : Option (V × V)} (w : z.Works d h)
    (base : z.Base bottom) (p : Play (w.graph bottom) Q b)
    (big : s.T < Q.order) (t : Term s.k)

include base p big in
lemma terminal_budget :
    2 * ((z.mainVisits Q t).card + (z.padVisits Q t).card) +
        flux Q.wt (z.pegs (.inr t)) (z.bankAll (.inr t))ᶜ ≤
      20*s.r + 1 + mouths b (z.house (.inr t)) := by
  have hit := w.incidence base p (.inr t) (z.terminal_piece_small big t)
  rw [z.terminal_portal_card] at hit
  rw [z.terminal_visit_sum]
  exact hit.trans (Nat.add_le_add_left (mouths_mono _ (z.terminal_bank_sub t)) _)

/-- The input to the arithmetic terminal lemmas, derived from the actual board. -/
noncomputable def terminal : Comparison.Terminal s where
  ends := mouths b (z.house (.inr t))
  large := (z.mainVisits Q t).card
  extras := (z.padVisits Q t).card
  used := (z.house (.inr t) ∩ Q.verts).card
  atMostTwo := mouths_le _ _
  exits := le_trans (Nat.le_add_right _ _) (w.terminal_budget base p big t)
  order := z.terminal_used_bound Q t

theorem terminal_used :
    (w.terminal base p big t).used = (z.house (.inr t) ∩ Q.verts).card := rfl

theorem terminal_ends :
    (w.terminal base p big t).ends = mouths b (z.house (.inr t)) := rfl

theorem terminal_large :
    (w.terminal base p big t).large = (z.mainVisits Q t).card := rfl

include base p big in
theorem terminal_cap : (z.house (.inr t) ∩ Q.verts).card ≤ s.T :=
  (w.terminal base p big t).cap

include base p big in
lemma terminal_out : ∃ y ∈ Q.verts, y ∉ z.house (.inr t) := by
  by_contra! all
  have bound := w.terminal_cap base p big t
  rw [inter_eq_right.mpr (show Q.verts ⊆ z.house (.inr t) from fun y hy => all y hy)] at bound
  exact big.not_ge bound

include base p big in
theorem terminal_leave (hit : ∃ x ∈ Q.verts, x ∈ z.house (.inr t)) :
    0 < rim Q.wt (z.house (.inr t)) := by
  obtain ⟨x,hx,y,hy,pos⟩ := p.together.crosses _ hit (w.terminal_out base p big t)
  exact pos.trans_le (rim_entry Q.wt hx hy)

theorem terminal_has_end (all : 10*s.r+1 ≤ (w.terminal base p big t).large) :
    1 ≤ mouths b (z.house (.inr t)) := by
  have hits := w.terminal_budget base p big t
  rw [terminal_large] at all
  omega

theorem terminal_full (all : 10*s.r+1 ≤ (w.terminal base p big t).large)
    (one : mouths b (z.house (.inr t)) = 1) :
    LastBlock Q.wt (z.house (.inr t)) (z.gap (z.L.anchor t.1) t.2) := by
  have hits := w.terminal_budget base p big t
  rw [terminal_large] at all
  exact w.terminal_last base p t (by omega) one

end LargeTransversals.Board.Works

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-!
## From individual incidences to an intact traversal

The excess at the pegs bounds all other interblock edges. If it is zero
the long replacement behaves in the competitor just like a single edge.
-/
open Plus Comparison Site Gadget Switching
variable {s : Scale} {I V : Type} [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} (z : Board s I V n) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) {Q : Route V} {b : Option (V × V)}
    (p : Play (w.graph z.bottom) Q b)

omit [Fintype I] [Fintype V] in
lemma bank_region (e : Aux.V I) : z.bankAll (.inl e) ⊆ (z.cell e).region := by
  intro x hx
  exact (z.mem_cell _ _).mp (z.bankAll_owner hx)

omit [Fintype I] [Fintype V] in
lemma peg_region (e : Aux.V I) : z.pegs (.inl e) ⊆ (z.cell e).region :=
  fun _ hx => (z.mem_cell _ _).mp (z.peg_owner hx)

include good p

theorem residual (size : s.W+6*s.D < Q.order) (e : Aux.V I) :
    flux Q.wt (z.pegs (.inl e)) (z.bankAll (.inl e))ᶜ ≤
      2 * z.loss Q e + mouths b (z.cell e).region := by
  by_cases hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region
  · have small : ∀ u ∈ z.bankKeys (.inl e), (z.bin u).card < Q.order := by
      intro u hu
      exact (card_le_card ((z.bin_bank hu).trans (z.bank_region e))).trans_lt
        ((z.cell e).region_size.trans_lt size)
    have cnt := w.incidence (z.base good) p (.inl e) small
    rw [z.portal_card] at cnt
    have := mouths_mono b (z.bank_region e)
    have := z.coverage Q e hit
    omega
  have zero : flux Q.wt (z.pegs (.inl e)) (z.bankAll (.inl e))ᶜ = 0 :=
    flux_zero (fun x hx _ _ edge => hit ⟨x,p.degree.active edge,z.peg_region _ hx⟩)
  rw [zero]
  exact Nat.zero_le _

theorem non_tour_budget (size : s.W+6*s.D < Q.order) (e : Aux.V I) :
    (Plus.network z.P z.L).cutDegree (Census.nonTour ((z.bus good w).links Q)) (.inl e) ≤
      2*z.loss Q e + Network.endDegree ((z.bus good w).ends b) (.inl e) := by
  rw [(z.bus good w).ends_eq,(z.bus good w).block_eq]
  apply (z.nonTour_flux good w p e).trans
  exact (flux_mono_right _ _ (compl_le_compl (z.bank_region e))).trans
    (z.residual good w p size e)

theorem intact (size : s.W+6*s.D < Q.order) (e : Aux.V I)
    (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) (full : z.loss Q e = 0)
    (noEnds : Network.endDegree ((z.bus good w).ends b) (.inl e) = 0)
    (noAttach : (Plus.network z.P z.L).cutDegree
      (Census.attachments ((z.bus good w).links Q)) (.inl e) = 0) :
    Intact (z.cell e) (w.graph z.bottom) Q b ((z.bus good w).ins Q e)
      ((z.bus good w).outs Q e) := by
  have ends : mouths b (z.cell e).region = 0 := by
    rw [(z.bus good w).ends_eq,(z.bus good w).block_eq] at noEnds
    exact noEnds
  have freeze : ∀ x ∈ z.pegs (.inl e), ∀ y ∉ z.bankAll (.inl e), ¬0 < Q.wt x y := by
    intro x hx y hy pos
    have debt := z.residual good w p size e
    rw [full,ends] at debt
    exact not_lt.mpr debt (pos.trans_le (flux_one _ hx (mem_compl.mpr hy)))
  refine ⟨p,((z.cell e).region_size.trans_lt size),ends,z.no_loss _ _ hit full,
    ?_,z.intact_port good w p e,?_⟩
  · intro a x hx y hy pos
    rw [z.cell_node,z.cell_node]
    by_cases specialCase : a = special
    · subst a
      rw [z.cell_box,z.room_special,← z.ordinary_bank] at hx hy
      obtain ⟨noPeg,out⟩ := not_or.mp (mt mem_union.mpr hy)
      have bank := (mem_union.mp hx).resolve_left (fun h => freeze x h y out pos)
      obtain ⟨u,eq,kind,inU⟩ := z.in_bankAll.mp bank
      have avoids : y ∉ z.bin u := fun h => out (z.in_bankAll.mpr ⟨u,eq,kind,h⟩)
      have dest := w.bin_exit (z.base good) u kind x inU y avoids (p.legal.2 _ _ pos)
      rw [eq] at dest
      have pair := (mem_union.mp dest).resolve_left noPeg
      simpa only [portals,mem_insert,mem_singleton] using pair
    let a' : Ordinary := ⟨a,specialCase⟩
    rw [z.cell_box,show z.room e a = z.bin (z.plain e a') from z.room_plain _ a'] at hx hy
    rcases w.plain_exit (z.base good) e a' x hx y hy (p.legal.2 _ _ pos) with
      side | side | peg | ⟨t,eq,px,py⟩
    · exact Or.inl side
    · exact Or.inr side
    · have out : x ∉ z.bankAll (.inl e) := by
        rw [z.ordinary_bank]
        exact Finset.disjoint_left.mp (z.plain_bank e a' _) hx
      exact False.elim (freeze y peg x out (by rw [p.legal.flip]; exact pos))
    rw [px,py] at pos
    exact False.elim (z.no_seam_leg good w p e noAttach t eq.symm pos)
  · intro x hx pos
    exact w.mark_forced (z.base good) e x hx ((p.legal.2 _ _ pos).symm)

theorem score (aGood : Aux.Good z.P s.len) (m : Fintype.card I = s.m)
    (size : s.W+6*s.D < Q.order) (big : s.T < Q.order) :
    z.Score good w Q b (z.loss Q) (w.terminal (z.base good) p big) where
  aGood := aGood
  play := p
  order := m
  beyond := size
  cap := big
  mass := z.mass Q
  unvisited := z.loss_empty Q
  budget := z.non_tour_budget good w p size
  intact := z.intact good w p size
  Tused := w.terminal_used _ _ _
  Tends := w.terminal_ends _ _ _

end LargeTransversals.Board

end

section

namespace LargeTransversals.Comparison.Scale
open Finset SimpleGraph
open scoped Sym2

/-! ## A competing route cannot be confined to one block -/

lemma above (s : Scale) :
    1000 * (s.r:ℝ) * s.k * s.W ≤ s.peak := by
  have hr := s.rpos
  have hk := s.kpos
  have a : 10000*s.r ≤ s.a := by
    have f : s.r ≤ s.r^2 * s.k :=
      (show s.r ≤ s.r^2 from Nat.le_self_pow (by decide) _).trans
        (by simpa using Nat.mul_le_mul_left (s.r^2) hk)
    have h := s.large
    rw [Nat.mul_assoc] at h
    have := s.many
    omega
  have m : 4000*s.r*s.k ≤ s.m := by
    have ma := (Size.scale_bounds s).2
    linarith only [Nat.mul_le_mul_left s.k a,ma,Nat.zero_le (s.r*s.k)]
  have k₁ : 1 ≤ s.r*s.k := Nat.mul_pos hr hk
  have m₂ : (2:ℝ) ≤ s.m := by exact_mod_cast (show 2 ≤ s.m by
    have := Nat.mul_le_mul_left 4000 k₁
    rw [← Nat.mul_assoc] at this
    omega)
  have w : 8*s.D ≤ s.W := Nat.mul_le_mul_right s.D (show 8 ≤ 20*s.a by omega)
  have w' : (8:ℝ)*s.D ≤ s.W := by exact_mod_cast w
  have m' : (4000:ℝ)*s.r*s.k ≤ s.m := by exact_mod_cast m
  have lo : (s.W:ℝ)/2 ≤ s.W-4*(s.D:ℝ) := by linarith
  have high := s.profile 0
  calc
    _ = (s.W:ℝ)/2 * (4000*s.r*s.k) * 1 / 2 := by ring
    _ ≤ (s.W:ℝ)/2 * s.m * (s.m-1) / 2 := by gcongr; linarith
    _ ≤ ((s.W:ℝ)-4*s.D) * s.m * (s.m-1) / 2 := by
      have : 0 ≤ (s.m:ℝ)-1 := by linarith
      gcongr
    _ = score s.m s.W s.D 0 := by unfold score; ring
    _ ≤ _ := high.trans_le (sub_le_self _ (by positivity))

theorem big_competitor (s : Scale) {u : ℕ} (top : s.peak ≤ u) :
    s.W+6*s.D < u ∧ s.T < u ∧ 3 ≤ u := by
  have enough : 1000*s.r*s.k*s.W ≤ u := by exact_mod_cast (s.above.trans top)
  have cap := s.T_upper
  have pos := Nat.mul_le_mul_right s.W (show 1 ≤ s.r*s.k from Nat.mul_pos s.rpos s.kpos)
  have d : s.D ≤ s.W := (Nat.one_mul _).symm.le.trans
    (Nat.mul_le_mul_right _ (by have := s.many; omega : 1 ≤ 20*s.a))
  have hw := s.width
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma big_path (s : Scale) {u : ℕ} (top : s.peak + 2*s.T ≤ (u:ℝ)) :
    s.W+6*s.D < u ∧ s.T < u ∧ 2*s.T+3 ≤ u := by
  have high : s.peak ≤ (u:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) top
  obtain ⟨ordinary,tips,_⟩ := s.big_competitor high
  have pos : 1 ≤ s.r*s.k*s.W := Nat.mul_pos (Nat.mul_pos s.rpos s.kpos) s.width
  have floor : (3:ℝ) ≤ s.peak := by
    apply le_trans _ s.above
    have one : (1:ℝ) ≤ s.r*s.k*s.W := by exact_mod_cast pos
    linarith
  exact ⟨ordinary,tips,by
    exact_mod_cast (show 2*(s.T:ℝ)+3 ≤ u by linarith only [floor,top])⟩

end LargeTransversals.Comparison.Scale

end

section

/-!
# Closing the core of a path with both prescribed terminal attachments

The sets removed from the route are the actually visited parts of the
two terminal houses. This permits arbitrary padding in either house.
-/

namespace LargeTransversals.Board

open Finset SimpleGraph Comparison Plus Site
open scoped Sym2

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype V]
    {n d h : ℕ} {z : Board s I V n} {bottom : SimpleGraph V}
    {Q : Route V} {b : Option (V × V)}

omit [Fintype I] [DecidableEq V] in
lemma terminal_apart (z : Board s I V n) {t u : Term s.k} (ne : t ≠ u) :
    Disjoint (z.house (.inr t)) (z.house (.inr u)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact ne (Sum.inr.inj ((z.in_house.mp hx).symm.trans (z.in_house.mp hy)))

lemma originals_off_terminal (z : Board s I V n) (e : Finset I) (t : Term s.k) :
    Disjoint (z.labelling.originals e) (z.house (.inr t)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  change x ∈ (z.cell (z.pick e)).old at hx
  have eq : z.owner x = .inl (z.pick e) :=
    (z.mem_cell (z.pick e) x).mpr (mem_union_left _ hx)
  have other := z.in_house.mp hy
  cases (eq.symm.trans other)

namespace Works

variable (w : z.Works d h) (base : z.Base bottom) (p : Play (w.graph bottom) Q b)

theorem terminal_pair (big : s.T < Q.order) (t u : Term s.k) (ne : t ≠ u)
    (all₁ : 10*s.r+1 ≤ (w.terminal base p big t).large)
    (all₂ : 10*s.r+1 ≤ (w.terminal base p big u).large) :
    LastBlock Q.wt (z.house (.inr t)) (z.gap (z.L.anchor t.1) t.2) ∧
    LastBlock Q.wt (z.house (.inr u)) (z.gap (z.L.anchor u.1) u.2) ∧
    mouths b (z.house (.inr t) ∪ z.house (.inr u)) = 2 := by
  have left := w.terminal_has_end base p big t all₁
  have right := w.terminal_has_end base p big u all₂
  have cap := mouths_le b (z.house (.inr t) ∪ z.house (.inr u))
  have add : mouths b (z.house (.inr t) ∪ z.house (.inr u)) =
      mouths b (z.house (.inr t)) + mouths b (z.house (.inr u)) :=
    sum_union (z.terminal_apart ne)
  exact ⟨w.terminal_full base p big t all₁ (by omega),
    w.terminal_full base p big u all₂ (by omega), by omega⟩

theorem closed_path (path : Route.Path (w.graph bottom) Q) (big : s.T < Q.order)
    (extra : 2*s.T+3 ≤ Q.order) (i : Fin (s.k+1))
    (all : ∀ side : Bool, 10*s.r+1 ≤ (w.terminal base p big (i,side)).large) :
    ∃ R, Route.Cycle (w.graph bottom) R ∧ Nonempty (Opening s z.labelling R Q) := by
  let t : Term s.k := (i,false)
  let u : Term s.k := (i,true)
  let A := z.house (.inr t)
  let B := z.house (.inr u)
  let e := z.L.anchor i
  have ne : t ≠ u := by simp [t,u]
  have apart : Disjoint A B := z.terminal_apart ne
  have out (v : Bool) : z.gap e v ∉ A ∪ B := by simp [A,B]
  obtain ⟨a,b',loss⟩ := w.terminal_pair base p big t u ne (all false) (all true)
  have capA : (A ∩ Q.verts).card ≤ s.T := w.terminal_cap base p big t
  have capB : (B ∩ Q.verts).card ≤ s.T := w.terminal_cap base p big u
  have split : Q.verts = (Q.verts \ (A ∪ B)) ∪ (A ∩ Q.verts ∪ B ∩ Q.verts) := by
    ext v
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have remain : 3 ≤ (Q.verts \ (A ∪ B)).card := by
    have count : Q.order ≤ (Q.verts \ (A ∪ B)).card +
        ((A ∩ Q.verts).card + (B ∩ Q.verts).card) := by
      have sub := congrArg Finset.card split
      exact sub.le.trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  obtain ⟨R,cy,verts,seam,removed,retained⟩ := close_path path p.degree
    (w.joint_edge bottom e) a b' apart (out false) (out true) loss remain
  refine ⟨R,cy,⟨(z.cell e).joint,?_,seam,removed,retained,z.marked_injective_tag e,
    A ∩ Q.verts,B ∩ Q.verts,?_,?_,?_,?_,capA,capB⟩⟩
  · exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
  · exact apart.mono inter_subset_left inter_subset_left
  · rw [verts]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply (mem_sdiff.mp hx).2
    exact mem_union.mpr ((mem_union.mp hy).imp
      (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1))
  · rw [verts]
    exact split
  · intro k _
    exact Finset.disjoint_union_right.mpr
      ⟨(z.originals_off_terminal k t).mono_right inter_subset_left,
       (z.originals_off_terminal k u).mono_right inter_subset_left⟩

end Works
end LargeTransversals.Board

end
