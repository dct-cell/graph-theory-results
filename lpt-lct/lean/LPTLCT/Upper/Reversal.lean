module

public import LPTLCT.Upper.Marks

@[expose] public section

section

/-! # Paths through the outside of a protected set -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V I : Type*} [DecidableEq V] {G G' : SimpleGraph V}
    {A H U : Finset V} {d : ℕ}

/-- A path between two distinct protected terminals that visits the
member A. Only its ends can lie on the protected set H. -/
structure Job (G : SimpleGraph V) (A H U : Finset V) where
  x : V
  y : V
  hx : x ∈ U
  hy : y ∈ U
  ne : x ≠ y
  p : G.Walk x y
  ext : Exterior H p
  hit : ¬ Disjoint p.support.toFinset A

namespace Job

def interior (j : Job G A H U) : Finset V := j.p.support.toFinset \ H

theorem visit (j : Job G A H U) (da : Disjoint A H) :
    ∃ x ∈ A, x ∈ j.interior := by
  obtain ⟨x,hx,ha⟩ := not_disjoint_iff.mp j.hit
  exact ⟨x,ha,mem_sdiff.mpr ⟨hx,disjoint_left.mp da ha⟩⟩

theorem count_le [Fintype I] (jobs : I → Job G A H U)
    (dis : Pairwise fun i j => Disjoint (jobs i).interior (jobs j).interior)
    (da : Disjoint A H) : Fintype.card I ≤ A.card := by
  choose f fa hf using fun i => (jobs i).visit da
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (dis ne) (hf i) (e.symm ▸ hf j)
  simpa using card_le_card_of_injOn f (s := univ) (t := A)
    (fun i _ => fa i) inj.injOn

def mapLe (j : Job G A H U) (le : G ≤ G') : Job G' A H U where
  x := j.x
  y := j.y
  hx := j.hx
  hy := j.hy
  ne := j.ne
  p := j.p.mapLe le
  ext := ⟨j.ext.1.mapLe le,by rw [Walk.support_mapLe_eq_support]; exact j.ext.2⟩
  hit := by rw [Walk.support_mapLe_eq_support]; exact j.hit

theorem mapLe_interior (j : Job G A H U) (le : G ≤ G') :
    (j.mapLe le).interior = j.interior := by
  simp only [interior,mapLe,Walk.support_mapLe_eq_support]

end Job

/-- Two different protected terminals can be joined by a long path. -/
def LongJoin (G : SimpleGraph V) (H U : Finset V) (d : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset ⊆ H ∧ d ≤ 2*p.length

theorem LongJoin.mapLe (h : LongJoin G H U d) (le : G ≤ G') : LongJoin G' H U d := by
  intro x hx y hy ne
  obtain ⟨p,hp,sub,len⟩ := h _ hx _ hy ne
  exact ⟨p.mapLe le,hp.mapLe le,by rwa [Walk.support_mapLe_eq_support],
    by rwa [Walk.length_mapLe]⟩

theorem LongJoin.of_twoOn [Fintype V] (g : TwoOn G H) :
    LongJoin G H H (circumference G H) :=
  fun _ hx _ hy => g.long_path hx hy

/-- Explicit finite version of the path packing inequality. -/
def Bound (d m n : ℕ) : Prop := d*m ≤ 10000*(n+d)*(Nat.log 2 d + 1)

end Pollution
end LargeTransversals.Upper

end

section

/-! # Controlling disjoint contacts with a fixed missed block -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V ι : Type*} [DecidableEq V] [Fintype V] [Fintype ι] {G : SimpleGraph V}
    {A J : Finset V} {σ : ℕ}

omit [Fintype V] in
/-- Choose a linkage by trimming one connecting walk in each of the disjoint
connected regions. -/
theorem links_of_connected (s : ι → Finset V) (cs : ∀ i, ConnectedOn G (s i))
    (da : ∀ i, ¬ Disjoint (s i) A) (dj : ∀ i, ¬ Disjoint (s i) J)
    (ds : Pairwise fun i j => Disjoint (s i) (s j)) :
    Nonempty (Linkage G A J (Fintype.card ι)) := by
  have one : ∀ i, ∃ l : Link G A J, l.verts ⊆ s i := by
    intro i
    obtain ⟨x,hx,xa⟩ := not_disjoint_iff.mp (da i)
    obtain ⟨y,hy,yj⟩ := not_disjoint_iff.mp (dj i)
    obtain ⟨p,hp⟩ := cs i _ hx _ hy
    exact inner_link xa yj p hp
  choose l hl using one
  let e := (Fintype.equivFin ι).symm
  exact ⟨⟨fun i => l (e i),fun i j ne =>
    Disjoint.mono (hl _) (hl _) (ds (fun eq => ne (e.injective eq)))⟩⟩

theorem pollution_connected_strong (h : Deficit G A σ) (bl : BlockOff G J A)
    (hd : 4*σ ≤ circumference G J)
    (s : ι → Finset V) (cs : ∀ i, ConnectedOn G (s i))
    (da : ∀ i, ¬ Disjoint (s i) A) (dj : ∀ i, ¬ Disjoint (s i) J)
    (ds : Pairwise fun i j => Disjoint (s i) (s j)) :
    circumference G J * Fintype.card ι ≤ 4*A.card + circumference G J := by
  obtain ⟨L⟩ := links_of_connected s cs da dj ds
  have gap := h.spacing L bl.dis (t := 0) (fun _ => Nat.zero_le _)
    (b := circumference G J) (fun _ hu _ hv => bl.two.long_path hu hv)
  have cap := Nat.mul_le_mul_left (Fintype.card ι - 1) hd
  have cnt := Nat.mul_le_mul_left (circumference G J)
    (show Fintype.card ι ≤ Fintype.card ι - 1 + 1 by omega)
  nlinarith only [cap,cnt,gap]

theorem pollution_connected (h : Deficit G A σ) (bl : BlockOff G J A)
    (hd : 100*(σ+1) ≤ circumference G J)
    (s : ι → Finset V) (cs : ∀ i, ConnectedOn G (s i))
    (da : ∀ i, ¬ Disjoint (s i) A) (dj : ∀ i, ¬ Disjoint (s i) J)
    (ds : Pairwise fun i j => Disjoint (s i) (s j)) :
    circumference G J * Fintype.card ι ≤
      10000*(A.card+circumference G J)*(Nat.log 2 (circumference G J)+1) := by
  refine (pollution_connected_strong h bl (by omega) s cs da dj ds).trans ?_
  exact le_trans (by omega : 4*A.card + circumference G J ≤ 10000*(A.card+circumference G J))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end LargeTransversals.Upper

end

section

/-! # Least delivery times along chains of contacts -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

/-!
A contact carries the colour of the terminal from which it is reached.
Two tags of different colours can occupy a common coordinate: in the
application this happens at the final contact of one of the chains. The
two tags there use different incoming links.

Arrival is specified by an inductive derivation. Taking its least possible
time makes the final set of tags usable for measuring every waiting time.
-/

variable {I C : Type*}

structure Scheme (I C : Type*) where
  T : ℕ
  positive : 0 < T
  pos : I → ℕ
  color : I → C
  base : I → Prop
  prev : I → I
  inherits : ∀ i, ¬ base i → color (prev i) = color i
  successor : ∀ i j, ¬ base i → ¬ base j → prev i = prev j → i = j
  unique : ∀ i j, color i = color j → pos i = pos j → i = j

namespace Scheme

variable (D : Scheme I C)

def block (i : I) := D.pos i / D.T

def Peer (i j : I) := D.color i = D.color j ∧ D.block i = D.block j

inductive Early : I → ℕ → Prop
  | initial {i : I} (h : D.base i) : Early i 0
  | next {i l r : I} {a b c n : ℕ}
      (non : ¬ D.base i) (left : D.Peer l (D.prev i)) (right : D.Peer r (D.prev i))
      (lo : D.pos l < D.pos (D.prev i)) (hi : D.pos (D.prev i) < D.pos r)
      (previous : Early (D.prev i) a) (tagL : Early l b) (tagR : Early r c)
      (order : a < n) (charge : max b c + (D.pos r - D.pos l) < n) : Early i n

theorem either_time (i : I) : ∃ m, D.Early i m ∨ m = D.T := ⟨_,Or.inr rfl⟩

open scoped Classical in
noncomputable def time (i : I) := Nat.find (D.either_time i)

theorem le_time (i : I) {m : ℕ} (h : D.Early i m ∨ m = D.T) : D.time i ≤ m := by
  classical
  exact Nat.find_min' (D.either_time i) h

theorem time_le (i : I) : D.time i ≤ D.T := D.le_time i (Or.inr rfl)

theorem time_early (i : I) (h : D.time i < D.T) : D.Early i (D.time i) := by
  classical
  exact (Nat.find_spec (D.either_time i)).resolve_right h.ne

theorem time_base (i : I) (h : D.base i) : D.time i = 0 :=
  Nat.eq_zero_of_le_zero (D.le_time i (Or.inl (.initial h)))

/-- Readiness determined by all deliveries. -/
def Bracketed (i : I) (n : ℕ) : Prop :=
  ∃ l r, D.Peer l i ∧ D.Peer r i ∧ D.pos l < D.pos i ∧ D.pos i < D.pos r ∧
    max (D.time l) (D.time r) + (D.pos r - D.pos l) ≤ n

theorem either_wait (i : I) : ∃ m, D.Bracketed i m ∨ m = D.T := ⟨_,Or.inr rfl⟩

open scoped Classical in
noncomputable def ready (i : I) := Nat.find (D.either_wait i)

theorem le_ready (i : I) {m : ℕ} (h : D.Bracketed i m ∨ m = D.T) : D.ready i ≤ m := by
  classical
  exact Nat.find_min' (D.either_wait i) h

theorem ready_le (i : I) : D.ready i ≤ D.T := D.le_ready i (Or.inr rfl)

theorem ready_for (i : I) (hi : D.ready i < D.T) : D.Bracketed i (D.ready i) := by
  classical
  exact (Nat.find_spec (D.either_wait i)).resolve_right hi.ne

theorem time_step (i : I) (hi : ¬ D.base i) (early : D.time i < D.T) :
    D.time (D.prev i) < D.time i ∧ D.Bracketed (D.prev i) (D.time i - 1) := by
  generalize eq : D.time i = m
  have ar : D.Early i m := eq ▸ D.time_early i early
  cases ar with
  | initial h => exact (hi h).elim
  | @next _ l r a b c n _ hl hr lo up ha hb hc h₁ h₂ =>
    have al := D.le_time _ (Or.inl ha)
    have bl := D.le_time _ (Or.inl hb)
    have cl := D.le_time _ (Or.inl hc)
    exact ⟨al.trans_lt h₁,l,r,hl,hr,lo,up,by omega⟩

/-- If any earlier pair would have sufficed, arrival would already have
taken place. In particular the cap on a failed last step costs no extra time. -/
theorem step_cost (i : I) (hi : ¬ D.base i) :
    D.time i ≤ D.time (D.prev i) + (1 + (D.ready (D.prev i) - D.time (D.prev i))) := by
  let j := D.prev i
  let n := max (D.time j) (D.ready j) + 1
  have bd : n ≤ D.time j + (1 + (D.ready j - D.time j)) := by unfold n; omega
  refine le_trans ?_ bd
  rcases le_or_gt D.T n with h | h
  · exact (D.time_le i).trans h
  have tj : D.time j < D.T := by unfold n at h; omega
  have rj : D.ready j < D.T := by unfold n at h; omega
  obtain ⟨l,r,hl,hr,lo,up,b⟩ := D.ready_for _ rj
  apply D.le_time i
  apply Or.inl
  exact .next hi hl hr lo up (D.time_early _ tj) (D.time_early _ (by omega))
    (D.time_early _ (by omega)) (by change D.time j < n; unfold n; omega) (by unfold n; omega)

theorem block_bounds (i : I) :
    D.block i * D.T ≤ D.pos i ∧ D.pos i < D.block i * D.T + D.T := by
  have p := Nat.div_mul_le_self (D.pos i) D.T
  have q := Nat.mod_add_div (D.pos i) D.T
  have r := Nat.mod_lt (D.pos i) D.positive
  rw [Nat.mul_comm] at q
  unfold block
  omega

theorem close_of_block {i j : I} (h : D.block i = D.block j) :
    Nat.dist (D.pos i) (D.pos j) < D.T := by
  have a := D.block_bounds i
  have b := D.block_bounds j
  rw [h] at a
  unfold Nat.dist
  omega

theorem separate_blocks {i j a b : I} (li : D.block i = D.block a)
    (lj : D.block j = D.block b) (ne : D.block i ≠ D.block j) :
    max (D.pos i) (D.pos a) ≤ min (D.pos j) (D.pos b) ∨
      max (D.pos j) (D.pos b) ≤ min (D.pos i) (D.pos a) := by
  have qi := D.block_bounds i
  have qj := D.block_bounds j
  have qa := D.block_bounds a
  have qb := D.block_bounds b
  rw [← li] at qa
  rw [← lj] at qb
  rcases lt_or_gt_of_ne ne with lt | lt
  · have := Nat.mul_le_mul_right D.T lt
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right D.T lt
    rw [Nat.succ_mul] at this
    omega

end Scheme
end Pollution
end LargeTransversals.Upper

end

section

/-! # Choosing intact guards for all later turns -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution.Scheme

variable {I C : Type*} [Fintype I] (D : Scheme I C)

open scoped Classical in
noncomputable def slot (c : C) (b : ℕ) : Finset ℕ :=
  (univ.filter fun i => D.color i = c ∧ D.block i = b).image D.pos

theorem mem_slot {c : C} {b x : ℕ} :
    x ∈ D.slot c b ↔ ∃ i, D.color i = c ∧ D.block i = b ∧ D.pos i = x := by
  classical
  simp only [slot,mem_image,mem_filter,mem_univ,true_and,and_assoc]

open scoped Classical in
noncomputable def atPos (f : I → ℕ) (c : C) (n : ℕ) :=
  if h : ∃ i, D.color i = c ∧ D.pos i = n then f h.choose else D.T

theorem atPos_eq (f : I → ℕ) {c : C} {i : I} (hc : D.color i = c) :
    D.atPos f c (D.pos i) = f i := by
  classical
  have h : ∃ j, D.color j = c ∧ D.pos j = D.pos i := ⟨i,hc,rfl⟩
  rw [atPos,dite_eq_left h]
  exact congrArg f (D.unique _ _ (h.choose_spec.1.trans hc.symm) h.choose_spec.2)

theorem bracket_ready (i : I) {n : ℕ} (h : D.Bracketed i n) {c : C}
    (e : D.color i = c) :
    Clock.Ready (D.slot c (D.block i)) (D.atPos D.time c) (D.pos i) n := by
  obtain ⟨l,r,hl,hr,lo,up,hb⟩ := h
  have lc := hl.1.trans e
  have rc := hr.1.trans e
  refine ⟨_,D.mem_slot.mpr ⟨l,lc,hl.2,rfl⟩,_,D.mem_slot.mpr ⟨r,rc,hr.2,rfl⟩,lo,up,?_⟩
  rwa [D.atPos_eq _ lc,D.atPos_eq _ rc]

/-- i is a non-initial incoming tag. At its predecessor, the chosen tag j
serves as a new end. -/
structure Guard (i j : I) : Prop where
  active : D.time i < D.T
  next : ¬ D.base i
  same : D.color j = D.color i
  here : D.block j = D.block (D.prev i)
  chosen : Clock.Chosen (D.slot (D.color i) (D.block (D.prev i))) (D.atPos D.time (D.color i))
    (D.pos (D.prev i)) (D.time i - 1) (D.pos j)

theorem guards (i : I) (n : ¬ D.base i) (e : D.time i < D.T) :
    (∃ l, D.Guard i l ∧ D.pos l < D.pos (D.prev i)) ∧
    (∃ r, D.Guard i r ∧ D.pos (D.prev i) < D.pos r) := by
  have ready := D.bracket_ready (D.prev i) (D.time_step _ n e).2 (D.inherits i n)
  obtain ⟨⟨l,lo,lc⟩,⟨r,up,rc⟩⟩ := Clock.choose_both ready
  obtain ⟨a,ca,ba,rfl⟩ := D.mem_slot.mp (Clock.paid lc.1).1
  obtain ⟨b,cb,bb,rfl⟩ := D.mem_slot.mp (Clock.paid rc.1).1
  exact ⟨⟨a,⟨e,n,ca,ba,lc⟩,lo⟩,⟨b,⟨e,n,cb,bb,rc⟩,up⟩⟩

namespace Guard

variable {D} {i j a b : I}

theorem paid (g : D.Guard i j) :
    D.time j + Nat.dist (D.pos (D.prev i)) (D.pos j) + 1 ≤ D.time i := by
  have hi := (D.time_step i g.next g.active).1
  have h := (Clock.paid g.chosen.1).2.1
  rw [D.atPos_eq _ g.same] at h
  omega

theorem earlier (g : D.Guard i j) : D.time j < D.time i := by
  have := g.paid
  omega

theorem live (g : D.Guard i j) : D.time j < D.T := g.earlier.trans g.active

theorem pivot_earlier (g : D.Guard i j) : D.time (D.prev i) < D.time i :=
  (D.time_step _ g.next g.active).1

/-- All later candidate cuts in a chain are edge-disjoint from this cut.
This uses unique successors precisely to exclude a repeated pivot. -/
theorem intact (g : D.Guard i j) (later : D.Guard a b)
    (color : D.color a = D.color i) (time : D.time a ≤ D.time j) :
    max (D.pos (D.prev i)) (D.pos j) ≤ min (D.pos (D.prev a)) (D.pos b) ∨
      max (D.pos (D.prev a)) (D.pos b) ≤ min (D.pos (D.prev i)) (D.pos j) := by
  by_cases eq : D.block (D.prev a) = D.block (D.prev i)
  · have c := (D.inherits a later.next).trans color
    have ne : D.pos (D.prev a) ≠ D.pos (D.prev i) := by
      intro same
      have he := D.successor a i later.next g.next
        (D.unique _ _ (c.trans (D.inherits i g.next).symm) same)
      exact (time.trans_lt g.earlier).ne (congrArg D.time he)
    have atag : D.pos (D.prev a) ∈ D.slot (D.color i) (D.block (D.prev i)) :=
      D.mem_slot.mpr ⟨_,c,eq,rfl⟩
    have nxt := later.chosen.1
    rw [color,eq] at nxt
    have hi := later.pivot_earlier
    have st : D.atPos D.time (D.color i) (D.pos (D.prev a)) ≤ D.time a - 1 := by
      rw [D.atPos_eq _ c]; omega
    have lt : D.time a - 1 < D.atPos D.time (D.color i) (D.pos j) := by
      rw [D.atPos_eq _ g.same]; omega
    exact (Clock.intact g.chosen ne atag st lt nxt).2.symm
  · exact D.separate_blocks g.here.symm later.here.symm (Ne.symm eq)

end Guard
end Pollution.Scheme
end LargeTransversals.Upper

end

section

/-! # Disjoint histories at a first colour conflict -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution.Scheme

variable {I C : Type*} (D : Scheme I C)

/-- Only tags earlier than the moving end can be used as guards or pivots. -/
def Earlier (i a : I) : Prop := D.color a = D.color i ∧ D.time a < D.time i

/-- All incoming links potentially used at this end, including its own. -/
def Available (i a : I) : Prop := D.color a = D.color i ∧ D.time a ≤ D.time i

theorem available (i : I) : D.Available i i := ⟨rfl,le_rfl⟩

structure Separate (i j : I) : Prop where
  live₁ : D.time i < D.T
  live₂ : D.time j < D.T
  different : D.color i ≠ D.color j
  histories : ∀ a b, D.Earlier i a → D.Earlier j b → D.block a ≠ D.block b

/-- Same block with different terminal colours, at distinct positions,
and with both histories clear of the disputed block. -/
structure Conflict (i j : I) : Prop extends D.Separate i j where
  block_eq : D.block i = D.block j
  pos_ne : D.pos i ≠ D.pos j
  first₁ : ∀ a, D.Earlier i a → D.block a ≠ D.block i
  first₂ : ∀ a, D.Earlier j a → D.block a ≠ D.block j

def Uniform : Prop := ∀ i j, D.time i < D.T → D.time j < D.T →
  D.block i = D.block j → D.color i = D.color j

/-- A duplicated last contact has another initial position available in its block. -/
def Spare : Prop := ∀ i j, i ≠ j → D.pos i = D.pos j →
    ∃ a, D.base a ∧ D.block a = D.block i ∧ D.pos a ≠ D.pos i

def Mixed (i j : I) : Prop :=
  D.time i < D.T ∧ D.time j < D.T ∧ D.block i = D.block j ∧ D.color i ≠ D.color j

theorem conflict_of_min {i j : I} (mix : D.Mixed i j)
    (best : ∀ a b, D.Mixed a b → D.time i + D.time j ≤ D.time a + D.time b)
    (ne : D.pos i ≠ D.pos j) : D.Conflict i j := by
  obtain ⟨li,lj,eq,cne⟩ := mix
  refine ⟨⟨li,lj,cne,?_⟩,eq,ne,?_,?_⟩
  · rintro a b ⟨ac,ta⟩ ⟨bc,tb⟩ e
    exact (Nat.add_lt_add ta tb).not_ge (best a b ⟨ta.trans li,tb.trans lj,e,
      fun he => cne (ac.symm.trans (he.trans bc))⟩)
  · rintro a ⟨ac,ta⟩ e
    exact (Nat.add_lt_add_right ta _).not_ge (best a j ⟨ta.trans li,lj,e.trans eq,
      fun he => cne (ac.symm.trans he)⟩)
  · rintro b ⟨bc,tb⟩ e
    exact (Nat.add_lt_add_left tb _).not_ge (best i b ⟨li,tb.trans lj,eq.trans e.symm,
      fun he => cne (he.trans bc)⟩)

/-- Minimize the sum of the two times. This simultaneously gives both
first-arrival conditions and separation of the two earlier histories. -/
theorem first_conflict [Fintype I] (spare : D.Spare) (bad : ¬ D.Uniform) :
    ∃ i j, D.Conflict i j := by
  classical
  unfold Uniform at bad
  push Not at bad
  obtain ⟨a,b,ha,hb,eq,ne⟩ := bad
  let pool := univ.filter fun p : I × I => D.Mixed p.1 p.2
  have mem : ∀ i j, (i,j) ∈ pool ↔ D.Mixed i j :=
    fun i j => by simp only [pool,mem_filter,mem_univ,true_and]
  obtain ⟨⟨i,j⟩,hij,low⟩ := exists_min_image pool (fun p => D.time p.1 + D.time p.2)
    ⟨(a,b),(mem a b).mpr ⟨ha,hb,eq,ne⟩⟩
  have best : ∀ u v, D.Mixed u v → D.time i + D.time j ≤ D.time u + D.time v :=
    fun u v huv => low (u,v) ((mem _ _).mpr huv)
  have mix := (mem _ _).mp hij
  by_cases same : D.pos i = D.pos j
  · obtain ⟨li,lj,e,cd⟩ := mix
    obtain ⟨z,bz,ez,nz⟩ := spare i j (fun h => cd (congrArg D.color h)) same
    have zero := D.time_base z bz
    have zl : D.time z < D.T := zero.trans_lt D.positive
    by_cases ci : D.color i = D.color z
    · refine ⟨z,j,D.conflict_of_min ⟨zl,lj,ez.trans e,fun h => cd (ci.trans h)⟩
        (fun a b hab => le_trans ?_ (best a b hab)) (fun h => nz (h.trans same.symm))⟩
      omega
    · refine ⟨i,z,D.conflict_of_min ⟨li,zl,ez.symm,ci⟩
        (fun a b hab => le_trans ?_ (best a b hab)) (Ne.symm nz)⟩
      omega
  · exact ⟨i,j,D.conflict_of_min mix best same⟩

variable {D} {i j l a b : I}

theorem Separate.symm (h : D.Separate i j) : D.Separate j i :=
  ⟨h.live₂,h.live₁,h.different.symm,fun a b ha hb => (h.histories b a hb ha).symm⟩

theorem Available.trans (h : D.Available i j) (k : D.Available j a) : D.Available i a :=
  ⟨k.1.trans h.1,k.2.trans h.2⟩

theorem Earlier.trans (h : D.Earlier i j) (k : D.Earlier j a) : D.Earlier i a :=
  ⟨k.1.trans h.1,k.2.trans h.2⟩

variable [Fintype I]

theorem Guard.available (g : D.Guard i l) : D.Available i l := ⟨g.same,g.earlier.le⟩

theorem Guard.earlier_tag (g : D.Guard i l) : D.Earlier i l := ⟨g.same,g.earlier⟩

theorem Guard.prior (g : D.Guard a b) (h : D.Available i a) : D.Earlier i (D.prev a) :=
  ⟨(D.inherits a g.next).trans h.1,g.pivot_earlier.trans_le h.2⟩

theorem Separate.move (h : D.Separate i j) (g : D.Guard j l) : D.Separate i l :=
  ⟨h.live₁,g.live,fun eq => h.different (eq.trans g.same),
    fun a b ha hb => h.histories a b ha (g.earlier_tag.trans hb)⟩

end Pollution.Scheme
end LargeTransversals.Upper

end

section

/-! # Physical cables and free ends -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V I : Type*} [DecidableEq V] {G : SimpleGraph V} {A H U : Finset V}
    {σ : ℕ} {D : Scheme I V} {t : ProtectedLoop G A σ} {x y : V}

/-- The path has no internal vertices outside the reserved set Z. -/
def Cable (Z : Finset V) (p : G.Walk x y) : Prop :=
  p.IsPath ∧ ∀ v ∈ p.support, v = x ∨ v = y ∨ v ∈ Z

theorem Cable.sub {Z : Finset V} {p : G.Walk x y} (h : Cable Z p) :
    p.support.toFinset ⊆ insert x (insert y Z) := by
  intro v hv
  exact mem_insert.mpr ((h.2 _ (List.mem_toFinset.mp hv)).imp id mem_insert.mpr)

/-- One distinct incoming cable per tag. Its private vertices lie off the
loop and the protected graph. -/
structure Wiring (D : Scheme I V) (t : ProtectedLoop G A σ) (H U : Finset V) where
  zone : I → Finset V
  off : ∀ i, Disjoint (zone i) (A ∪ H)
  exclusive : Pairwise fun i j => Disjoint (zone i) (zone j)
  bounded : ∀ i, D.pos i ≤ t.p.length
  terminal : ∀ i, D.color i ∈ U
  inH : U ⊆ H
  apart : Disjoint A H
  source : ∀ i, D.base i →
    ∃ q : G.Walk (t.p.getVert (D.pos i)) (D.color i), Cable (zone i) q
  step : ∀ i, ¬ D.base i →
    ∃ q : G.Walk (t.p.getVert (D.pos (D.prev i))) (t.p.getVert (D.pos i)), Cable (zone i) q

namespace Wiring
variable (w : Wiring D t H U) {i j : I}

theorem avoids (i : I) : Disjoint (w.zone i) A := (disjoint_union_right.mp (w.off i)).1

theorem avoidsH (i : I) : Disjoint (w.zone i) H := (disjoint_union_right.mp (w.off i)).2

theorem base_link (i : I) (b : D.base i) :
    ∃ l : Link G A H, l.x = t.p.getVert (D.pos i) ∧ l.y = D.color i ∧
      (∀ v ∈ l.verts, v = l.x ∨ v = l.y ∨ v ∈ w.zone i) := by
  obtain ⟨p,hp⟩ := w.source i b
  have ax := t.mem (D.pos i)
  have hy := w.inH (w.terminal i)
  refine ⟨⟨_,_,ax,hy,p,hp.1,?_,?_⟩,rfl,rfl,fun v hv => hp.2 _ (List.mem_toFinset.mp hv)⟩
  · intro v va hv
    rcases hp.2 _ hv with e | e | z
    · exact e
    · exact (disjoint_left.mp w.apart va (e.symm ▸ hy)).elim
    · exact (disjoint_left.mp (w.avoids i) z va).elim
  · intro v vh hv
    rcases hp.2 _ hv with e | e | z
    · exact (disjoint_left.mp w.apart (e.symm ▸ ax) vh).elim
    · exact e
    · exact (disjoint_left.mp (w.avoidsH i) z vh).elim

theorem zone_separate {l r : Link G A H} (nx : l.x ≠ r.x) (ny : l.y ≠ r.y)
    (ne : i ≠ j) (hl : ∀ v ∈ l.verts, v = l.x ∨ v = l.y ∨ v ∈ w.zone i)
    (hr : ∀ v ∈ r.verts, v = r.x ∨ v = r.y ∨ v ∈ w.zone j) :
    Disjoint l.verts r.verts := by
  apply Finset.disjoint_left.mpr
  intro u hu hu'
  rcases hl u hu with h | h | z
  · exact nx (h.symm.trans (r.left _ (h.symm ▸ l.hx) (Link.mem_verts.mp hu')))
  · exact ny (h.symm.trans (r.right _ (h.symm ▸ l.hy) (Link.mem_verts.mp hu')))
  · rcases hr u hu' with e | e | z'
    · exact disjoint_left.mp (w.avoids i) z (e.symm ▸ r.hx)
    · exact disjoint_left.mp (w.avoidsH i) z (e.symm ▸ r.hy)
    · exact disjoint_left.mp (w.exclusive ne) z z'

theorem step_away {q : G.Walk (t.p.getVert (D.pos (D.prev i))) (t.p.getVert (D.pos i))}
    (h : Cable (w.zone i) q) : Disjoint q.support.toFinset H := by
  apply Finset.disjoint_left.mpr
  intro v hv vh
  rcases h.2 v (List.mem_toFinset.mp hv) with e | e | z
  · exact disjoint_left.mp w.apart (e.symm ▸ t.mem _) vh
  · exact disjoint_left.mp w.apart (e.symm ▸ t.mem _) vh
  · exact disjoint_left.mp (w.avoidsH i) z vh

theorem step_misses {q : G.Walk (t.p.getVert (D.pos (D.prev i))) (t.p.getVert (D.pos i))}
    (h : Cable (w.zone i) q) (ne : i ≠ j) : Disjoint q.support.toFinset (w.zone j) := by
  apply Finset.disjoint_left.mpr
  intro v hv vz
  rcases h.2 v (List.mem_toFinset.mp hv) with e | e | z
  · exact disjoint_left.mp (w.avoids j) vz (e.symm ▸ t.mem _)
  · exact disjoint_left.mp (w.avoids j) vz (e.symm ▸ t.mem _)
  · exact disjoint_left.mp (w.exclusive ne) z vz

end Wiring

variable [Fintype I]

/-- The entire state needed for an inductive backward reversal. Future
cables and both sides of their future pivots remain available. -/
structure State (w : Wiring D t H U) (i j : I)
    (p : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j))) : Prop where
  pair : D.Separate i j
  path : p.IsPath
  edge : s(t.x,t.y) ∈ p.edges
  outside : Disjoint p.support.toFinset H
  fresh : ∀ a, D.Available i a ∨ D.Available j a →
    Disjoint p.support.toFinset (w.zone a)
  intact : ∀ a b, D.Available i a ∨ D.Available j a → D.Guard a b →
    Intact t.p p (D.pos (D.prev a)) (D.pos b)

namespace State

variable {w : Wiring D t H U} {i j : I}
    {p : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j))}

theorem reverse (h : State w i j p) : State w j i p.reverse := by
  refine ⟨h.pair.symm,h.path.reverse,?_,?_,?_,?_⟩
  · rw [Walk.edges_reverse,List.mem_reverse]; exact h.edge
  · rw [vertices_reverse]; exact h.outside
  · intro a e; rw [vertices_reverse]; exact h.fresh a e.symm
  · exact fun a b hab hb => (h.intact a b hab.symm hb).reverse

theorem ends_ne (h : State w i j p) : t.p.getVert (D.pos i) ≠ t.p.getVert (D.pos j) := by
  intro eq
  have emptyPath := h.path.nil_iff_eq.mpr eq
  have edge := h.edge
  rw [Walk.edges_eq_nil.mpr emptyPath] at edge
  exact List.not_mem_nil edge

end State
end Pollution
end LargeTransversals.Upper

end

section

/-! # Ordering all visits on one exterior path -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A H U : Finset V}

/-- A job with the terminal and disjointness hypotheses bundled. -/
structure Chain (G : SimpleGraph V) (A H U : Finset V) extends Job G A H U where
  uh : U ⊆ H
  da : Disjoint A H

namespace Chain

variable (j : Chain G A H U)

def visits : Finset ℕ := (range j.p.length).filter fun k => j.p.getVert k ∈ A

theorem visits_mem {k : ℕ} : k ∈ j.visits ↔ k < j.p.length ∧ j.p.getVert k ∈ A := by
  simp only [visits,mem_filter,mem_range]

theorem visits_nonempty : j.visits.Nonempty := by
  obtain ⟨v,hv,va⟩ := not_disjoint_iff.mp j.hit
  obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
  have lt : i < j.p.length := by
    refine lt_of_le_of_ne le ?_
    intro h
    rw [h,Walk.getVert_length] at eq
    exact disjoint_left.mp j.da va (eq ▸ j.uh j.hy)
  exact ⟨i,j.visits_mem.mpr ⟨lt,eq.symm ▸ va⟩⟩

theorem visit_pos {n : ℕ} (h : n ∈ j.visits) : 0 < n := by
  have vx := (j.visits_mem.mp h).2
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Walk.getVert_zero] at vx
  exact disjoint_left.mp j.da vx (j.uh j.hx)

/-- A tag is indexed by the right endpoint of one cable along the exterior
path. The last cable enters the final visit from the opposite direction. -/
def tags : Finset ℕ := insert j.p.length j.visits

abbrev Tag := ↥j.tags

def terminal : j.Tag := ⟨j.p.length,mem_insert_self _ _⟩

theorem tag_cases (a : j.Tag) : a.val = j.p.length ∨ a.val ∈ j.visits :=
  mem_insert.mp a.property

theorem tag_pos (a : j.Tag) : 0 < a.val := by
  rcases j.tag_cases a with h | h
  · rw [h]
    exact path_length_pos j.ne
  · exact j.visit_pos h

theorem tag_le (a : j.Tag) : a.val ≤ j.p.length := by
  rcases j.tag_cases a with h | h
  · exact h.le
  · exact (j.visits_mem.mp h).1.le

/-- First coordinate of this cable, zero for the initial one. -/
def lo (a : j.Tag) : ℕ :=
  (insert 0 (j.visits.filter (· < a.val))).max' (by exact ⟨0,mem_insert_self _ _⟩)

theorem lo_spec (a : j.Tag) :
    (j.lo a = 0 ∨ j.lo a ∈ j.visits) ∧ j.lo a < a.val := by
  have mem : j.lo a ∈ insert 0 (j.visits.filter (· < a.val)) := max'_mem _ _
  rcases mem_insert.mp mem with h | h
  · exact ⟨Or.inl h,h.trans_lt (j.tag_pos a)⟩
  · exact ⟨Or.inr (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem before_le (a : j.Tag) {n : ℕ} (hn : n ∈ j.visits) (lt : n < a.val) : n ≤ j.lo a :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hn,lt⟩))

theorem ordered (a b : j.Tag) (h : a.val < b.val) : a.val ≤ j.lo b := by
  have lt := h.trans_le (j.tag_le b)
  exact j.before_le b ((j.tag_cases a).resolve_left lt.ne) h

theorem last_pos : 0 < j.lo j.terminal := by
  obtain ⟨n,h⟩ := j.visits_nonempty
  exact (j.visit_pos h).trans_le (j.before_le _ h (j.visits_mem.mp h).1)

theorem lo_visit (a : j.Tag) (h : j.lo a ≠ 0) : j.lo a ∈ j.visits :=
  (j.lo_spec a).1.resolve_left h

def prev (a : j.Tag) : j.Tag :=
  if h : j.lo a = 0 then a else ⟨j.lo a,mem_insert_of_mem (j.lo_visit a h)⟩

theorem prev_val (a : j.Tag) (h : j.lo a ≠ 0) : (j.prev a).val = j.lo a := by
  rw [prev,dite_eq_right h]

def base (a : j.Tag) : Prop := a.val = j.p.length ∨ j.lo a = 0

def shade (a : j.Tag) : V := if a.val = j.p.length then j.y else j.x

theorem shade_mem (a : j.Tag) : j.shade a ∈ U := by
  unfold shade
  split
  · exact j.hy
  · exact j.hx

def site (a : j.Tag) : ℕ := if a.val = j.p.length then j.lo a else a.val

theorem site_visit (a : j.Tag) : j.site a ∈ j.visits := by
  unfold site
  split
  next e =>
    have : a = j.terminal := Subtype.ext e
    subst a
    exact j.lo_visit _ j.last_pos.ne'
  next e => exact (j.tag_cases a).resolve_left e

def point (a : j.Tag) : V := j.p.getVert (j.site a)

theorem point_mem (a : j.Tag) : j.point a ∈ A := (j.visits_mem.mp (j.site_visit a)).2

theorem point_inside (a : j.Tag) : j.point a ∈ j.toJob.interior :=
  mem_sdiff.mpr ⟨List.mem_toFinset.mpr (j.p.getVert_mem_support _),
    disjoint_left.mp j.da (j.point_mem a)⟩

theorem site_eq (a b : j.Tag) (e : j.point a = j.point b) : j.site a = j.site b :=
  j.ext.1.getVert_injOn (j.visits_mem.mp (j.site_visit a)).1.le
    (j.visits_mem.mp (j.site_visit b)).1.le e

theorem point_inj (a b : j.Tag) (ca : j.shade a = j.shade b) (e : j.point a = j.point b) :
    a = b := by
  have h := j.site_eq a b e
  by_cases ea : a.val = j.p.length <;> by_cases eb : b.val = j.p.length
  · exact Subtype.ext (ea.trans eb.symm)
  · simp only [shade,ite_eq_left ea,ite_eq_right eb] at ca
    exact (j.ne ca.symm).elim
  · simp only [shade,ite_eq_right ea,ite_eq_left eb] at ca
    exact (j.ne ca).elim
  · simp only [site,ite_eq_right ea,ite_eq_right eb] at h
    exact Subtype.ext h

theorem duplicated (a b : j.Tag) (ne : a ≠ b) (e : j.point a = j.point b) :
    j.point a = j.point j.terminal := by
  by_cases ea : a.val = j.p.length
  · exact congrArg j.point (Subtype.ext ea)
  by_cases eb : b.val = j.p.length
  · exact e.trans (congrArg j.point (Subtype.ext eb))
  have h := j.site_eq a b e
  simp only [site,ite_eq_right ea,ite_eq_right eb] at h
  exact (ne (Subtype.ext h)).elim

theorem prev_nonterm (a : j.Tag) (h : j.lo a ≠ 0) :
    (j.prev a).val ≠ j.p.length := by
  rw [j.prev_val _ h]
  exact ((j.lo_spec a).2.trans_le (j.tag_le a)).ne

theorem prev_pos (a : j.Tag) (h : j.lo a ≠ 0) :
    j.point (j.prev a) = j.p.getVert (j.lo a) := by
  rw [point,site,ite_eq_right (j.prev_nonterm _ h),j.prev_val _ h]

theorem inherits (a : j.Tag) (h : ¬ j.base a) : j.shade (j.prev a) = j.shade a := by
  have n := not_or.mp h
  rw [shade,shade,ite_eq_right (j.prev_nonterm _ n.2),ite_eq_right n.1]

theorem successor (a b : j.Tag) (ha : ¬ j.base a) (hb : ¬ j.base b)
    (e : j.prev a = j.prev b) : a = b := by
  have same := congrArg Subtype.val e
  rw [j.prev_val _ (not_or.mp ha).2,j.prev_val _ (not_or.mp hb).2] at same
  rcases lt_trichotomy a.val b.val with lt | eq | lt
  · have := j.ordered a b lt
    have := (j.lo_spec a).2
    omega
  · exact Subtype.ext eq
  · have := j.ordered b a lt
    have := (j.lo_spec b).2
    omega

/-- The final forward tag shares its coordinate with the opposing terminal
tag and has no outgoing transmission. -/
def last : j.Tag := j.prev j.terminal

theorem last_point : j.point j.last = j.point j.terminal := by
  rw [last,j.prev_pos _ j.last_pos.ne',point,site,ite_eq_left (show j.terminal.val = j.p.length from rfl)]

theorem last_shade : j.shade j.last ≠ j.shade j.terminal := by
  rw [last,shade,shade,ite_eq_right (j.prev_nonterm _ j.last_pos.ne'),
    ite_eq_left (show j.terminal.val = j.p.length from rfl)]
  exact j.ne

theorem last_no_exit (a : j.Tag) (h : ¬ j.base a) : j.prev a ≠ j.last := by
  intro e
  have same := congrArg Subtype.val e
  rw [j.prev_val _ (not_or.mp h).2,last,j.prev_val _ j.last_pos.ne'] at same
  have lt : a.val < j.terminal.val :=
    lt_of_le_of_ne (j.tag_le a) (not_or.mp h).1
  have := j.ordered a j.terminal lt
  have := (j.lo_spec a).2
  omega

end Chain
end Pollution
end LargeTransversals.Upper

end

section

/-! # The actual links between successive contacts -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A H U Z : Finset V}
    {x y x' y' : V}

omit [DecidableEq V] in
theorem Cable.reverse {p : G.Walk x y} (h : Cable Z p) : Cable Z p.reverse := by
  refine ⟨h.1.reverse,fun v hv => ?_⟩
  rw [Walk.support_reverse,List.mem_reverse] at hv
  exact or_left_comm.mp (h.2 _ hv)

omit [DecidableEq V] in
theorem Cable.copy {p : G.Walk x y} (h : Cable Z p) (e : x = x') (f : y = y') :
    Cable Z (p.copy e f) := by
  subst x' y'
  exact h

namespace Chain
variable (j : Chain G A H U)

/-- Open portion between successive contacts or between a terminal and
the adjacent contact. It may be empty. -/
def zone (a : j.Tag) : Finset V := walkSpan j.p (j.lo a+1) (a.val-1)

theorem zone_mem (a : j.Tag) {v : V} :
    v ∈ j.zone a ↔ ∃ k, j.lo a < k ∧ k < a.val ∧ j.p.getVert k = v := by
  have pos := j.tag_pos a
  unfold zone
  rw [mem_walkSpan]
  constructor
  · rintro ⟨k,hk,hk',e⟩; exact ⟨k,by omega,by omega,e⟩
  · rintro ⟨k,hk,hk',e⟩; exact ⟨k,by omega,by omega,e⟩

theorem zone_off (a : j.Tag) : Disjoint (j.zone a) (A ∪ H) := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨k,lo,up,rfl⟩ := (j.zone_mem _).mp hv
  have le := up.trans_le (j.tag_le a)
  rcases mem_union.mp h with va | vh
  · exact lo.not_ge (j.before_le _ (j.visits_mem.mpr ⟨le,va⟩) up)
  · rcases j.ext.2 _ (j.p.getVert_mem_support k) vh with e | e
    · have := (j.ext.1.getVert_eq_start_iff le.le).mp e
      omega
    · have := (j.ext.1.getVert_eq_end_iff le.le).mp e
      omega

theorem zone_subset (a : j.Tag) : j.zone a ⊆ j.toJob.interior := by
  intro v hv
  have vh := disjoint_left.mp (j.zone_off a) hv
  exact mem_sdiff.mpr ⟨walkSpan_subset _ _ _ hv,fun h => vh (mem_union_right _ h)⟩

theorem zone_disjoint : Pairwise fun a b : j.Tag => Disjoint (j.zone a) (j.zone b) := by
  intro a b ne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨k,lo,up,rfl⟩ := (j.zone_mem a).mp hv
  obtain ⟨m,lo',up',e⟩ := (j.zone_mem b).mp hv'
  have eq := j.ext.1.getVert_injOn (up'.le.trans (j.tag_le b)) (up.le.trans (j.tag_le a)) e
  rcases lt_trichotomy a.val b.val with lt | h | lt
  · have := j.ordered _ _ lt; omega
  · exact ne (Subtype.ext h)
  · have := j.ordered _ _ lt; omega

theorem cable (a : j.Tag) :
    ∃ p : G.Walk (j.p.getVert (j.lo a)) (j.p.getVert a.val), Cable (j.zone a) p := by
  have le := (j.lo_spec a).2.le
  refine ⟨walkSlice j.p le,walkSlice_path j.ext.1 le,?_⟩
  intro v hv
  have h := List.mem_toFinset.mpr hv
  rw [walkSlice_verts _ le (j.tag_le a)] at h
  obtain ⟨k,lo,up,rfl⟩ := mem_walkSpan.mp h
  rcases lo.eq_or_lt with e | lo
  · exact Or.inl (congrArg j.p.getVert e.symm)
  rcases up.eq_or_lt with e | up
  · exact Or.inr (Or.inl (congrArg j.p.getVert e))
  · exact Or.inr (Or.inr ((j.zone_mem a).mpr ⟨k,lo,up,rfl⟩))

theorem source (a : j.Tag) (ha : j.base a) :
    ∃ p : G.Walk (j.point a) (j.shade a), Cable (j.zone a) p := by
  obtain ⟨p,hp⟩ := j.cable a
  by_cases e : a.val = j.p.length
  · have s : j.p.getVert (j.lo a) = j.point a := by rw [point,site,ite_eq_left e]
    have f : j.p.getVert a.val = j.shade a := by
      rw [shade,ite_eq_left e,e,Walk.getVert_length]
    exact ⟨_,hp.copy s f⟩
  · have l := ha.resolve_left e
    have s : j.p.getVert a.val = j.point a := by rw [point,site,ite_eq_right e]
    have f : j.p.getVert (j.lo a) = j.shade a := by
      rw [shade,ite_eq_right e,l,Walk.getVert_zero]
    exact ⟨_,hp.reverse.copy s f⟩

theorem step (a : j.Tag) (ha : ¬ j.base a) :
    ∃ p : G.Walk (j.point (j.prev a)) (j.point a), Cable (j.zone a) p := by
  obtain ⟨p,hp⟩ := j.cable a
  have n := not_or.mp ha
  have e : j.p.getVert a.val = j.point a := by rw [point,site,ite_eq_right n.1]
  exact ⟨_,hp.copy (j.prev_pos a n.2).symm e⟩

end Chain
end Pollution
end LargeTransversals.Upper

end

section

/-! # Accounting for all delayed transmissions -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution.Scheme
variable {I C : Type*} (D : Scheme I C)

/-- A charge at an active source is one plus its waiting time. -/
noncomputable def price (i : I) : ℕ :=
  if D.time i < D.T then 1 + (D.ready i - D.time i) else 0

theorem step_price (i : I) (n : ¬ D.base i) :
    D.time i ≤ D.time (D.prev i) + D.price (D.prev i) := by
  unfold price
  split
  · exact D.step_cost i n
  · have := D.time_le i; omega

variable [Fintype I]

/-- Sum the delivery inequalities on the disjoint chains. All intermediate
times cancel by injectivity of the predecessor map. The set X may contain
any subset of the final, timed-out tags. -/
theorem collect (X : Finset I) (final : ∀ i ∈ X, ∀ j, ¬ D.base j → D.prev j ≠ i)
    (spent : ∀ i ∈ X, D.time i = D.T) :
    X.card * D.T ≤ ∑ i, D.price i := by
  classical
  let s := univ.filter fun j => ¬ D.base j
  let y := s.image D.prev
  have non : ∀ j ∈ s, ¬ D.base j := fun _ h => (mem_filter.mp h).2
  have inj : Set.InjOn D.prev ↑s := fun a ha b hb => D.successor a b (non a ha) (non b hb)
  have dis : Disjoint X y := by
    apply Finset.disjoint_left.mpr
    intro i hi hm
    obtain ⟨j,hj,e⟩ := mem_image.mp hm
    exact final i hi j (non j hj) e
  have top : ∑ i, D.time i = ∑ i ∈ s, D.time i := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    exact D.time_base i (by simpa [s] using hi)
  have src : ∑ i ∈ s, D.time i ≤ ∑ j ∈ y, (D.time j + D.price j) := by
    rw [show y = s.image D.prev from rfl, sum_image inj]
    exact sum_le_sum fun i hi => D.step_price i (non i hi)
  have lhs : X.card*D.T + ∑ j ∈ y, D.time j ≤ ∑ i, D.time i := by
    have eq : ∑ i ∈ X, D.time i = X.card*D.T := by
      calc
        _ = ∑ _i ∈ X, D.T := sum_congr rfl spent
        _ = _ := by simp
    rw [← eq,← sum_union dis]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [sum_add_distrib] at src
  have py : ∑ j ∈ y, D.price j ≤ ∑ j, D.price j := sum_le_sum_of_subset (subset_univ _)
  omega

theorem slot_price (clean : D.Uniform) (s : Finset I) (b : ℕ)
    (live : ∀ i ∈ s, D.time i < D.T) (blk : ∀ i ∈ s, D.block i = b) :
    ∑ i ∈ s, (1 + (D.ready i - D.time i)) ≤ D.T * (7 * (Nat.log 2 D.T + 1)) := by
  classical
  rcases eq_empty_or_nonempty s with e | ⟨i,hi⟩
  · simp [e]
  have col : ∀ a ∈ s, D.color a = D.color i :=
    fun a ha => clean a i (live a ha) (live i hi) ((blk a ha).trans (blk i hi).symm)
  have peer : ∀ a ∈ s, ∀ u ∈ s, D.Peer a u := fun a ha u hu =>
    ⟨(col a ha).trans (col u hu).symm,(blk a ha).trans (blk u hu).symm⟩
  let R := s.image D.pos
  let t := D.atPos D.time (D.color i)
  let W := D.atPos D.ready (D.color i)
  have bounds : ∀ x ∈ R, b*D.T ≤ x ∧ x < b*D.T + D.T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    simpa only [blk a ha] using D.block_bounds a
  have ct : Waiting.Control R t W := by
    intro x hx l hl r hr lo up
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    unfold W t
    rw [D.atPos_eq _ (col a ha),D.atPos_eq _ (col u hu),D.atPos_eq _ (col v hv)]
    exact D.le_ready _ (Or.inl ⟨u,v,peer _ hu _ ha,peer _ hv _ ha,lo,up,le_rfl⟩)
  have cap : ∀ x ∈ R, W x ≤ D.T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    unfold W
    rw [D.atPos_eq _ (col a ha)]
    exact D.ready_le _
  have wait := Waiting.total_wait_on (a := D.T) (b := b*D.T)
    (fun x hx => ⟨(bounds _ hx).1,(bounds _ hx).2.le⟩) ct cap
  have inj : Set.InjOn D.pos ↑s :=
    fun a ha u hu => D.unique a u (peer _ ha _ hu).1
  have size : s.card ≤ D.T := by
    have hh : R ⊆ Ico (b*D.T) (b*D.T+D.T) := fun x hx => mem_Ico.mpr (bounds _ hx)
    have n := card_le_card hh
    unfold R at n
    rw [card_image_iff.mpr inj,Nat.card_Ico] at n
    omega
  have eq : ∑ x ∈ R, (W x - t x) = ∑ a ∈ s, (D.ready a - D.time a) := by
    change ∑ x ∈ s.image D.pos, (W x - t x) = _
    rw [sum_image inj]
    apply sum_congr rfl
    intro a ha
    unfold W t
    rw [D.atPos_eq _ (col a ha),D.atPos_eq _ (col a ha)]
  rw [eq] at wait
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.mul_one]
  nlinarith only [wait,size,Nat.zero_le (D.T * Nat.log 2 D.T)]

theorem total_price (clean : D.Uniform) {n : ℕ} (bounded : ∀ i, D.pos i ≤ n) :
    ∑ i, D.price i ≤ (n+D.T) * (7 * (Nat.log 2 D.T + 1)) := by
  let s := univ.filter fun i => D.time i < D.T
  let b := range (n/D.T + 1)
  have maps : ∀ i ∈ s, D.block i ∈ b := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded i)))
  have init : ∑ i, D.price i = ∑ i ∈ s, (1 + (D.ready i - D.time i)) := by
    simp only [price,s,sum_filter]
  rw [init,← sum_fiberwise_of_maps_to maps (fun i => 1 + (D.ready i - D.time i))]
  calc
    _ ≤ ∑ _j ∈ b, D.T*(7*(Nat.log 2 D.T + 1)) := by
      apply sum_le_sum
      intro j _
      exact D.slot_price clean _ j
        (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
    _ = b.card * (D.T*(7*(Nat.log 2 D.T + 1))) := by simp
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      unfold b
      rw [card_range,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

end Pollution.Scheme
end LargeTransversals.Upper

end

section

/-! # Reversing one step of an actual history -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

namespace Pollution

variable {V I : Type*} [DecidableEq V] [Fintype I] {G : SimpleGraph V} {A H U : Finset V}
    {σ : ℕ} {D : Scheme I V} {t : ProtectedLoop G A σ}
    {w : Wiring D t H U} {i j l : I}

theorem start_state (w : Wiring D t H U) (h : D.Conflict i j) :
    ∃ p : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j)),
      State w i j p ∧ p.length + Nat.dist (D.pos i) (D.pos j) = t.p.length+1 := by
  obtain ⟨p,hp⟩ := t.open_gap (w.bounded i) (w.bounded j) h.pos_ne
  refine ⟨p,⟨h.toSeparate,hp.simple,hp.seam,Disjoint.mono_left hp.vertices w.apart,
    fun a _ => Disjoint.mono_left hp.vertices (w.avoids a).symm,?_⟩,hp.length⟩
  intro a b hab g e he
  have diff : D.block i ≠ D.block (D.prev a) := by
    rcases hab with h₁ | h₂
    · exact (h.first₁ _ (g.prior h₁)).symm
    · rw [h.block_eq]
      exact (h.first₂ _ (g.prior h₂)).symm
  exact hp.keep e (he.mem_edges (w.bounded _) (w.bounded _)) fun bad =>
    RailGap.separate t.hp (w.bounded _) (w.bounded _) (w.bounded _) (w.bounded _)
      (D.separate_blocks h.block_eq g.here.symm diff) bad he

namespace State

variable {p : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos j))}

theorem after (s : State w i j p) (g : D.Guard j l)
    {c : G.Walk (t.p.getVert (D.pos (D.prev j))) (t.p.getVert (D.pos j))}
    (hc : Cable (w.zone j) c)
    {q : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos l))}
    (move : RailTurn t.p p (D.pos (D.prev j)) (D.pos l) c q) :
    State w i l q ∧ p.length + D.time l ≤ q.length + D.time j := by
  have prior (a) (ha : D.Available i a ∨ D.Available l a) :
      D.Available i a ∨ D.Available j a :=
    ha.imp id (fun h => g.available.trans h)
  refine ⟨⟨s.pair.move g,move.simple,?_,?_,?_,?_⟩,?_⟩
  · exact move.keep _ s.edge
      (railEdge_not_seam t.hp t.big (w.bounded _) (w.bounded _))
  · exact Disjoint.mono_left move.vertices
      (disjoint_union_left.mpr ⟨s.outside,w.step_away hc⟩)
  · intro a ha
    have ne : j ≠ a := by
      rintro rfl
      rcases ha with h | h
      · exact s.pair.different h.1.symm
      · exact g.earlier.not_ge h.2
    exact Disjoint.mono_left move.vertices
      (disjoint_union_left.mpr ⟨s.fresh _ (prior _ ha),w.step_misses hc ne⟩)
  · intro a b ha r e he
    refine move.keep _ (s.intact _ _ (prior _ ha) r _ he) (fun old => ?_)
    apply RailGap.separate t.hp (w.bounded _) (w.bounded _) (w.bounded _) (w.bounded _)
      _ old he
    rcases ha with h | h
    · have diff := s.pair.histories _ _ (r.prior h) (g.prior (D.available _))
      exact D.separate_blocks g.here.symm r.here.symm diff.symm
    · exact g.intact r (h.1.trans g.same) h.2
  · have := move.length
    have := g.paid
    omega

theorem step (s : State w i j p) (n : ¬ D.base j) :
    ∃ (l : I) (q : G.Walk (t.p.getVert (D.pos i)) (t.p.getVert (D.pos l))),
      State w i l q ∧ D.time l < D.time j ∧ p.length + D.time l ≤ q.length + D.time j := by
  obtain ⟨⟨l,gl,lo⟩,⟨r,gr,hi⟩⟩ := D.guards _ n s.pair.live₂
  obtain ⟨c,hc⟩ := w.step _ n
  have ext : Exterior p.support.toFinset c := by
    refine ⟨hc.1,fun v hv vp => ?_⟩
    exact (hc.2 _ hv).imp id (fun h =>
      h.resolve_right (disjoint_left.mp (s.fresh j (Or.inr (D.available _))) vp))
  have il := s.intact _ _ (Or.inr (D.available _)) gl
  have ir := s.intact _ _ (Or.inr (D.available _)) gr
  rcases rail_turn t.hp s.path ext lo hi (w.bounded r) il ir with ⟨q,move⟩ | ⟨q,move⟩
  · obtain ⟨next,length⟩ := s.after gl hc move
    exact ⟨l,q,next,gl.earlier,length⟩
  · obtain ⟨next,length⟩ := s.after gr hc move
    exact ⟨r,q,next,gr.earlier,length⟩

end State
end Pollution
end LargeTransversals.Upper

end
