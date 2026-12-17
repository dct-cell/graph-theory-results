module

public import LPTLCT.Upper.Sectors.Ladder

@[expose] public section

section

noncomputable section

/-!
# Physical hulls of the candidate ancestor bands

The coordinate bank is defined on every group name, using zero when
there are no choices. For a nonempty group each endpoint is an endpoint
of an actual band. This lets a test certify clearance using only the
two recorded extreme coordinates.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset Search Inherit

namespace Interval

variable {ι : Type*} {s : Finset ι} {f : ι → Interval}

def band (B : Band) : Interval :=
  ⟨B.lo,B.hi, (min_le_left _ _).trans (le_max_left _ _)⟩

def hull (s : Finset ι) (f : ι → Interval) : Interval :=
  if h : s.Nonempty then
    ⟨(s.image (fun i => (f i).lo)).min' (h.image _),
      (s.image (fun i => (f i).hi)).max' (h.image _),by
        obtain ⟨i,hi⟩ := h
        exact (min'_le _ _ (mem_image_of_mem (fun i => (f i).lo) hi)).trans
          ((f i).le.trans (le_max' _ _ (mem_image_of_mem (fun i => (f i).hi) hi)))⟩
  else point 0

theorem hull_lo (h : s.Nonempty) (f : ι → Interval) :
    ∃ i ∈ s, (hull s f).lo = (f i).lo := by
  rw [hull,dite_eq_left h]
  obtain ⟨i,hi,eq⟩ := mem_image.mp (min'_mem (s.image (fun i => (f i).lo)) (h.image _))
  exact ⟨i,hi,eq.symm⟩

theorem hull_hi (h : s.Nonempty) (f : ι → Interval) :
    ∃ i ∈ s, (hull s f).hi = (f i).hi := by
  rw [hull,dite_eq_left h]
  obtain ⟨i,hi,eq⟩ := mem_image.mp (max'_mem (s.image (fun i => (f i).hi)) (h.image _))
  exact ⟨i,hi,eq.symm⟩

theorem hull_contains {i : ι} (hi : i ∈ s) (f : ι → Interval) :
    (hull s f).Contains (f i) := by
  rw [hull,dite_eq_left (show s.Nonempty from ⟨i,hi⟩)]
  exact ⟨min'_le _ _ (mem_image_of_mem (fun i => (f i).lo) hi),le_max' _ _ (mem_image_of_mem (fun i => (f i).hi) hi)⟩

theorem hull_le {n : ℕ} (h : ∀ i ∈ s, (f i).hi ≤ n) : (hull s f).hi ≤ n := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi,eq⟩ := hull_hi hs f
    exact eq.trans_le (h i hi)
  · rw [hull,dite_eq_right hs]
    exact Nat.zero_le _

theorem hull_before {u : Finset ι} {g : ι → Interval}
    (hs : s.Nonempty) (hu : u.Nonempty)
    (ord : ∀ i ∈ s, ∀ k ∈ u, (f i).Before (g k)) : (hull s f).Before (hull u g) := by
  obtain ⟨i,hi,ei⟩ := hull_hi hs f
  obtain ⟨k,hk,ek⟩ := hull_lo hu g
  rw [Before,ei,ek]
  exact ord _ hi _ hk

end Interval

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

namespace Bank

def slots (g : ℕ) (l : Fin j) (i : Fin (slotCount M)) :=
  Interval.hull (L.options l g i) (fun p => Interval.band ((L.layer l).band p))

variable {g : ℕ}

theorem lo (hnon : (L.fiber 0 g).Nonempty) (l : Fin j) (i : Fin (slotCount M)) :
    ∃ p ∈ L.options l g i, (slots L g l i).lo = ((L.layer l).band p).lo :=
  Interval.hull_lo (L.nonempty l hnon i) (fun p => Interval.band ((L.layer l).band p))

theorem hi (hnon : (L.fiber 0 g).Nonempty) (l : Fin j) (i : Fin (slotCount M)) :
    ∃ p ∈ L.options l g i, (slots L g l i).hi = ((L.layer l).band p).hi :=
  Interval.hull_hi (L.nonempty l hnon i) (fun p => Interval.band ((L.layer l).band p))

theorem cover {l : Fin j} {g : ℕ} {i : Fin (slotCount M)} {p : ℕ}
    (hp : p ∈ L.options l g i) :
    (slots L g l i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ (slots L g l i).hi :=
  Interval.hull_contains hp (fun p => Interval.band ((L.layer l).band p))

theorem bound (g : ℕ) (l : Fin j) (i : Fin (slotCount M)) :
    (slots L g l i).hi ≤ z.t.p.length :=
  Interval.hull_le (s := L.options l g i) (f := fun p => Interval.band ((L.layer l).band p))
    (fun p hp => (L.layer l).length p (L.eligible hp))

end Bank

end LargeTransversals.Upper.Cube.Hull

end

end

section

noncomputable section

/-!
# Ordered intervals for whole groups and for restricted ancestor trees

Every older level supplies closed intervals containing all the admissible
cuts of the corresponding role. At the bottom, the same selection also
controls the physical ranks on the short arc of the missed cycle.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

def lastLevel {j : ℕ} (hj : 0 < j) : Fin j := ⟨j-1,by omega⟩

theorem last_eq {l : Fin j} (hj : 0 < j) (h : l.val+1 = j) : lastLevel hj = l := by
  apply Fin.ext
  change j-1 = l.val
  omega

theorem last_bottom (hj : 0 < j) : (lastLevel hj).val+1 = j := Nat.sub_add_cancel hj

namespace Family

variable (L : Ladder z M cap j fr group) (hj : 0 < j) (g : Bool → ℕ)

def build (U : Fin j → Bool → Fin (slotCount M) → Finset ℕ)
    (sub : ∀ l b i, U l b i ⊆ L.options l (g b) i)
    (ne : ∀ l b i, (U l b i).Nonempty) : Family j (slotCount M) where
  slots l b i := Interval.hull (U l b i) (fun p => Interval.band ((L.layer l).band p))
  rank b i := Interval.hull (U (lastLevel hj) b i) (fun p => Interval.point ((L.frame j).rank p))
  ordered l b i k ik := by
    apply Interval.hull_before (ne l b i) (ne l b k)
    exact fun _ hp _ hq => L.before l (g b) ik (sub l b i hp) (sub l b k hq)
  ranked b i k diff := by
    let l := lastLevel hj
    let f (r) := Interval.hull (U l b r) (fun p => Interval.point ((L.frame j).rank p))
    have ord (x y) (lt : x < y) : (f x).Apart (f y) := by
      rcases L.bottom l (last_bottom hj) (g b) lt with left | right
      · left
        apply Interval.hull_before (ne l b x) (ne l b y)
        exact fun _ hp _ hq => left _ (sub l b x hp) _ (sub l b y hq)
      · right
        apply Interval.hull_before (ne l b y) (ne l b x)
        exact fun _ hq _ hp => right _ (sub l b x hp) _ (sub l b y hq)
    exact (lt_or_gt_of_ne diff).elim (ord i k) fun h => (ord k i h).symm

/-- A whole group is used in the coordinate bank of the signature
argument. In particular the endpoints are independent of a later choice
of two actual labels. -/
def ofLadder (ne : ∀ b, (L.fiber 0 (g b)).Nonempty) : Family j (slotCount M) :=
  build L hj g (fun l b => L.options l (g b))
    (fun _ _ _ => Subset.refl _) (fun l b i => L.nonempty l (ne b) i)

variable (ne : ∀ b, (L.fiber 0 (g b)).Nonempty)

theorem slots_ladder (l : Fin j) (b : Bool) (i : Fin (slotCount M)) :
    (ofLadder L hj g ne).slots l b i = Bank.slots L (g b) l i := rfl

theorem cover {l : Fin j} {b : Bool} {i : Fin (slotCount M)} {p : ℕ}
    (hp : p ∈ L.options l (g b) i) :
    ((ofLadder L hj g ne).slots l b i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ ((ofLadder L hj g ne).slots l b i).hi :=
  Bank.cover L hp

theorem rank_cover {l : Fin j} {b : Bool} {i : Fin (slotCount M)} {p : ℕ}
    (hl : l.val + 1 = j) (hp : p ∈ L.options l (g b) i) :
    ((ofLadder L hj g ne).rank b i).Has ((L.frame j).rank p) := by
  rw [← last_eq hj hl] at hp
  exact Interval.hull_contains hp (fun p => Interval.point ((L.frame j).rank p))

section Local

variable (Y : Bool → Finset ℕ) (sub : ∀ b, Y b ⊆ L.fiber 0 (g b))
    (used : ∀ b, (Y b).Nonempty)

/-- Restrict the bank to the two finite sets of top labels if desired.
The groups and the two roles need not be distinct. -/
def ofLocal : Family j (slotCount M) :=
  build L hj g (fun l b => L.localOptions l (Y b))
    (fun l b i => L.local_sub l (sub b) i) (fun l b i => L.local_nonempty l (used b) i)

theorem lo_local (l : Fin j) (b : Bool) (i : Fin (slotCount M)) :
    ∃ p ∈ L.localOptions l (Y b) i,
      ((ofLocal L hj g Y sub used).slots l b i).lo = ((L.layer l).band p).lo :=
  Interval.hull_lo (L.local_nonempty l (used b) i)
    (fun p => Interval.band ((L.layer l).band p))

theorem hi_local (l : Fin j) (b : Bool) (i : Fin (slotCount M)) :
    ∃ p ∈ L.localOptions l (Y b) i,
      ((ofLocal L hj g Y sub used).slots l b i).hi = ((L.layer l).band p).hi :=
  Interval.hull_hi (L.local_nonempty l (used b) i)
    (fun p => Interval.band ((L.layer l).band p))

theorem cover_local {l : Fin j} {b : Bool} {i : Fin (slotCount M)} {p : ℕ}
    (hp : p ∈ L.localOptions l (Y b) i) :
    ((ofLocal L hj g Y sub used).slots l b i).lo ≤ ((L.layer l).band p).lo ∧
      ((L.layer l).band p).hi ≤ ((ofLocal L hj g Y sub used).slots l b i).hi :=
  Interval.hull_contains hp (fun p => Interval.band ((L.layer l).band p))

theorem rank_local {l : Fin j} {b : Bool} {i : Fin (slotCount M)} {p : ℕ}
    (hl : l.val + 1 = j) (hp : p ∈ L.localOptions l (Y b) i) :
    ((ofLocal L hj g Y sub used).rank b i).Has ((L.frame j).rank p) := by
  rw [← last_eq hj hl] at hp
  exact Interval.hull_contains hp (fun p => Interval.point ((L.frame j).rank p))

theorem local_inside (l : Fin j) (b : Bool) (i : Fin (slotCount M)) :
    (Bank.slots L (g b) l i).Contains ((ofLocal L hj g Y sub used).slots l b i) := by
  obtain ⟨p,hp,ep⟩ := lo_local L hj g Y sub used l b i
  obtain ⟨q,hq,eq⟩ := hi_local L hj g Y sub used l b i
  rw [Interval.Contains,ep,eq]
  exact ⟨(Bank.cover L (L.local_sub l (sub b) i hp)).1,
    (Bank.cover L (L.local_sub l (sub b) i hq)).2⟩

end Local

end Family

end LargeTransversals.Upper.Cube.Hull

end

end

section

noncomputable section

/-!
# Free assignments on an actual ladder

The obstacles are either individual current windows and optional gaps,
or the two spans of alternative windows and the hull of the two targets.
The selection also allows a forbidden original arm.
-/

namespace LargeTransversals.Upper.Cube.Hull

open Finset Search Inherit

variable {j M R : ℕ}

theorem slotCount_large (M : ℕ) : 20*M+201 ≤ slotCount M := by
  unfold slotCount
  omega

theorem pick (depth : j ≤ M) (A : Family j (slotCount M)) (O : Finset Interval)
    (few : O.card ≤ 11) (thin : Thin A O) : Nonempty (Pick A O) :=
  selection depth (slotCount_large M) A O few thin

theorem pick_endpoints (depth : j ≤ M) (A : Family j (slotCount M)) (O : Finset Interval)
    (few : O.card ≤ 11)
    (clear : ∀ o ∈ O, ∀ l b i, ¬o.Has (A.slots l b i).lo ∧ ¬o.Has (A.slots l b i).hi) :
    Nonempty (Pick A O) :=
  pick depth A O few (thin_of_endpoints clear)

theorem Thin.insert_point {A : Family j R} {O : Finset Interval}
    (thin : Thin A O) (x : ℕ) : Thin A (insert (Interval.point x) O) := by
  intro l b o ho i r lt
  rcases mem_insert.mp ho with rfl | ho
  · have sep := A.ordered l b i r lt
    simp only [Interval.point, Interval.Apart,Interval.Before] at sep ⊢
    omega
  · exact thin _ _ _ ho _ _ lt

theorem pick_extra (depth : j ≤ M) (A : Family j (slotCount M)) (O : Finset Interval)
    (few : O.card ≤ 10) (thin : Thin A O) (x : ℕ) :
    ∃ p : Pick A O, ∀ l b, ¬(p.span l b).Has x := by
  have size := (card_insert_le (Interval.point x) O).trans (Nat.succ_le_succ few)
  obtain ⟨p⟩ := pick depth A _ size (thin.insert_point x)
  refine ⟨⟨p.ix,p.span,p.increasing,p.holds,p.apart,
    fun l b o ho => p.clear l b o (mem_insert_of_mem ho),p.bottom⟩,?_⟩
  intro l b has
  exact (p.clear l b (Interval.point x) (mem_insert_self _ _)).disjoint has ⟨le_rfl,le_rfl⟩

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {cap : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group) (hj : 0 < j) (g : Bool → ℕ)
    (ne : ∀ b, (L.fiber 0 (g b)).Nonempty)

/-- When the obstacles avoid each actual band endpoint, they also avoid
the extremities of the full group hulls needed to test two occurrences. -/
theorem thin_bands (O : Finset Interval)
    (clear : ∀ o ∈ O, ∀ l b i, ∀ p ∈ L.options l (g b) i,
      ¬o.Has ((L.layer l).band p).lo ∧ ¬o.Has ((L.layer l).band p).hi) :
    Thin (Family.ofLadder L hj g ne) O := by
  apply thin_of_endpoints
  intro o ho l b i
  rw [Family.slots_ladder]
  obtain ⟨p,hp,ep⟩ := Bank.lo L (ne b) l i
  obtain ⟨q,hq,eq⟩ := Bank.hi L (ne b) l i
  rw [ep,eq]
  exact ⟨(clear o ho l b i p hp).1,(clear o ho l b i q hq).2⟩

/-- A single arm can be excluded in advance. Its root coordinate is
absent from every selected strip, so the arm cannot occur at the bottom. -/
theorem pick_without_arm (depth : j ≤ M) (O : Finset Interval)
    (few : O.card ≤ 10) (thin : Thin (Family.ofLadder L hj g ne) O)
    (x : ℕ) :
    ∃ p : Pick (Family.ofLadder L hj g ne) O, ∀ l b i, x ∉ L.options l (g b) (p.ix l b i) := by
  obtain ⟨p,hp⟩ := pick_extra depth _ _ few thin x
  refine ⟨p,?_⟩
  intro l b i hx
  have incl := Family.cover L hj g ne hx
  have bound := ((L.layer l).band x).bounds
  rw [(L.layer l).root x (L.eligible hx)] at bound
  exact hp l b ((p.contains l b i).has ⟨incl.1.trans bound.1,bound.2.trans incl.2⟩)

end LargeTransversals.Upper.Cube.Hull

end

end
