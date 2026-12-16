module

public import LPTLCT.Upper.Search.LevelPickOrder
public import LPTLCT.Upper.Search.PatternPorts
public import Mathlib.Data.Finset.Sum

@[expose] public section

section

/-!
# The two sides of a recorded conflict

Each head is the actual last incoming cable and the strictly earlier
history used on its side. A head is independent of the choice of the
free end of its issuing interval.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v : V}
  {r : G.Walk s t}

/-- A single delivery together with the history preceding it. -/
structure Head (r : G.Walk s t) (v : V) where
  F : Restore.File ℕ r
  c : Restore.Cable r v
  budget : ℕ
  ready : F.Entry c budget

/-- The ordinary part of a history does not include any starting positions. -/
def Ordinary (F : Restore.File ℕ r) (x : ℕ) : Prop :=
  ∃ i, InRange (F.book.tags i) x

/-- A vertex internal to some recorded cable. -/
def Interior (F : Restore.File ℕ r) (z : V) : Prop :=
  ∃ i y hy, z ∈ (F.link i y hy).inside

/-- A pivot reached in a direct test. The chosen departure time may be
larger than the horizon for an untagged first pivot. -/
structure Pivot (r : G.Walk s t) (x : ℕ) where
  F : Restore.File ℕ r
  bound : x ≤ r.length
  source : x ∈ F.start ∨ ∃ i, F.book.Ticket i x 1 (F.book.send x + 1)

/-- A position where a single history can use a rail vertex before any
initial trimming. -/
def Places (F : Restore.File ℕ r) (x : ℕ) : Prop :=
  x ∈ F.start ∨ Ordinary F x

/-- All the off-rail vertices that can be required for a given delivery,
apart from the terminal of its incoming cable. -/
def Head.Off (h : Head r v) (z : V) : Prop :=
  z ∈ h.c.inside ∨ Interior h.F z

/-- The two requirements separating different histories. The terminal
at a meeting is checked separately. -/
def Apart (F F' : Restore.File ℕ r) (A A' : V → Prop) : Prop :=
  (∀ x, Places F x → ¬ Places F' x) ∧ (∀ z, A z → ¬ A' z)

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Data of a two-ended connection

The mask distinguishes a whole temporary gap from the three positions where
its restoration can change an incidence. This permits a first contact in
a reserved block, without excluding all its old owners.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v : V}
  {r : G.Walk s t} {T g : ℕ}

/-- The endpoints are given in the coordinate order of the working rail.
Either endpoint may subsequently serve as a port. -/
structure Window where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def Window.contains (A : Window) (x : ℕ) : Prop := A.lo ≤ x ∧ x ≤ A.hi
def Window.endAt (A : Window) (x : ℕ) : Prop := x = A.lo ∨ x = A.hi
def Window.width (A : Window) : ℕ := A.hi - A.lo

/-- The region used by a test. The set 'starts' consists of potential
sources, not the entire two starting intervals. The 'body' includes both
ordinary ranges and the whole of a possible temporary bracket. The
'incident' part need only include the ends and pivot of that bracket. -/
structure Mask (V : Type*) where
  starts : Finset ℕ
  body : Finset ℕ
  incident : Finset ℕ
  outside : Finset V

variable {A B : Window} {M : Mask V}

structure Mask.Valid (M : Mask V) (r : G.Walk s t) (A B : Window) : Prop where
  first : A.lo ≤ A.hi ∧ A.hi ≤ r.length
  second : B.lo ≤ B.hi ∧ B.hi ≤ r.length
  separate : ∀ x, A.contains x → ¬ B.contains x
  issued : ∀ x ∈ M.starts, A.contains x ∨ B.contains x
  inside : M.incident ⊆ M.body
  regular : ∀ x ∈ M.body, x ≤ r.length ∧ ¬ A.contains x ∧ ¬ B.contains x
  external : ∀ z ∈ M.outside, z ∉ r.support

structure Bounds (M : Mask V) (A : Window) (T : ℕ) (F : Restore.File ℕ r) : Prop where
  early : F.horizon ≤ T
  source : ∀ x ∈ F.start, A.contains x ∧ x ∈ M.starts
  ordinary : ∀ x, Ordinary F x → x ∈ M.incident
  exterior : ∀ z, Interior F z → z ∈ M.outside

structure Head.Bounded (h : Head r v) (M : Mask V) (A : Window) (T : ℕ) : Prop
    extends Bounds M A T h.F where
  length : h.budget ≤ T
  last : h.c.inside ⊆ M.outside

structure Pivot.Bounded {x : ℕ} (p : Pivot r x) (M : Mask V)
    (A : Window) (T g : ℕ) : Prop extends Bounds M A T p.F where
  length : x ∉ p.F.start → p.F.book.send x ≤ T + g + 1

/-- The three forms of a conflict, with the two histories given in the
order of their roles. The two possible histories in a temporary bracket
may overlap. At most one of them will ever be used. -/
inductive Conflict (r : G.Walk s t) (A B : Window) (M : Mask V) (T g : ℕ) : Prop where
  | meet {v : V} (a b : Head r v)
      (left : a.Bounded M A T) (right : b.Bounded M B T)
      (point : v ∈ M.outside) (first : ¬ a.Off v) (second : ¬ b.Off v)
      (apart : Apart a.F b.F a.Off b.Off) : Conflict r A B M T g
  | direct {x : ℕ} (a : Head r (r.getVert x)) (b : Pivot r x)
      (left : a.Bounded M A T) (right : b.Bounded M B T g)
      (apart : Apart a.F b.F a.Off (Interior b.F)) : Conflict r A B M T g
  | bracket {x y z : ℕ}
      (l : Head r (r.getVert x)) (b : Head r (r.getVert y)) (u : Head r (r.getVert z))
      (lower : l.Bounded M A T) (middle : b.Bounded M B T) (upper : u.Bounded M A T)
      (xy : x < y) (yz : y < z) (short : z - x ≤ g)
      (sites : x ∈ M.incident ∧ y ∈ M.incident ∧ z ∈ M.incident)
      (gap : ∀ i, x ≤ i → i ≤ z → i ∈ M.body)
      (west : ∀ i, x ≤ i → i < z → ¬ Places l.F i)
      (east : ∀ i, x < i → i ≤ z → ¬ Places u.F i)
      (center : ∀ i, x ≤ i → i ≤ z → ¬ Places b.F i)
      (apartL : Apart l.F b.F l.Off b.Off)
      (apartU : Apart u.F b.F u.Off b.Off) : Conflict r A B M T g

/-- The ordering of the gates need not be the ordering of their roles. -/
structure Test (r : G.Walk s t) (A B : Window) (M : Mask V) (T g : ℕ) : Prop where
  valid : M.Valid r A B
  conflict : Conflict r A B M T g ∨ Conflict r B A M T g

omit [DecidableEq V] in
theorem Mask.Valid.swap (h : M.Valid r A B) : M.Valid r B A where
  first := h.second
  second := h.first
  separate x hb ha := h.separate x ha hb
  issued x hx := (h.issued x hx).symm
  inside := h.inside
  regular x hx := ⟨(h.regular x hx).1,(h.regular x hx).2.symm⟩
  external := h.external

theorem Test.swap (h : Test r A B M T g) : Test r B A M T g :=
  ⟨h.valid.swap, h.conflict.symm⟩

/-- The coordinates retained in the synchronization word. -/
def Mask.track (M : Mask V) (A B : Window) : Finset ℕ :=
  Icc A.lo A.hi ∪ Icc B.lo B.hi ∪ M.body

/-- Obstacles constrain sources but do not prevent the initial trim from
passing over them. -/
def Mask.used (M : Mask V) (r : G.Walk s t) :=
  M.outside ∪ (M.starts ∪ M.body).image r.getVert

/-- The positions where an old reservation may have to exclude owners. -/
def Mask.critical (M : Mask V) (r : G.Walk s t) :=
  M.outside ∪ M.incident.image r.getVert

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# The connection tests needed by the forward search

The oriented coordinate in a search increases from each gate to the
farther end of its issuing interval. The chosen gate set is a subset of
the protected pool except in the initial search, where this pool is empty.
-/

namespace LargeTransversals.Upper.Search.Forbid

open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t : V}
  {P : Finset V} {σ : ℕ}

/-- Geometric restrictions common to all tests, including the earlier
certificates. At a reserved contact, only the owners of the critical
positions are excluded. Every interval of ordinary changes has a critical
position in its block. -/
structure Allowed (r : G.Walk s t) (D R : Finset V) (fixed : Finset ℕ)
    (block : ℕ → ℕ) (exception : ℕ) (M : Mask V) : Prop where
  miss : Disjoint (M.used r) D
  old : (M.critical r ∩ R).card ≤ exception
  clear : Disjoint M.body fixed
  witness : ∀ x ∈ M.body, ∃ y ∈ M.incident, block y = block x

/-- Every reported test avoids the pool prefixes except for at most one
other gate. A search can use the whole initial intervals at that gate
when testing a temporary bracket. -/
def AvoidPrefixes (win : ℕ → Window) (pool : Finset ℕ)
    (a y : ℕ) (M : Mask V) : Prop :=
  ∃ e : ℕ, e ≠ a ∧ e ≠ y ∧
    ∀ b ∈ pool, b ≠ e → ∀ i, b ≤ i → i < (win b).lo → i ∉ M.body

/-- The local exclusion theorem used at an ordinary or stopped offer.
The exception budget is zero in the initial search and three later. -/
def Exclusion (t : Track G P σ) (labels : Finset ℕ) (win : ℕ → Window)
    (pool : Finset ℕ) (key : ℕ → Finset V) (D R : Finset V) (fixed : Finset ℕ)
    (block : ℕ → ℕ) (T g Z exception : ℕ) : Prop :=
  ∀ a ∈ labels, ∀ y ∈ labels, a ≠ y → ∀ M : Mask V,
    Test t.p (win a) (win y) M T g →
    Allowed t.p D R fixed block exception M →
    Disjoint (M.used t.p) (key a ∪ key y) →
    (M.body.image block).card ≤ 2*(Z+1)+1 →
    AvoidPrefixes win pool a y M → False

/-- The one-sided stop at an original link before any ordinary contact.
The last point is not in the exterior mask. -/
def Single (t : Track G P σ) (labels : Finset ℕ) (win : ℕ → Window)
    (link : ℕ → Finset V) (D R : Finset V) (fixed : Finset ℕ) (T : ℕ) : Prop :=
  ∀ a ∈ labels, ∀ y ∈ labels, a ≠ y → ∀ v ∈ link y, v ∉ P → v ∉ D →
    ∀ (h : Head t.p v) (M : Mask V), h.Bounded M (win a) T →
    (∀ x ∈ M.incident, x ≤ t.p.length ∧ ¬ (win a).contains x) →
    Disjoint M.incident fixed →
    (∀ z ∈ M.outside, z ∉ P) → Disjoint M.outside (D ∪ R) → False

/-- The relation to which level selection is applied. Its witnesses
supply the complete data of actual histories. -/
def certificates (t : Track G P σ) (win : ℕ → ℕ → Window)
    (D R : Finset V) (fixed : Finset ℕ) (block : ℕ → ℕ) (T g : ℕ) : LevelCert V :=
  fun j a y W => ∃ M : Mask V, Test t.p (win j a) (win j y) M T g ∧
    Allowed t.p D R fixed block 3 M ∧ Disjoint (M.used t.p) W

theorem certificates_mono (t : Track G P σ) (win : ℕ → ℕ → Window)
    (D R : Finset V) (fixed : Finset ℕ) (block : ℕ → ℕ) (T g : ℕ) :
    (certificates t win D R fixed block T g).Mono := by
  rintro j a y U W sub ⟨M,c,h,e⟩
  exact ⟨M,c,h,e.mono_right sub⟩

theorem certificates_swap (t : Track G P σ) (win : ℕ → ℕ → Window)
    (D R : Finset V) (fixed : Finset ℕ) (block : ℕ → ℕ) (T g j a y : ℕ)
    (W : Finset V) (h : certificates t win D R fixed block T g j a y W) :
    certificates t win D R fixed block T g j y a W := by
  obtain ⟨M,c,l,e⟩ := h
  exact ⟨M,c.swap,l,e⟩

omit [DecidableEq V] in
theorem AvoidPrefixes.swap {win : ℕ → Window} {pool : Finset ℕ}
    {a y : ℕ} {M : Mask V} (h : AvoidPrefixes win pool a y M) :
    AvoidPrefixes win pool y a M := by
  obtain ⟨e,f,g,v⟩ := h
  exact ⟨e,g,f,v⟩

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Selecting the earlier certificate on a rightward rail

In the current orientation the nearer (older) interval is to the left of
the farther (newer) interval. We reflect the gate names in the selection
lemma to place the old partner beyond the new one, keeping all costs and
all physical obstacle sets unchanged.
-/

namespace LargeTransversals.Upper.Search.Forbid

open Finset

variable {V : Type*} {X : Finset ℕ} {sector : ℕ → ℕ} {C : LevelCert V}
  {n R J B N : ℕ}

structure Selection (X : Finset ℕ) (sector : ℕ → ℕ) (C : LevelCert V)
    (n R J B : ℕ) where
  Y : Finset ℕ
  pool : Finset ℕ
  j : ℕ
  S : ℕ → Finset V
  sub : Y ⊆ pool
  inside : pool ⊆ X
  level : 1 ≤ j ∧ j ≤ J
  many : X.card ≤ 128 * R * (Nat.log 2 n + 1)^3 * Y.card
  few : pool.card ≤ 36 * (Nat.log 2 n + 1)^3 * Y.card
  small : ∀ y, (S y).card ≤ B * (Nat.log 2 n + 1)
  resolve : ∀ a ∈ Y, ∀ y ∈ Y, y < a → sector a = sector y →
    C j a y (S y) → 2 ≤ j ∧ ∀ W : Finset V, W.card ≤ B → ∀ e : ℕ,
      ∃ b ∈ pool, a < b ∧ sector b = sector y ∧ b ≠ e ∧ C (j-1) b y W

theorem exists_selection (N : ℕ) (bound : ∀ x ∈ X, x ≤ N) (mono : C.Mono)
    (size : X.card ≤ n) (r : 2 ≤ R) (steps : n < R^J) (jpos : 0 < J) :
    Nonempty (Selection X sector C n R J B) := by
  let f : ℕ → ℕ := fun x => N - x
  let rev : LevelCert V := fun j a y W => C j (f a) (f y) W
  have reverse_mono : rev.Mono := fun _ _ _ _ _ UV cert => mono UV cert
  have flip (x : ℕ) (hx : x ≤ N) : f (f x) = x := by unfold f; omega
  have inj : Set.InjOn f (X : Set ℕ) := by
    intro x hx y hy h
    exact (flip x (bound x hx)).symm.trans ((congrArg f h).trans (flip y (bound y hy)))
  have card : (X.image f).card = X.card := card_image_of_injOn inj
  obtain ⟨p⟩ := LevelPick.exists_pick (X.image f) (sector ∘ f) rev (B:=B)
    reverse_mono (card.trans_le size) r steps jpos
  have inPool : p.pool.image f ⊆ X := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (p.inside hy)
    rwa [flip z (bound z hz)]
  have bd (x : ℕ) (hx : x ∈ p.pool) : x ≤ N := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp (p.inside hx)
    exact Nat.sub_le _ _
  have fc : (p.Y.image f).card = p.Y.card := by
    apply card_image_of_injOn
    intro x hx y hy eq
    exact (flip x (bd x (p.sub hx))).symm.trans
      ((congrArg f eq).trans (flip y (bd y (p.sub hy))))
  refine ⟨{
    Y := p.Y.image f
    pool := p.pool.image f
    j := p.j
    S := fun y => p.S (f y)
    sub := image_subset_image p.sub
    inside := inPool
    level := p.level
    many := by rw [fc,← card]; exact p.many
    few := by rw [fc]; exact card_image_le.trans p.few
    small := fun y => p.small (f y)
    resolve := ?_
  }⟩
  intro a ha y hy ya same cert
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  have ik : i < k := by unfold f at ya; omega
  rw [flip k (bd k (p.sub hk))] at cert
  obtain ⟨level,get⟩ := p.resolve i hi k hk ik same cert
  refine ⟨level, ?_⟩
  intro W hw e
  obtain ⟨b,hb,bi,base,ne,old⟩ := get W hw (f e)
  refine ⟨f b,mem_image_of_mem _ hb,?_,base,?_,old⟩
  · have le := bd i (p.sub hi)
    unfold f
    omega
  · intro eq
    apply ne
    rw [← eq,flip b (bd b hb)]

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # Simultaneous resolution on all openings with the same filtered order -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v m z : V}
  {r : G.Walk s t} {T g α β : ℕ} {A B : Window} {M : Mask V}

def Mask.Cuts (M : Mask V) (r : G.Walk s t) (A B : Window) (e : Sym2 V) : Prop :=
  ∃ i, i < r.length ∧ e = edge r i ∧ i ∈ M.track A B ∧ i+1 ∈ M.track A B

/-- The marker reserved for the temporary opening meets only the rail and
the physical outside when resolving a connection. -/
structure Frames (r : G.Walk s t) (A B : Window) (M : Mask V)
    (T g α β : ℕ) (m : V) (p : G.Walk (r.getVert α) (r.getVert β)) : Prop where
  simple : p.IsPath
  long : A.width + B.width + 2*T + g + 10 ≤ p.length
  west : A.endAt α
  east : B.endAt β
  first : Restore.Intact r p A.lo A.hi
  second : Restore.Intact r p B.lo B.hi
  sound : ∀ i ∈ M.body, Restore.Sound r p i
  free : ∀ v ∈ M.outside, v ∉ p.support
  fresh : m ∉ p.support
  rail : ∀ v ∈ r.support, G.Adj v m
  outside : ∀ v ∈ M.outside, G.Adj v m

/-- Resolution removes the provisional marker and charges actual changed
sites. All vertices newly inserted off the rail are known. -/
structure Result (r : G.Walk s t) (A B : Window) (M : Mask V)
    (T g α β : ℕ) (m : V) (p : G.Walk (r.getVert α) (r.getVert β))
    (sites : Finset V) {z : V} (q : G.Walk z z) : Prop where
  cycle : q.IsCycle
  length : p.length ≤ q.length + (A.width + B.width + 2*T + g + 5)
  small : sites.card ≤ 12*T + 20
  touched : ∀ v ∈ sites, v = m ∨ v ∈ M.critical r ∨
    ∃ i, (A.contains i ∨ B.contains i) ∧ r.getVert i = v
  keep : ∀ e ∈ p.edges, ¬ M.Cuts r A B e → e ∈ q.edges
  removed : m ∉ q.support
  sound : ∀ i, i ≤ r.length → r.getVert i ∉ sites →
    Restore.Sound r p i → Restore.Sound r q i
  support : ∀ v ∈ q.support, v ∈ p.support ∨ v ∈ M.outside ∨
    ∃ i ∈ M.track A B, r.getVert i = v
  physical : ∀ v ∈ q.support, v ∉ r.support → v ∈ p.support ∨ v ∈ sites

/-- For each possible initial projected word there is a single set of
changed sites that works simultaneously for all compatible openings. -/
def Parallel (r : G.Walk s t) (A B : Window) (M : Mask V) (T g : ℕ) : Prop :=
  ∀ {α β : ℕ} {m : V} (p : G.Walk (r.getVert α) (r.getVert β)) (keep : V → Bool),
    Frames r A B M T g α β m p →
    (∀ i ∈ M.track A B, keep (r.getVert i) = true) →
    ∃ sites : Finset V, ∀ p' : G.Walk (r.getVert α) (r.getVert β),
      Frames r A B M T g α β m p' → p'.support.filter keep = p.support.filter keep →
      ∃ (z : V) (q : G.Walk z z), Result r A B M T g α β m p' sites q

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # Both orientations of a test and the transfer of its local bounds -/

namespace LargeTransversals.Upper.Search.Forbid
open SimpleGraph Finset Restore Clock

variable {V : Type*} {G : SimpleGraph V} {s t v m z a b : V}
  {r : G.Walk s t} {T g α β x : ℕ} {A B : Window} {M : Mask V}

theorem Window.endAt.contains (h : A.endAt x) (ne : A.lo ≤ A.hi) : A.contains x := by
  rcases h with rfl | rfl <;> exact ⟨by omega,by omega⟩

theorem Window.contains.between {l u : ℕ}
    (hl : A.contains l) (hu : A.contains u) (hx : Between l u x) : A.contains x :=
  ⟨(le_min hl.1 hu.1).trans hx.1, hx.2.trans (max_le hl.2 hu.2)⟩

theorem Mask.track_swap (M : Mask V) (A B : Window) : M.track A B = M.track B A := by
  unfold track
  rw [union_comm (Icc _ _) (Icc _ _)]

theorem Mask.mem_track : x ∈ M.track A B ↔ A.contains x ∨ B.contains x ∨ x ∈ M.body := by
  simp only [track,Window.contains,mem_union,mem_Icc,or_assoc]

theorem Mask.Valid.track_le (h : M.Valid r A B) (hx : x ∈ M.track A B) : x ≤ r.length := by
  rcases Mask.mem_track.mp hx with w | w | w
  · exact w.2.trans h.first.2
  · exact w.2.trans h.second.2
  · exact (h.regular x w).1

theorem Mask.Valid.left (h : M.Valid r A B) (ha : A.endAt α) :
    A.contains α := ha.contains h.first.1

theorem Mask.Valid.right (h : M.Valid r A B) (hb : B.endAt β) :
    B.contains β := hb.contains h.second.1

theorem Mask.Valid.distinct (h : M.Valid r A B) (ha : A.endAt α) (hb : B.endAt β) :
    α ≠ β := fun e => h.separate α (h.left ha) (e.symm ▸ h.right hb)

theorem Mask.cuts_swap {e : Sym2 V} : M.Cuts r A B e ↔ M.Cuts r B A e := by
  unfold Cuts
  rw [track_swap M A B]

variable {p : G.Walk (r.getVert α) (r.getVert β)}

theorem Frames.swap (h : Frames r A B M T g α β m p) :
    Frames r B A M T g β α m p.reverse where
  simple := h.simple.reverse
  long := by rw [Walk.length_reverse, Nat.add_comm B.width]; exact h.long
  west := h.east
  east := h.west
  first i il ih := by rw [Walk.edges_reverse, List.mem_reverse]; exact h.second i il ih
  second i il ih := by rw [Walk.edges_reverse, List.mem_reverse]; exact h.first i il ih
  sound i hi v j hj hj' := by
    rw [Walk.edges_reverse, List.mem_reverse]
    rw [Walk.support_reverse, List.mem_reverse] at v
    exact h.sound i hi v j hj hj'
  free v hv := by rw [Walk.support_reverse, List.mem_reverse]; exact h.free v hv
  fresh := by rw [Walk.support_reverse, List.mem_reverse]; exact h.fresh
  rail := h.rail
  outside := h.outside

theorem Frames.marker_off (h : Frames r A B M T g α β m p) : m ∉ r.support :=
  fun hm => (h.rail m hm).ne rfl

theorem Frames.marker_clear (h : Frames r A B M T g α β m p) : m ∉ M.outside :=
  fun hm => (h.outside m hm).ne rfl

variable [DecidableEq V] {F H : Restore.File ℕ r}

theorem Result.flip {sites : Finset V} {q : G.Walk z z}
    (h : Result r B A M T g β α m p.reverse sites q) :
    Result r A B M T g α β m p sites q where
  cycle := h.cycle
  length := by rw [Nat.add_comm A.width]; simpa only [Walk.length_reverse] using h.length
  small := h.small
  touched v hv := by
    rcases h.touched v hv with e | k | ⟨i,w,rfl⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr ⟨i,w.symm,rfl⟩)
  keep e he ne := h.keep e (by rwa [Walk.edges_reverse, List.mem_reverse])
    (fun cut => ne (Mask.cuts_swap.mpr cut))
  removed := h.removed
  sound i le free sound := h.sound i le free (by
    intro mem j lt side
    rw [Walk.edges_reverse, List.mem_reverse]
    rw [Walk.support_reverse, List.mem_reverse] at mem
    exact sound mem j lt side)
  support v hv := by
    rw [Mask.track_swap M A B]
    simpa only [Walk.support_reverse, List.mem_reverse] using h.support v hv

  physical v hv off := by
    simpa only [Walk.support_reverse,List.mem_reverse] using h.physical v hv off

theorem Parallel.swap (h : Parallel r A B M T g) : Parallel r B A M T g := by
  intro α β m p keep fr on
  obtain ⟨sites,all⟩ := h p.reverse keep fr.swap (by rwa [Mask.track_swap M A B])
  refine ⟨sites,fun p' fr' eq => ?_⟩
  obtain ⟨z,q,res⟩ := all p'.reverse fr'.swap (by
    rw [Walk.support_reverse, Walk.support_reverse, List.filter_reverse,
      List.filter_reverse, eq])
  exact ⟨z,q,res.flip⟩

namespace Bounds
variable (h : Bounds M A T F) (ok : M.Valid r A B) (ha : A.endAt α)
include h ok ha

theorem fits : F.Fits α A.width where
  port_le := (ok.left ha).2.trans ok.first.2
  short x hx := by
    have am := ok.left ha
    have xm := (h.source x hx).1
    unfold Window.contains at am xm
    unfold Window.width Nat.dist
    omega
  separate x hx j hj i hi :=
    (ok.regular j (ok.inside (h.ordinary j ⟨i,hi⟩))).2.1
      ((ok.left ha).between (h.source x hx).1 hj)

theorem onRail (hx : F.OnRail α x) : A.contains x ∨ x ∈ M.incident := by
  rcases hx with ⟨y,hy,hxy⟩ | h'
  · exact Or.inl ((ok.left ha).between (h.source y hy).1 hxy)
  · exact Or.inr (h.ordinary x h')

theorem track (hx : F.OnRail α x) : x ∈ M.track A B :=
  Mask.mem_track.mpr ((h.onRail ok ha hx).imp_right (fun hi => Or.inr (ok.inside hi)))

theorem other (hx : F.OnRail α x) : ¬ B.contains x := by
  rcases h.onRail ok ha hx with hw | hi
  · exact ok.separate x hw
  · exact (ok.regular _ (ok.inside hi)).2.2

theorem used {e : Sym2 V} (he : F.UsedEdge α e) : M.Cuts r A B e := by
  obtain ⟨i,lt,eq,hi,hj⟩ := he
  exact ⟨i,lt,eq,h.track ok ha hi,h.track ok ha hj⟩

theorem independent {u w : V → Prop} (hb : B.endAt β) (k : Bounds M B T H)
    (ap : Apart F H u w) (x : ℕ) (hx : F.OnRail α x) : ¬ H.OnRail β x := by
  intro hx'
  rcases hx with ⟨y,hy,hxy⟩ | h'
  · exact k.other ok.swap hb hx' ((ok.left ha).between (h.source y hy).1 hxy)
  rcases hx' with ⟨y,hy,hxy⟩ | h''
  · exact h.other ok ha (Or.inr h') ((ok.right hb).between (k.source y hy).1 hxy)
  exact ap.1 _ (Or.inr h') (Or.inr h'')

theorem free_of {w : G.Walk a b}
    (start : Restore.Intact r w A.lo A.hi)
    (sound : ∀ i, Ordinary F i → Restore.Sound r w i)
    (outside : ∀ v, Interior F v → v ∉ w.support) : F.Free α w where
  start x hx i hi hi' := by
    have h₁ := ok.left ha
    have h₂ := (h.source x hx).1
    exact start i ((le_min h₁.1 h₂.1).trans hi) (hi'.trans_le (max_le h₁.2 h₂.2))
  slots i := by
    by_cases hne : (F.book.tags i).Nonempty
    · have lo : low (F.book.tags i) ∈ F.book.tags i := by
        rw [Clock.low, dite_eq_left hne]
        exact min'_mem _ _
      have hi : high (F.book.tags i) ∈ F.book.tags i := by
        rw [Clock.high, dite_eq_left hne]
        exact max'_mem _ _
      exact intact_or_absent (range_bound hi).1 (F.tag_le _ _ hi)
        (fun x l u => sound x ⟨i,_,lo,_,hi,l,u⟩)
    · left
      simp only [Restore.Intact,Clock.low,Clock.high,dite_eq_right hne]
      omega
  clear i y hy := disjoint_left.mpr fun z hz hw =>
    outside z ⟨i,y,hy,hz⟩ (List.mem_toFinset.mp hw)

omit ha in
theorem free (fr : Frames r A B M T g α β m p) : F.Free α p :=
  h.free_of ok fr.west fr.first
    (fun i hi => fr.sound i (ok.inside (h.ordinary i hi)))
    (fun v hv => fr.free v (h.exterior v hv))

end Bounds

end LargeTransversals.Upper.Search.Forbid

end

section

noncomputable section

/-!
# A simultaneous obstacle set for a whole family of cuts

Queries depend only on the two issuing intervals and on the occupied
ordinary blocks of the current conflict. All possible earlier gate
positions in one complementary interval therefore cost just one order.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore

variable {n x y i : ℕ} {block : ℕ → ℕ}

/-- A stationary coordinate is the only point of its block. -/
def Station (block : ℕ → ℕ) (n i : ℕ) : Prop :=
  ∀ x ≤ n, block x = block i → x = i

theorem Station.side (fixed : Station block n i) (convex : Clear.Convex block n)
    (hx : x ≤ n) (hy : y ≤ n) (same : block x = block y) : x < i ↔ y < i := by
  constructor
  · intro lt
    by_contra! le
    exact lt.ne (fixed x hx (convex x i y lt.le le hy same))
  · intro lt
    by_contra! le
    exact lt.ne (fixed y hy (convex y i x lt.le le hx same.symm))

variable {V : Type*} {G : SimpleGraph V} {s t m : V} {r : G.Walk s t}
  {A B : Window} {M : Mask V} {T g Z α β : ℕ}

/-- Choose one representative per occupied block and one per starting
interval. The representatives work before the unknown gate is specified. -/
theorem representatives (valid : M.Valid r A B)
    (convex : Clear.Convex block r.length)
    (size : (M.body.image block).card ≤ 2*(Z+1)+1) :
    ∃ (C : Finset ℕ) (rep : ℕ → ℕ), C.card + 1 ≤ 2*(Z+1)+4 ∧
      (∀ x ∈ M.track A B, rep x ∈ C) ∧
      ∀ i, Station block r.length i → A.hi < i → B.hi < i →
        ∀ x ∈ M.track A B, x < i ↔ rep x < i := by
  classical
  let E := M.body.image block
  have has : ∀ e, ∃ x, e ∈ E → x ∈ M.body ∧ block x = e := by
    intro e
    by_cases he : e ∈ E
    · obtain ⟨x,hx,hb⟩ := mem_image.mp he
      exact ⟨x,fun _ => ⟨hx,hb⟩⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose f hf using has
  let rep (x : ℕ) := if A.contains x then A.lo else
    if B.contains x then B.lo else f (block x)
  refine ⟨insert A.lo (insert B.lo (E.image f)),rep,?_,?_,?_⟩
  · have ca := card_insert_le A.lo (insert B.lo (E.image f))
    have cb := card_insert_le B.lo (E.image f)
    have cc : (E.image f).card ≤ 2*(Z+1)+1 := card_image_le.trans size
    omega
  · intro x hx
    rw [mem_insert,mem_insert]
    unfold rep
    split
    · exact Or.inl rfl
    rename_i ha
    split
    · exact Or.inr (Or.inl rfl)
    rename_i hb
    have mem := ((Mask.mem_track.mp hx).resolve_left ha).resolve_left hb
    exact Or.inr (Or.inr (mem_image_of_mem _ (mem_image_of_mem _ mem)))
  · intro i fixed hA hB x hx
    unfold rep
    split
    · rename_i ia
      exact iff_of_true (ia.2.trans_lt hA) (valid.first.1.trans_lt hA)
    rename_i ha
    split
    · rename_i ib
      exact iff_of_true (ib.2.trans_lt hB) (valid.second.1.trans_lt hB)
    rename_i hb
    have mem := ((Mask.mem_track.mp hx).resolve_left ha).resolve_left hb
    obtain ⟨hf₁,hf₂⟩ := hf _ (mem_image_of_mem block mem)
    exact fixed.side convex (valid.track_le hx) (valid.regular _ hf₁).1 hf₂.symm

/-- What can be seen from the current records on the initially opened
path. D contains all possible fixed cuts for one parent choice. -/
structure Visible (r : G.Walk s t) (Q D : Finset ℕ) (i : ℕ)
    {a b : V} (p : G.Walk a b) : Prop where
  present : ∀ x ∈ Q, r.getVert x ∈ p.support
  full : ∀ x ∈ Q, ∀ y ∈ Q, x < y → (x < i ↔ y < i) →
    (∀ j ∈ D, j < x ∨ y < j) → Restore.Intact r p x y

variable [DecidableEq V]

/-- The empty order classes incur no cost. -/
theorem Parallel.one (plan : Parallel r A B M T g)
    {keep : V → Bool} (hk : ∀ x ∈ M.track A B, keep (r.getVert x) = true)
    (α β : ℕ) (m : V) (word : List V) :
    ∃ sites : Finset V, sites.card ≤ 12*T+20 ∧
      ∀ p : G.Walk (r.getVert α) (r.getVert β), Frames r A B M T g α β m p →
        p.support.filter keep = word →
        ∃ z : V, ∃ q : G.Walk z z, Result r A B M T g α β m p sites q := by
  by_cases ex : ∃ p : G.Walk (r.getVert α) (r.getVert β),
      Frames r A B M T g α β m p ∧ p.support.filter keep = word
  · obtain ⟨p,fr,rfl⟩ := ex
    obtain ⟨sites,applyAll⟩ := plan p keep fr hk
    obtain ⟨_,_,res⟩ := applyAll p fr rfl
    exact ⟨sites,res.small,applyAll⟩
  exact ⟨∅,by simp,fun p fr eq => (ex ⟨p,fr,eq⟩).elim⟩

theorem Parallel.obstacles (plan : Parallel r A B M T g) (hr : r.IsPath)
    (valid : M.Valid r A B) (convex : Clear.Convex block r.length)
    (size : (M.body.image block).card ≤ 2*(Z+1)+1)
    (α β : ℕ) (m : V) (U : Finset ℕ) (D : ℕ → Finset ℕ)
    (d : ℕ) (bound : ∀ u ∈ U, (D u).card ≤ d) :
    ∃ S : Finset V, S.card ≤ U.card * ((2*(Z+1)+4) * LevelPick.orderCost d) * (12*T+20) ∧
      ∀ u ∈ U, ∀ i, Station block r.length i → A.hi < i → B.hi < i →
        ∀ p : G.Walk (r.getVert α) (r.getVert β), Frames r A B M T g α β m p →
          Visible r (M.track A B) (D u) i p →
          ∃ sites ⊆ S, ∃ z : V, ∃ q : G.Walk z z, Result r A B M T g α β m p sites q := by
  classical
  obtain ⟨C,rep,hC,cover,rep_side⟩ := representatives valid convex size
  let Q := M.track A B
  let keep : V → Bool := fun v => decide (v ∈ Q.image r.getVert)
  have hk (v : V) : keep v = true ↔ v ∈ Q.image r.getVert := decide_eq_true_iff
  have seen (x : ℕ) (hx : x ∈ Q) := (hk _).mpr (mem_image_of_mem _ hx)
  have limit (x : ℕ) (hx : x ∈ Q) := valid.track_le hx
  choose words cost admissible using fun u =>
    LevelPick.filtered_orders hr Q (D u) C limit rep cover keep hk
  let W := U.biUnion words
  have wc : W.card ≤ U.card * ((2*(Z+1)+4) * LevelPick.orderCost d) := by
    apply card_biUnion_le_card_mul
    intro u hu
    exact (cost u).trans (Nat.mul_le_mul hC (LevelPick.orderCost_mono (bound _ hu)))
  choose pay price replay using plan.one seen α β m
  refine ⟨W.biUnion pay,?_,?_⟩
  · exact (card_biUnion_le_card_mul W pay (12*T+20) (fun v _ => price v)).trans
      (Nat.mul_le_mul_right _ wc)
  · intro u hu i fixed left right p fr vis
    have mem := admissible u p fr.simple vis.present i
      (rep_side i fixed left right) vis.full
    exact ⟨pay (p.support.filter keep),
      fun _ hv => mem_biUnion.mpr ⟨_,mem_biUnion.mpr ⟨u,hu,mem⟩,hv⟩,
      replay _ p fr rfl⟩

end LargeTransversals.Upper.Search.Forbid

end

end

section

/-!
# Geometry for the three-gate comparison

`Land` records the starts in the current orientation. `Supply` records
the parents in the original orientation. The address map is the only
change of coordinates used in the order hypotheses.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ cap J : ℕ} {t : Track G P σ} {A : Frame t}

/-- The stationary grid and the adjacent starting intervals of all gates
before choosing a level. -/
structure Land (t : Track G P σ) (R : Finset V) (good fixed : Finset ℕ)
    (win : ℕ → ℕ → Window) (block : ℕ → ℕ) (cap J : ℕ) : Prop where
  convex : Clear.Convex block t.p.length
  station : ∀ i ∈ fixed, i ≤ t.p.length → Station block t.p.length i
  root : ∀ y ∈ good, y ∈ fixed
  pins : ∀ y ∈ good, ∀ j, 1 ≤ j → j ≤ J →
    (win j y).lo ∈ fixed ∧ (win j y).hi ∈ fixed
  limits : ∀ y ∈ good, ∀ j, 1 ≤ j → j ≤ J →
    y < (win j y).lo ∧ (win j y).lo ≤ (win j y).hi ∧
      (win j y).hi ≤ t.p.length ∧ (win j y).hi - y ≤ cap
  adjacent : ∀ y ∈ good, ∀ j, 2 ≤ j → j ≤ J →
    (win (j-1) y).hi + 1 = (win j y).lo
  off : ∀ y ∈ good, ∀ j, 1 ≤ j → j ≤ J →
    ∀ x, y ≤ x → x ≤ (win j y).hi → t.p.getVert x ∉ R
  separate : ∀ y ∈ good, ∀ z ∈ good, y < z → ∀ j, 1 ≤ j → j ≤ J → (win j y).hi < z

/-- Immediate parent and gate coordinates in the current orientation.
Original coordinates index the finite supply. -/
structure Sector (S : Supply t A D cap) (rev gatesFirst : Bool)
    (R : Finset V) (good fixed : Finset ℕ) (sector : ℕ → ℕ) : Prop where
  previous : A.reserve ⊆ R
  held : ∀ p ∈ S.pool, S.area p ⊆ R
  oldPins : ∀ b ∈ A.anchors, ∀ x ∈ b.cuts, flip rev t.p.length x ∈ fixed
  pins : ∀ p ∈ S.pool, ∀ x ∈ (S.band p).cuts, flip rev t.p.length x ∈ fixed
  forward : ∀ p ∈ S.pool, flip rev t.p.length (S.band p).port < flip rev t.p.length p
  short : ∀ p ∈ S.pool, (S.band p).hi - (S.band p).lo ≤ cap
  choices : ∀ y ∈ good, 20 ≤ (S.parents (flip rev t.p.length y)).card
  same : ∀ y ∈ good, ∀ z ∈ good, sector y = sector z →
    ∀ p ∈ S.parents (flip rev t.p.length y),
      if gatesFirst then z < flip rev t.p.length p else flip rev t.p.length p < z
  apart : ∀ y ∈ good, ∀ z ∈ good, y < z → sector y ≠ sector z →
    ∀ p ∈ S.parents (flip rev t.p.length y), ∀ q ∈ S.parents (flip rev t.p.length z),
      if gatesFirst then y < flip rev t.p.length p ∧ flip rev t.p.length p < z ∧
        z < flip rev t.p.length q
      else flip rev t.p.length p < y ∧ y < flip rev t.p.length q ∧ flip rev t.p.length q < z

def maxFixed (M : ℕ) := 100 * (1 + ∑ i ∈ range (M+1), footprintBound M i)

/-- Natural number assumptions used in the physical comparison. -/
structure Budget (M cap T g Z B d lost parents : ℕ) : Prop where
  time : T + g + 10 ≤ cap
  narrow : 50 * cap ≤ d
  long : lost + (40 + 12*M) * cap < d
  branch : parents * ((2*(Z+1)+4) * LevelPick.orderCost (maxFixed M)) * (12*T+20) ≤ B

end LargeTransversals.Upper.Search.Forbid

end

section

noncomputable section

/-!
# Uniform budget for the three-gate comparison

The pool of sampled parents has size at most k^(p+2η). The multiplier
for the possible orders only depends on the fixed generation count.
The same threshold therefore covers every admissible phase p and
every admissible cycle exponent x.
-/

namespace LargeTransversals.Upper.Search.Forbid

open Filter ClockBill

variable {ξ x p : ℝ} {k M cap T g Z d lost parents J : ℕ}

/-- A phase-independent form of the replay-order estimate, with room to
shorten the horizon and retire labels earlier. -/
theorem budget_of_scale (s : PickScale ξ k J (LevelPick.orderCost (maxFixed M)))
    (xlo : 0 ≤ x) (lo : κ ξ + 3*α₀ ξ ≤ p) (hi : p ≤ a ξ - x)
    (pool : (parents:ℝ) ≤ (k:ℝ)^(p + 2*η ξ))
    (timeBound : T ≤ horizon ξ p k) (slotBound : Z ≤ limit ξ x p k)
    (time : T + g + 10 ≤ cap) (narrow : 50 * cap ≤ d)
    (long : lost + (40 + 12*M) * cap < d) :
    Budget M cap T g Z (pickBudget ξ k) d lost parents :=
  ⟨time,narrow,long,s.branch_bound xlo lo hi pool timeBound slotBound⟩

/-- The full scheduled budget, leaving the geometric constraints explicit. -/
def Funds (ξ : ℝ) (k M : ℕ) : Prop :=
  ∀ {x p : ℝ} {cap g d lost parents : ℕ}, 0 ≤ x → κ ξ + 3*α₀ ξ ≤ p → p ≤ a ξ - x →
    (parents:ℝ) ≤ (k:ℝ)^(p + 2*η ξ) →
    horizon ξ p k + g + 10 ≤ cap → 50 * cap ≤ d → lost + (40 + 12*M) * cap < d →
    Budget M cap (horizon ξ p k) g (limit ξ x p k) (pickBudget ξ k) d lost parents

theorem funds_of_scale (s : PickScale ξ k J (LevelPick.orderCost (maxFixed M))) :
    Funds ξ k M := by
  intro x p cap g d lost parents xlo lo hi pool time narrow long
  exact budget_of_scale s xlo lo hi pool le_rfl le_rfl time narrow long

theorem eventually_funds (pos : 0 < ξ) (M : ℕ) :
    ∀ᶠ k : ℕ in atTop, Funds ξ k M := by
  obtain ⟨J,_,height⟩ := PickScale.exists_height pos
  filter_upwards [PickScale.eventually_scale pos height (LevelPick.orderCost (maxFixed M))]
    with k good
  exact funds_of_scale good

end LargeTransversals.Upper.Search.Forbid

end

end

section

/-!
# Separate supports at the two ends of a conflict

The delivery cable is charged in the same way as earlier incoming cables.
In particular its exterior does not include the tested terminal.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t m z a b : V}
  {r : G.Walk s t} {T g α β x w y : ℕ} {A B : Window} {M : Mask V}
  {p : G.Walk (r.getVert α) (r.getVert β)}

namespace Head

variable {u : V} (e : Head r u)

theorem length_le : e.c.path.length ≤ e.budget := by
  rcases e.ready.source with h | ⟨i,h⟩
  · exact h.2
  · exact (Nat.le_add_left _ _).trans h.arrive

theorem pivot (port : ℕ) : e.F.OnRail port e.c.pivot := by
  rcases e.ready.source with h | ⟨i,h⟩
  · exact Or.inl ⟨_,h.1,by unfold Between;omega⟩
  · exact Or.inr ⟨i,h.ready.inRange⟩

theorem Bounded.off {e : Head r u} (b : e.Bounded M A T) {v : V} (hv : e.Off v) :
    v ∈ M.outside := hv.elim (fun h => b.last h) (b.exterior v)

theorem Bounded.charge {e : Head r u} (b : e.Bounded M A T) :
    e.c.path.length ≤ T := e.length_le.trans b.length

/-- The exact obstruction for a vertex used by this side, including
the tested terminal. -/
def Uses {w : ℕ} (H : Head r (r.getVert w)) (port : ℕ) (v : V) : Prop :=
  H.Off v ∨ ∃ i, (i = w ∨ H.F.OnRail port i) ∧ r.getVert i = v

variable {e : Head r (r.getVert w)} {q : G.Walk (r.getVert α) (r.getVert w)}
  {sites : Finset V} {c : G.Walk z z} {v : V}

theorem uses_target (seen : v ∈ e.c.path.support ∨ e.F.Owned α v) : e.Uses α v := by
  rcases seen with h | ⟨j,h,rfl⟩ | h
  · by_cases h₁ : v = r.getVert e.c.pivot
    · exact Or.inr ⟨_,Or.inr (e.pivot α),h₁.symm⟩
    by_cases h₂ : v = r.getVert w
    · exact Or.inr ⟨_,Or.inl rfl,h₂.symm⟩
    exact Or.inl (Or.inl ((e.c.mem_inside v).mpr ⟨h,h₁,h₂⟩))
  · exact Or.inr ⟨j,Or.inr h,rfl⟩
  · exact Or.inl (Or.inr h)

theorem sites_used (h : e.F.Result α A.width e.budget e.c q sites c)
    (hv : v ∈ sites) : e.Uses α v := uses_target (h.touched v hv)

theorem new_used (h : e.F.Result α A.width e.budget e.c q sites c)
    (hv : v ∈ c.support) : v ∈ q.support ∨ e.Uses α v := by
  rcases h.support v hv with h₀ | h₁ | ⟨i,hi,rfl⟩
  · exact Or.inl h₀
  · exact Or.inr (sites_used h h₁)
  · exact Or.inr (Or.inr ⟨_,Or.inr hi,rfl⟩)

theorem limit_sites (b : e.Bounded M A T)
    (h : e.F.Result α A.width e.budget e.c q sites c) :
    sites.card ≤ 6*T + 2 := by
  have hc := b.charge
  have ht := b.early
  have hs := h.small
  omega

theorem Uses.focus (h : e.Uses α v) (b : e.Bounded M A T)
    (ok : M.Valid r A B) (ha : A.endAt α) (hw : w ∈ M.incident) :
    v ∈ M.critical r ∨ ∃ i, A.contains i ∧ r.getVert i = v := by
  rcases h with h | ⟨i, rfl | h, rfl⟩
  · exact Or.inl (mem_union_left _ (b.off h))
  · exact Or.inl (mem_union_right _ (mem_image_of_mem _ hw))
  · rcases b.toBounds.onRail ok ha h with ai | pi
    · exact Or.inr ⟨_,ai,rfl⟩
    · exact Or.inl (mem_union_right _ (mem_image_of_mem _ pi))

theorem Uses.support (h : e.Uses α v) (b : e.Bounded M A T)
    (ok : M.Valid r A B) (ha : A.endAt α) (hw : w ∈ M.incident) :
    v ∈ M.outside ∨ ∃ i ∈ M.track A B, r.getVert i = v := by
  rcases h with h | ⟨i, rfl | h, rfl⟩
  · exact Or.inl (b.off h)
  · exact Or.inr ⟨_,Mask.mem_track.mpr (Or.inr (Or.inr (ok.inside hw))),rfl⟩
  · exact Or.inr ⟨_,b.toBounds.track ok ha h,rfl⟩

theorem Uses.rail (h : e.Uses α (r.getVert x)) (b : e.Bounded M A T)
    (ok : M.Valid r A B) (ha : A.endAt α) (hw : w ∈ M.incident)
    (hr : r.IsPath) (hx : x ≤ r.length) : x = w ∨ e.F.OnRail α x := by
  rcases h with h | ⟨i,h,e⟩
  · exact (ok.external _ (b.off h) (r.getVert_mem_support _)).elim
  · have le : i ≤ r.length := by
      rcases h with rfl | h
      · exact (ok.regular _ (ok.inside hw)).1
      · exact ok.track_le (b.toBounds.track ok ha h)
    rwa [← hr.getVert_injOn le hx e]

theorem Uses.off (h : e.Uses α v) (hv : v ∉ r.support) : e.Off v := by
  rcases h with h | ⟨i,_,rfl⟩
  · exact h
  · exact (hv (r.getVert_mem_support i)).elim

end Head

/-- A marker is never one of the sites of a resolution involving only
the genuine rail and its external contacts. -/
theorem Frames.not_used {H : Head r (r.getVert w)}
    (fr : Frames r A B M T g α β m p) (b : H.Bounded M A T) :
    ¬ H.Uses α m := by
  intro h
  exact fr.marker_clear (b.off (h.off fr.marker_off))

end LargeTransversals.Upper.Search.Forbid

end
