module

public import LPTLCT.Upper.Search.SubstWord
public import LPTLCT.Upper.Search.IntactBatch
public import Mathlib.Data.List.Zip

@[expose] public section

section

/-!
# Turning and opening a cut word

A change of reading direction reverses the order of the cuts and
interchanges their two incidences. The next generation may read the
same track in either direction. The formerly paired ends are specified
by their positions, independently of the numbering of the other cables.
-/

namespace LargeTransversals.Upper.Search.Splice

variable {α : Type*} {w v : Word α} {n r : ℕ}

structure Exposed (cs : List Cut) (pos : Fin r → ℕ) (base : ℕ) : Prop where
  distinct : Function.Injective pos
  ports : ∀ a u, base ≤ a → (port cs a u ↔ ∃ i, a = dLetter base i ∧ u = pos i)

def back (w : Word α) : Word α := w.reverse.map Prod.swap

@[simp] theorem back_fst (w : Word α) :
    (back w).map Prod.fst = (w.map Prod.snd).reverse := by
  rw [back,List.map_map,List.map_reverse]
  rfl

@[simp] theorem back_snd (w : Word α) :
    (back w).map Prod.snd = (w.map Prod.fst).reverse := by
  rw [back,List.map_map,List.map_reverse]
  rfl

@[simp] theorem back_back (w : Word α) : back (back w) = w := by
  simp [back, Function.comp_def]

@[simp] theorem back_append (w v : Word α) : back (w ++ v) = back v ++ back w := by
  simp only [back,List.reverse_append,List.map_append]

theorem letters_back (w : Word α) : letters (back w) = (letters w).reverse := by
  rw [letters,back_fst,back_snd,letters,List.reverse_append]

theorem letters_rotate (w : Word α) (n : ℕ) : (letters (w.rotate n)).Perm (letters w) := by
  unfold letters
  rw [List.map_rotate,List.map_rotate]
  exact (List.rotate_perm _ _).append (List.rotate_perm _ _)

private theorem zip_rot (l m : List α) (n : ℕ) (h : l.length = m.length) :
    (l.zip m).rotate n = (l.rotate n).zip (m.rotate n) :=
  List.zipWith_rotate_distrib _ _ _ _ h

theorem rails_rotate (w : Word α) (n : ℕ) :
    Rails (w.rotate n) = (Rails w).rotate n := by
  unfold Rails
  rw [List.map_rotate,List.map_rotate,zip_rot _ _ _ (by simp),
    List.rotate_rotate,List.rotate_rotate, Nat.add_comm n 1]

private theorem reverse_zip (l m : List α) (h : l.length = m.length) :
    (l.zip m).reverse = l.reverse.zip m.reverse :=
  List.reverse_zipWith h

private theorem reverse_turn (l : List α) :
    (l.rotate 1).reverse.rotate 1 = l.reverse := by
  cases l with
  | nil => simp
  | cons x xs => simp

theorem rails_back (w : Word α) :
    Rails (back w) = (back (Rails w)).rotate 1 := by
  unfold Rails
  rw [back_snd,back_fst,back,reverse_zip _ _ (by simp),List.zip_swap,
    zip_rot _ _ _ (by simp), reverse_turn]

variable [DecidableEq α]

private theorem Circuit.transfer (h : Circuit w)
    (eq : (letters v).Perm (letters w))
    (edges : ∀ e ∈ Rails w, e ∈ Rails v ∨ e.swap ∈ Rails v) : Circuit v := by
  refine ⟨fun x hx => (eq.count_eq x).trans (h.1 x (eq.mem_iff.mp hx)), ?_⟩
  rw [connected_iff]
  intro f hf x hx y hy
  have p := (rails_perm_letters v).trans (eq.trans (rails_perm_letters w).symm)
  apply (connected_iff _).mp h.2 f _ x (p.mem_iff.mp hx) y (p.mem_iff.mp hy)
  intro e he
  exact (edges e he).elim (hf e) fun hs => (hf e.swap hs).symm

theorem Circuit.rotate (h : Circuit w) (n : ℕ) : Circuit (w.rotate n) := by
  apply h.transfer (letters_rotate _ _)
  intro e he
  rw [rails_rotate]
  exact Or.inl (List.mem_rotate.mpr he)

theorem Circuit.turn (h : Circuit (w ++ v)) : Circuit (v ++ w) := by
  simpa only [List.rotate_append_length_eq] using h.rotate w.length

theorem Circuit.back (h : Circuit w) : Circuit (Splice.back w) := by
  apply h.transfer (by rw [letters_back]; exact List.reverse_perm _)
  intro e he
  rw [rails_back]
  exact Or.inr (List.mem_rotate.mpr (List.mem_map.mpr ⟨e,List.mem_reverse.mpr he,rfl⟩))

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Changes of origin and direction on the track
-/

namespace LargeTransversals.Upper.Search.Splice

variable {cs : List Cut} {n t base : ℕ} {pos : Fin t → ℕ}

/-- Mirror both incidences of a cut in a track of length n. -/
def Cut.flip (n : ℕ) (c : Cut) : Cut := ⟨n - c.hi, n - c.lo, c.snd, c.fst⟩

def mirror (n : ℕ) (cs : List Cut) : List Cut := cs.reverse.map (Cut.flip n)

@[simp] theorem mirror_length (n : ℕ) (cs : List Cut) : (mirror n cs).length = cs.length := by
  simp only [mirror,List.length_map,List.length_reverse]

@[simp] theorem cutWord_mirror (n : ℕ) (cs : List Cut) :
    cutWord (mirror n cs) = back (cutWord cs) := by
  rw [cutWord,mirror,back,cutWord,List.map_map,← List.map_reverse,List.map_map]
  rfl

theorem mem_mirror {d : Cut} : d ∈ mirror n cs ↔ ∃ c ∈ cs, d = c.flip n := by
  simp only [mirror,List.mem_map,List.mem_reverse,eq_comm]

theorem mirror_port (n : ℕ) (a u : ℕ) :
    port (mirror n cs) a u ↔ ∃ x, port cs a x ∧ u = n - x := by
  constructor
  · rintro ⟨d,hd,he⟩
    obtain ⟨c,hc,rfl⟩ := mem_mirror.mp hd
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨c.hi,⟨c,hc,Or.inr ⟨rfl,rfl⟩⟩,rfl⟩
    · exact ⟨c.lo,⟨c,hc,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
  · rintro ⟨x,⟨c,hc,he⟩,rfl⟩
    refine ⟨c.flip n,mem_mirror.mpr ⟨_,hc,rfl⟩,?_⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

theorem Layout.mirror (h : Layout n cs) : Layout n (Splice.mirror n cs) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he; apply h.nonempty; exact List.eq_nil_of_length_eq_zero (by rw [← mirror_length n cs,he]; rfl)
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_mirror.mp hc
    have hd' := h.valid d hd
    simp only [Cut.flip]
    omega
  · rw [Splice.mirror,List.pairwise_map,List.pairwise_reverse]
    exact h.ordered.imp_of_mem fun {c d} hc hd hcd => by
      have hc' := h.valid c hc
      have hd' := h.valid d hd
      simp only [Cut.flip]
      omega
  · rw [cutWord_mirror]
    exact h.circuit.back

theorem Layout.port_le (h : Layout n cs) {a u : ℕ} (hp : port cs a u) : u ≤ n := by
  obtain ⟨c,hc,he⟩ := hp
  have e := h.valid c hc
  rcases he with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

theorem Exposed.port (h : Exposed cs pos base) (i : Fin t) :
    Splice.port cs (dLetter base i) (pos i) :=
  (h.ports _ _ (Nat.le_add_right _ _)).mpr ⟨i,rfl,rfl⟩

theorem Exposed.mirror (h : Exposed cs pos base) (k : Layout n cs) :
    Exposed (Splice.mirror n cs) (fun i => n - pos i) base := by
  constructor
  · intro i j he
    apply h.distinct
    have hi := k.port_le (h.port i)
    have hj := k.port_le (h.port j)
    change n-pos i = n-pos j at he
    omega
  · intro a u ha
    rw [mirror_port]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (h.ports a x ha).mp hx
      exact ⟨i,hi,rfl⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨_,h.port i,rfl⟩

theorem port_append {xs ys : List Cut} {a u : ℕ} :
    port (xs ++ ys) a u ↔ port xs a u ∨ port ys a u := by
  simp only [port,List.mem_append]
  grind

theorem Exposed.turn {xs ys : List Cut} (h : Exposed (xs ++ ys) pos base) :
    Exposed (ys ++ xs) pos base := by
  refine ⟨h.distinct,fun a u ha => ?_⟩
  rw [port_append,or_comm,←port_append]
  exact h.ports _ _ ha

end LargeTransversals.Upper.Search.Splice

end

section

noncomputable section

/-!
# Data kept from earlier searches

All coordinates here are on the fixed, originally oriented track.
Each band records the entire initial interval of a selected parent.
The end at the root is used for the next detour and the end at the
port for the connection to the child. The interval from port to last
is available for trimming.

A step stores the label regions, fixed choices in each common interval
and the actual single-ended histories. Its conditions are local to a
pair of successive generations. In particular, a step does not require
any assumption about a circuit in a deeper generation.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- Coordinate data of an extended start. -/
structure Band where
  root : ℕ
  port : ℕ
  last : ℕ
  deriving DecidableEq, Repr

namespace Band

def lo (b : Band) : ℕ := min b.root b.last
def hi (b : Band) : ℕ := max b.root b.last
def cuts (b : Band) : Finset ℕ := {b.root,b.port,b.last}
def points (b : Band) : Finset ℕ := Icc b.lo b.hi
def span (t : Track G P σ) (b : Band) : Finset V := t.span b.lo b.hi

/-- The direction is shared by all the options at one stage. -/
def Directed (b : Band) (forward : Bool) : Prop :=
  if forward then b.root < b.port ∧ b.port ≤ b.last else b.last ≤ b.port ∧ b.port < b.root

/-- The first gap and its assigned letters, always in the original order. -/
def gap (b : Band) (forward : Bool) (a e : ℕ) : Cut :=
  if forward then ⟨b.root,b.port,a,e⟩ else ⟨b.port,b.root,e,a⟩

end Band

/-- The uniform allowance covers all cuts and exceptional vertices of a test. -/
def allowance (M : ℕ) := 100 * (M + 1)

/-- Keep this enormous finite Ramsey bound opaque to arithmetic automation. -/
opaque blockCount : {n : ℕ // Ramsey.matrixBound 6 ≤ n} := ⟨_, le_rfl⟩

/-- Number of common intervals to retain for a class. -/
def width (M : ℕ) := blockCount.val * (allowance M + 1) + allowance M

/-- A fixed list in each interval is enough for all subsequent tests. -/
def choices (M : ℕ) := allowance M + 6

/-- A class of labels. The set of outside vertices in `tail` is nonempty
only at level zero, for the original links to the cycle. -/
structure Frame (t : Track G P σ) where
  roots : Finset ℕ
  rank : ℕ → ℕ
  reserve : Finset V
  anchors : Finset Band
  tail : ℕ → Finset V
  valid : ∀ x ∈ roots, x ≤ t.p.length
  free : ∀ x ∈ roots, t.p.getVert x ∉ reserve
  distinct : Set.InjOn rank (roots : Set ℕ)

/-- A previous history uses the region of the parent up to its final stop.
The whole issuing interval is available. Its trimming never reaches the root. -/
structure Registered (t : Track G P σ) (b : Band) (area : Finset V)
    (y cap : ℕ) (W : Work (t.p.map (embed G))) : Prop where
  port : W.port = b.port
  stop : W.stop = y
  start : ∀ i ∈ W.file.start, Between b.port b.last i
  rail : ∀ i, W.file.OnRail W.port i → i ≠ b.root ∧ t.p.getVert i ∈ area
  slots : ∀ j i, Clock.InRange (W.file.book.tags j) i → i ∉ b.points
  exterior : ∀ u ∈ W.exterior, ∃ x ∈ area, x ∉ P ∧ u = .inl x
  short : W.budget + W.trim + 2 ≤ cap

theorem Registered.mono {t : Track G P σ} {b : Band} {S T : Finset V} {y cap : ℕ}
    {W : Work (t.p.map (embed G))} (h : Registered t b S y cap W) (sub : S ⊆ T) :
    Registered t b T y cap W := by
  refine ⟨h.port,h.stop,h.start,?_,h.slots,?_,h.short⟩
  · intro i hi
    exact ⟨(h.rail i hi).1, sub (h.rail i hi).2⟩
  · intro u hu
    obtain ⟨x,hx,e⟩ := h.exterior u hu
    exact ⟨x,sub hx,e⟩

/-- The fixed parent intervals of a single class, with a bounded set of
preselected alternatives per label and interval. -/
structure Step (t : Track G P σ) (D : Finset V) (M d cap : ℕ) (A B : Frame t) where
  forward : Bool
  pool : Finset ℕ
  options : Fin (width M) → ℕ → Finset ℕ
  band : ℕ → Band
  area : ℕ → Finset V
  sampled : pool ⊆ A.roots
  supplies : ∀ j y, y ∈ B.roots → options j y ⊆ pool
  number : ∀ j y, y ∈ B.roots → (options j y).card = choices M
  ordered : ∀ i j, i < j → ∀ y ∈ B.roots, ∀ z ∈ B.roots,
    ∀ p ∈ options i y, ∀ q ∈ options j z, p < q
  apart : ∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → d ≤ 2 * Nat.dist p q
  root : ∀ p ∈ pool, (band p).root = p
  aligned : ∀ p ∈ pool, (band p).Directed forward
  length : ∀ p ∈ pool, (band p).hi ≤ t.p.length
  narrow : ∀ p ∈ pool, 50 * ((band p).hi - (band p).lo) ≤ d
  short : ∀ p ∈ pool, (band p).hi - (band p).lo ≤ cap
  held : ∀ p ∈ pool, (band p).span t ⊆ area p
  links : ∀ p ∈ pool, A.tail p ⊆ area p
  away : ∀ p ∈ pool, Disjoint (area p) (A.reserve ∪ D)
  separate : ∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → Disjoint (area p) (area q)
  inheritReserve : A.reserve ⊆ B.reserve
  inheritAnchors : A.anchors ⊆ B.anchors
  enlarge : ∀ p ∈ pool, area p ⊆ B.reserve
  fixed : ∀ p ∈ pool, band p ∈ B.anchors
  terminal : ∀ y ∈ B.roots, B.tail y = ∅
  history : ∀ j y, y ∈ B.roots → ∀ p ∈ options j y,
    ∃ W, Registered t (band p) (area p \ A.tail p) y cap W

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

/-- A frame at the first search. The second order is physical order on D. -/
structure Ground (z : Arms G F X σ a) (A : Frame z.t) : Prop where
  roots : ∀ y ∈ A.roots, ∃ i : Fin a.q, z.rootPos i = y ∧
    A.rank y = z.d.tail.support.idxOf (z.links.link i).x ∧
    (z.links.link i).verts ⊆ z.P ∪ z.d.support.toFinset ∪ A.tail y

/-- A tower of actual successive classes. Its depth counts substitutions. -/
inductive Tower (z : Arms G F X σ a) (M cap : ℕ) : ℕ → Frame z.t → Prop where
  | ground {A} (h : Ground z A) : Tower z M cap 0 A
  | step {j A B} (prev : Tower z M cap j A)
      (s : Step z.t z.d.support.toFinset M z.d.length cap A B) : Tower z M cap (j+1) B

/-- Top-level input. Marks of ordinary cables are numbered from zero
through eleven, and the provisional detours from twelve onwards.
Exceptional sites include all current changes in older reservations. -/
structure Test (t : Track G P σ) (d : ℕ) (A : Frame t) {r : ℕ}
    (pos : Fin r → ℕ) (cs : List Cut) (E : Finset V) : Prop where
  arity : r = 2 ∨ r = 4 ∨ r = 6
  roots : ∀ i, pos i ∈ A.roots
  order : StrictMono (fun i => A.rank (pos i))
  layout : Splice.Layout t.p.length cs
  exposed : Exposed cs pos 12
  small : cs.length ≤ 20
  narrow : ∀ c ∈ cs, 50 * (c.hi - c.lo) ≤ d
  few : E.card ≤ 100
  cover : ∀ c ∈ cs, t.p.getVert c.lo ∈ E ∧ t.p.getVert c.hi ∈ E

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Interface of the recursive order test

The footprint of each label is fixed before any exceptional sites are
specified. It bounds the coordinates of every possible additional cut
for that label. The test returns a single actual circuit. The histories
of the current test are resolved first, leaving just the older markers.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P : Finset V} {σ r : ℕ}

def region {t : Track G P σ} (A : Frame t) (E : Finset V) := A.reserve \ E

def footprintBound (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => width M * (choices M * (3 + footprintBound M j))

/-- The small list of previously selected initial intervals, including their
bases, ports and remote ends. -/
structure Selected (t : Track G P σ) (A : Frame t) (E : Finset V)
    (coords : Finset ℕ) (selected : Finset Band) : Prop where
  sub : selected ⊆ A.anchors
  bound : ∀ b ∈ selected, b.hi ≤ t.p.length
  coordinates : ∀ b ∈ selected, b.cuts ⊆ coords
  clean : ∀ b ∈ selected, b.span t ⊆ region A E
  aligned : ∀ b ∈ selected, ∃ fw, b.Directed fw

namespace Selected
variable {t : Track G P σ} {A : Frame t} {E : Finset V}
    {coords : Finset ℕ} {selected : Finset Band}

theorem port (h : Selected t A E coords selected) {b : Band} (hb : b ∈ selected) :
    b.port ∈ b.points := by
  obtain ⟨fw,hf⟩ := h.aligned b hb
  rw [Band.points,mem_Icc,Band.lo,Band.hi]
  cases fw <;> simp [Band.Directed] at hf <;> omega

theorem covers (h : Selected t A E coords selected) {b : Band} (hb : b ∈ selected)
    {i : ℕ} (hi : Between b.root b.port i) : t.p.getVert i ∈ region A E := by
  have hp := mem_Icc.mp (h.port hb)
  unfold Between at hi
  apply h.clean b hb
  apply t.mem_span.mpr
  refine ⟨i,?_,?_,rfl⟩ <;> unfold Band.lo Band.hi at * <;> omega

end Selected

/-- What must still hold after the current test has resolved its cables.
No soundness is demanded at the cut endpoints themselves. -/
structure After (t : Track G P σ) (A : Frame t) (E : Finset V) (selected : Finset Band)
    {u v : V ⊕ ℕ} (p : (Over G).Walk u u) (q : (Over G).Walk v v) (spent : ℕ) : Prop where
  cycle : q.IsCycle
  left : s(.inl t.x,.inr 0) ∈ q.edges
  right : s(.inl t.y,.inr 0) ∈ q.edges
  markers : ∀ m, .inr m ∈ q.support → m = 0 ∨ 12 < m ∧ .inr m ∈ p.support
  retained : ∀ m, 12 < m → ∀ e ∈ p.edges, .inr m ∈ e → e ∈ q.edges
  sound : ∀ i ≤ t.p.length, t.p.getVert i ∈ region A E →
    Sound (t.p.map (embed G)) p i → Sound (t.p.map (embed G)) q i
  keep : ∀ b ∈ selected, ∀ i, b.lo ≤ i → i < b.hi →
    Splice.railEdge t i ∈ p.edges → Splice.railEdge t i ∈ q.edges
  clear : ∀ x ∈ region A E, x ∉ P → .inl x ∈ q.support → .inl x ∈ p.support
  cost : p.length ≤ q.length + spent

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

/-- The actual circuit, with ordinary temporary markers from 1 through 12.
The other markers belong to earlier generations. -/
structure Trial (z : Arms G F X σ a) (M cap : ℕ) (A : Frame z.t)
    (pos : Fin r → ℕ) (cs : List Cut) (E : Finset V) (coords : Finset ℕ)
    (selected : Finset Band) {u : V ⊕ ℕ} (p : (Over G).Walk u u) : Prop where
  sites : Selected z.t A E coords selected
  few : selected.card ≤ 6*M
  cycle : p.IsCycle
  left : s(.inl z.t.x,.inr 0) ∈ p.edges
  right : s(.inl z.t.y,.inr 0) ∈ p.edges
  current : ∀ a < 12, ∀ x, port cs a x → s(.inl (z.t.p.getVert x),.inr (a+1)) ∈ p.edges
  markers : ∀ a < 12, .inr (a+1) ∈ p.support → ∃ x, port cs a x
  outside : ∀ x, x ∉ z.P → .inl x ∈ p.support →
    x ∈ z.d.support ∨ (∃ i, x ∈ A.tail (pos i)) ∨ x ∈ region A E
  rails : ∀ i < z.t.p.length, keep cs i →
    (∀ b ∈ selected, ¬ Cross b.root b.port i) → Splice.railEdge z.t i ∈ p.edges
  sound : ∀ i ≤ z.t.p.length, (∀ c ∈ cs, i ≠ c.lo ∧ i ≠ c.hi) →
    (∀ b ∈ selected, i ≠ b.root ∧ i ≠ b.port) →
    Sound (z.t.p.map (embed G)) p i
  gain : z.t.p.length + 2 + z.d.length ≤
    p.length + (z.hi-z.lo) + loss cs + 6*M*cap
  exclude : ∀ {v : V ⊕ ℕ} {q : (Over G).Walk v v} {spent : ℕ},
    (z.hi-z.lo) + loss cs + 12*M*cap + spent + σ < z.d.length →
    After z.t A E selected p q spent → False

/-- One finite family of possible sites works for every subsequent test
on the same class. The exceptional set is specified only after that family. -/
def Realization (z : Arms G F X σ a) (M cap j : ℕ) (A : Frame z.t) : Prop :=
  ∃ T : ℕ → Finset ℕ,
    (∀ x ∈ A.roots, (T x).card ≤ footprintBound M j) ∧
    ∀ {r : ℕ} {pos : Fin r → ℕ} {cs : List Cut} {E : Finset V},
      Test z.t z.d.length A pos cs E →
      ∃ (selected : Finset Band) (u : V ⊕ ℕ) (p : (Over G).Walk u u),
        Trial z M cap A pos cs E (univ.biUnion fun i => T (pos i)) selected p

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# The initial class and restriction to a surviving subclass

The original links determine the order on the short arc. Restricting a
class only shrinks the set of current labels, keeping all older options
and the protected territory intact.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ M d cap j : ℕ}
    {t : Track G P σ} {A B : Frame t}

def Frame.restrict (A : Frame t) (S : Finset ℕ) (sub : S ⊆ A.roots) : Frame t where
  roots := S
  rank := A.rank
  reserve := A.reserve
  anchors := A.anchors
  tail := A.tail
  valid x hx := A.valid x (sub hx)
  free x hx := A.free x (sub hx)
  distinct := A.distinct.mono (show (S : Set ℕ) ⊆ (A.roots : Set ℕ) from sub)

def Step.restrict (s : Step t D M d cap A B) (S : Finset ℕ) (sub : S ⊆ B.roots) :
    Step t D M d cap A (B.restrict S sub) where
  forward := s.forward
  pool := s.pool
  options := s.options
  band := s.band
  area := s.area
  sampled := s.sampled
  supplies i y hy := s.supplies i y (sub hy)
  number i y hy := s.number i y (sub hy)
  ordered i l il y hy z hz := s.ordered i l il y (sub hy) z (sub hz)
  apart := s.apart
  root := s.root
  aligned := s.aligned
  length := s.length
  narrow := s.narrow
  short := s.short
  held := s.held
  links := s.links
  away := s.away
  separate := s.separate
  inheritReserve := s.inheritReserve
  inheritAnchors := s.inheritAnchors
  enlarge := s.enlarge
  fixed := s.fixed
  terminal y hy := s.terminal y (sub hy)
  history i y hy := s.history i y (sub hy)

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

namespace Frame

variable (z : Arms G F X σ a)

theorem root_injective : Function.Injective z.rootPos := by
  intro i j e
  apply z.links.y_injective
  exact (z.root_eq i).symm.trans ((congrArg z.t.p.getVert e).trans (z.root_eq j))

def onLink (f : Fin a.q → ℕ) (x : ℕ) :=
  if h : ∃ i, z.rootPos i = x then f h.choose else 0

def offLink (x : ℕ) : Finset V :=
  if h : ∃ i, z.rootPos i = x then (z.links.link h.choose).verts \ (z.P ∪ z.d.support.toFinset)
  else ∅

@[simp] theorem onLink_apply (f : Fin a.q → ℕ) (i : Fin a.q) :
    onLink z f (z.rootPos i) = f i := by
  have h : ∃ j, z.rootPos j = z.rootPos i := ⟨i,rfl⟩
  rw [onLink,dite_eq_left h,root_injective z h.choose_spec]

@[simp] theorem offLink_apply (i : Fin a.q) :
    offLink z (z.rootPos i) = (z.links.link i).verts \ (z.P ∪ z.d.support.toFinset) := by
  have h : ∃ j, z.rootPos j = z.rootPos i := ⟨i,rfl⟩
  rw [offLink,dite_eq_left h,root_injective z h.choose_spec]

def arcIndex (i : Fin a.q) := z.d.tail.support.idxOf (z.links.link i).x

theorem arc_injective : Function.Injective (arcIndex z) := by
  have point (i : Fin a.q) : z.d.tail.getVert (arcIndex z i) = (z.links.link i).x := by
    apply z.d.tail.getVert_support_idxOf
    exact List.mem_toFinset.mp (z.piece_subset.trans (cycle_open z.cycle).ge (z.locate i))
  intro i j e
  apply z.links.x_injective
  exact (point i).symm.trans ((congrArg z.d.tail.getVert e).trans (point j))

def initial : Frame z.t where
  roots := univ.image z.rootPos
  rank := onLink z (arcIndex z)
  reserve := ∅
  anchors := ∅
  tail := offLink z
  valid := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (z.root_bound i).le
  free _ _ := notMem_empty _
  distinct := by
    intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    rw [onLink_apply,onLink_apply] at e
    exact congrArg _ (arc_injective z e)

@[simp] theorem initial_roots : (initial z).roots = univ.image z.rootPos := rfl

@[simp] theorem initial_rank (i : Fin a.q) :
    (initial z).rank (z.rootPos i) = z.d.tail.support.idxOf (z.links.link i).x :=
  onLink_apply _ _ _

@[simp] theorem initial_tail (i : Fin a.q) :
    (initial z).tail (z.rootPos i) = (z.links.link i).verts \ (z.P ∪ z.d.support.toFinset) :=
  offLink_apply _ _

theorem initial_ground : Ground z (initial z) := by
  constructor
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  refine ⟨i,rfl,initial_rank z i,?_⟩
  rw [initial_tail]
  intro x hx
  by_cases hz : x ∈ z.P ∪ z.d.support.toFinset
  · exact mem_union_left _ hz
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hz⟩)

end Frame

theorem Tower.initial (z : Arms G F X σ a) (M cap : ℕ) :
    Tower z M cap 0 (Frame.initial z) := .ground (Frame.initial_ground z)

variable {z : Arms G F X σ a}

theorem Tower.restrict {A : Frame z.t} (h : Tower z M cap j A)
    (S : Finset ℕ) (sub : S ⊆ A.roots) : Tower z M cap j (A.restrict S sub) := by
  cases h with
  | ground g => exact .ground ⟨fun y hy => g.roots y (sub hy)⟩
  | step pre s => exact .step pre (s.restrict S sub)

/-- A class ready to answer all order tests at its given depth. -/
structure Ancestors (z : Arms G F X σ a) (M cap j : ℕ) where
  frame : Frame z.t
  tower : Tower z M cap j frame
  depth : j ≤ M

namespace Ancestors

def initial (z : Arms G F X σ a) (M cap : ℕ) : Ancestors z M cap 0 :=
  ⟨Frame.initial z,Tower.initial z M cap,Nat.zero_le M⟩

def restrict (C : Ancestors z M cap j) (S : Finset ℕ) (sub : S ⊆ C.frame.roots) :
    Ancestors z M cap j := ⟨_, C.tower.restrict S sub,C.depth⟩

def extend (C : Ancestors z M cap j) (next : Frame z.t)
    (s : Step z.t z.d.support.toFinset M z.d.length cap C.frame next) (hj : j < M) :
    Ancestors z M cap (j+1) := ⟨next,.step C.tower s,hj⟩

end Ancestors

end LargeTransversals.Upper.Search.Inherit

end

end

section

/-!
# Counting and locating incidences of a cut word

Before a provisional pair is opened, a letter has two different
rail positions. Afterwards a newly exposed letter has just one.
These facts use the strict separation of the cuts.
-/

namespace LargeTransversals.Upper.Search.Splice

variable {cs : List Cut} {n a u x : ℕ}

structure Geometry (n : ℕ) (cs : List Cut) : Prop where
  valid : ∀ c ∈ cs, c.lo < c.hi ∧ c.hi ≤ n
  ordered : cs.Pairwise (fun c d => c.hi < d.lo)

theorem Layout.geometry (h : Layout n cs) : Geometry n cs := ⟨h.valid,h.ordered⟩

def incidences (cs : List Cut) := cs.flatMap (fun c => [(c.fst,c.lo),(c.snd,c.hi)])

theorem mem_incidences : (a,u) ∈ incidences cs ↔ port cs a u := by
  simp only [incidences,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq,port]

theorem letters_incidences (cs : List Cut) :
    ((incidences cs).map Prod.fst).Perm (letters (cutWord cs)) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    simp only [incidences,List.flatMap_cons,List.map_cons,
      List.cons_append,List.nil_append,letters,cutWord,Cut.word] at ih ⊢
    exact .cons _ ((List.Perm.cons c.snd ih).trans List.perm_middle.symm)

theorem port_mem (h : port cs a u) : a ∈ letters (cutWord cs) :=
  (letters_incidences cs).mem_iff.mp (List.mem_map.mpr ⟨_,mem_incidences.mpr h,rfl⟩)

theorem exists_port_iff : (∃ u, port cs a u) ↔ a ∈ letters (cutWord cs) := by
  refine ⟨fun ⟨_,h⟩ => port_mem h, ?_⟩
  intro h
  obtain ⟨⟨a,u⟩,hu,e⟩ := List.mem_map.mp ((letters_incidences cs).mem_iff.mpr h)
  exact ⟨u, e ▸ mem_incidences.mp hu⟩

theorem Geometry.inc_strict (h : Geometry n cs) :
    (incidences cs).Pairwise (fun p q => p.2 < q.2) := by
  rw [incidences,List.pairwise_flatMap]
  constructor
  · intro c hc
    simp [List.pairwise_cons,(h.valid c hc).1]
  · apply h.ordered.imp_of_mem
    intro c d hc hd hcd p hp q hq
    have hc' := (h.valid c hc).1
    have hd' := (h.valid d hd).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> dsimp <;> omega

theorem Geometry.port_unique (h : Geometry n cs) (ha : port cs a u) (hb : port cs x u) :
    a = x := by
  have strict := h.inc_strict
  have ha' := mem_incidences.mpr ha
  have hb' := mem_incidences.mpr hb
  by_contra ne
  have clash : (a,u) ≠ (x,u) := fun e => ne (congrArg Prod.fst e)
  rcases List.pairwise_iff_get.mp strict with strict'
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha'
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb'
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (lt_irrefl u) (by simpa only [hi,hj] using strict' i j hlt)
  · exact clash (hi.symm.trans hj)
  · exact (lt_irrefl u) (by simpa only [hi,hj] using strict' j i hgt)

/-- The coordinates at which a given cable occurs, in increasing order. -/
def pins (cs : List Cut) (a : ℕ) :=
  ((incidences cs).filter (fun p => p.1 == a)).map Prod.snd

theorem mem_pins : u ∈ pins cs a ↔ port cs a u := by
  unfold pins
  constructor
  · intro h
    obtain ⟨⟨b,v⟩,hv,hx⟩ := List.mem_map.mp h
    have ⟨inc,e⟩ := List.mem_filter.mp hv
    have eb : b = a := eq_of_beq e
    change v = u at hx
    subst b v
    exact mem_incidences.mp inc
  · intro h
    exact List.mem_map.mpr ⟨(a,u),List.mem_filter.mpr
      ⟨mem_incidences.mpr h,beq_self_eq_true _⟩,rfl⟩

theorem pins_length (cs : List Cut) (a : ℕ) :
    (pins cs a).length = (letters (cutWord cs)).count a := by
  rw [← (letters_incidences cs).count_eq, List.count_eq_countP,
    List.countP_eq_length_filter,List.filter_map,pins,List.length_map,List.length_map]
  rfl

theorem Geometry.pins_strict (h : Geometry n cs) :
    (pins cs a).Pairwise (· < ·) := by
  rw [pins,List.pairwise_map]
  exact h.inc_strict.filter _

theorem Geometry.one (h : Geometry n cs) (hp : ∀ v, port cs a v ↔ v = u) :
    (letters (cutWord cs)).count a = 1 := by
  have sub : ∀ x ∈ pins cs a, u = x :=
    fun x hx => ((hp x).mp (mem_pins.mp hx)).symm
  have hu : u ∈ pins cs a := mem_pins.mpr ((hp u).mpr rfl)
  have nodup : (pins cs a).Nodup := h.pins_strict.imp fun hv => ne_of_lt hv
  rw [← pins_length,← List.count_eq_length.mpr sub,List.count_eq_one_of_mem nodup hu]

theorem Layout.pair (h : Layout n cs) (ha : a ∈ letters (cutWord cs)) :
    ∃ u v, u < v ∧ ∀ x, port cs a x ↔ x = u ∨ x = v := by
  have len := (pins_length cs a).trans (h.circuit.1 a ha)
  have less := h.geometry.pins_strict (a := a)
  generalize hp : pins cs a = l at len less
  match l with
  | [] => simp at len
  | [_] => simp at len
  | [u,v] =>
    refine ⟨u,v,by simpa using less,?_⟩
    intro x
    rw [← mem_pins,hp]
    simp
  | _::_::_::_ => simp at len

end LargeTransversals.Upper.Search.Splice

end

section

noncomputable section

/-!
# Opening the detour pairs for one substitution

The old ordinary letters stay fixed. A detour end gets a name determined
by its position in the ordered list of exposed roots. No choice of an
orientation on the current rail enters into that assignment.
-/

namespace LargeTransversals.Upper.Search.Inherit

open Splice

variable {n r base : ℕ} {cs : List Cut} {pos : Fin r → ℕ}

def supply (base : ℕ) (i : Fin r) := base + i.val

def close (r base a : ℕ) :=
  if a < base then a else base + ((a - base + 1) / 2 % (r/2))

def opening (pos : Fin r → ℕ) (base a u : ℕ) :=
  if a < base then a else if h : ∃ i, pos i = u then supply base h.choose else a

def unpair (pos : Fin r → ℕ) (base : ℕ) (c : Cut) : Cut :=
  ⟨c.lo,c.hi,opening pos base c.fst c.lo, opening pos base c.snd c.hi⟩

@[simp] theorem supply_bound (base : ℕ) (i : Fin r) :
    base ≤ supply base i := Nat.le_add_right _ _

theorem supply_lt (base : ℕ) (i : Fin r) :
    supply base i < base + r := Nat.add_lt_add_left i.isLt _

theorem supply_inj (base r : ℕ) : Function.Injective (supply (r:=r) base) := by
  exact fun _ _ e => Fin.ext (Nat.add_left_cancel e)

@[simp] theorem d_bound (base : ℕ) (i : Fin r) : base ≤ dLetter base i := Nat.le_add_right _ _

@[simp] theorem close_supply (base : ℕ) (i : Fin r) :
    close r base (supply base i) = dLetter base i := by
  unfold close
  rw [ite_eq_right (not_lt.mpr (supply_bound base i))]
  simp [dLetter,supply]

theorem opening_at (h : Function.Injective pos) (i : Fin r) :
    opening pos base (dLetter base i) (pos i) = supply base i := by
  have ex : ∃ j, pos j = pos i := ⟨i,rfl⟩
  rw [opening,ite_eq_right (not_lt.mpr (d_bound base i)),dite_eq_left ex]
  exact congrArg _ (h ex.choose_spec)

theorem opening_prop (hp : Exposed cs pos base) {a u : ℕ} (h : port cs a u) :
    (a < base ∧ opening pos base a u = a) ∨
      ∃ i, a = dLetter base i ∧ u = pos i ∧ opening pos base a u = supply base i := by
  by_cases lt : a < base
  · exact Or.inl ⟨lt,ite_eq_left lt⟩
  obtain ⟨i,rfl,rfl⟩ := (hp.ports a u (le_of_not_gt lt)).mp h
  exact Or.inr ⟨_,rfl,rfl,opening_at hp.distinct i⟩

theorem close_opening (hp : Exposed cs pos base) {a u : ℕ} (h : port cs a u) :
    close r base (opening pos base a u) = a := by
  rcases opening_prop hp h with ⟨lt,e⟩ | ⟨i,rfl,rfl,e⟩
  · rw [e,close,ite_eq_left lt]
  · rw [e,close_supply]

theorem port_opening (hp : Exposed cs pos base) {a u : ℕ} :
    port (cs.map (unpair pos base)) a u ↔
      (a < base ∧ port cs a u) ∨ ∃ i, a = supply base i ∧ u = pos i := by
  have map_port (b x : ℕ) (h : port cs b x) :
      port (cs.map (unpair pos base)) (opening pos base b x) x := by
    obtain ⟨c,hc,he⟩ := h
    refine ⟨_,List.mem_map_of_mem hc,?_⟩
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  constructor
  · intro h
    have e : ∃ b, port cs b u ∧ a = opening pos base b u := by
      obtain ⟨c,hc,he⟩ := h
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨d.fst,⟨_,hd,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
      · exact ⟨d.snd,⟨_,hd,Or.inr ⟨rfl,rfl⟩⟩,rfl⟩
    obtain ⟨b,hb,rfl⟩ := e
    rcases opening_prop hp hb with ⟨lt,e⟩ | ⟨i,_,he,e⟩
    · exact Or.inl (e.symm ▸ ⟨lt,hb⟩)
    · exact Or.inr ⟨i,e,he⟩
  · rintro (⟨lt,h⟩ | ⟨i,rfl,rfl⟩)
    · simpa only [opening,ite_eq_left lt] using map_port _ _ h
    · rw [← opening_at hp.distinct i]
      exact map_port _ _ (hp.port i)

theorem port_open_supply (hp : Exposed cs pos base) (i : Fin r) (u : ℕ) :
    port (cs.map (unpair pos base)) (supply base i) u ↔ u = pos i := by
  rw [port_opening hp]
  refine ⟨?_, fun h => Or.inr ⟨i,rfl,h⟩⟩
  rintro (⟨lt,_⟩ | ⟨j,e,h⟩)
  · exact (not_lt.mpr (supply_bound base i) lt).elim
  · rwa [supply_inj base r e]

theorem unpair_geometry (h : Geometry n cs) (pos : Fin r → ℕ) (base : ℕ) :
    Geometry n (cs.map (unpair pos base)) := by
  constructor
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact h.valid d hd
  · rw [List.pairwise_map]
    exact h.ordered

theorem close_unpair (hp : Exposed cs pos base) :
    (cutWord (cs.map (unpair pos base))).map (Prod.map (close r base) (close r base))
      = cutWord cs := by
  unfold cutWord
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  exact Prod.ext
    (close_opening hp (show port cs c.fst c.lo from ⟨_,hc,Or.inl ⟨rfl,rfl⟩⟩))
    (close_opening hp (show port cs c.snd c.hi from ⟨_,hc,Or.inr ⟨rfl,rfl⟩⟩))

theorem letters_open (hp : Exposed cs pos base) {a : ℕ}
    (h : a ∈ letters (cutWord (cs.map (unpair pos base)))) :
    a < base ∨ a ∈ Set.range (supply (r:=r) base) := by
  obtain ⟨x,hx⟩ := exists_port_iff.mpr h
  rcases (port_opening hp).mp hx with ⟨lt,_⟩ | ⟨i,e,_⟩
  · exact Or.inl lt
  · exact Or.inr ⟨i,e.symm⟩

theorem fresh_detour (hp : Exposed cs pos base) (i : Fin r) :
    dLetter (base+r) i ∉ letters (cutWord (cs.map (unpair pos base))) := by
  intro h
  have ge := d_bound (base+r) i
  rcases letters_open hp h with lt | ⟨j,e⟩
  · omega
  · have hj := supply_lt base j
    omega

theorem open_word (hl : Splice.Layout n cs) (hp : Exposed cs pos base) :
    Subst.OpenWord (cutWord (cs.map (unpair pos base))) (supply (r:=r) base) := by
  refine ⟨supply_inj _ _,fun i =>
    (unpair_geometry hl.geometry pos base).one (port_open_supply hp i),
    close r base,?_,?_⟩
  · rw [close_unpair hp]
    exact hl.circuit
  · intro a ha b hb eq ne
    rcases letters_open hp ha with lt | hex
    · rw [close,ite_eq_left lt] at eq
      rcases letters_open hp hb with lb | ⟨j,rfl⟩
      · simp only [close,ite_eq_left lb] at eq
        exact (ne eq).elim
      · rw [close_supply] at eq
        exact (not_lt.mpr (d_bound base j) (eq ▸ lt)).elim
    · exact hex

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Selecting candidate blocks away from the existing cuts

At a single generation the parent regions are disjoint. Hence a bounded
set of exceptions excludes at most as many potential parents. This is a
bound on the number of owners, not on the number of their stored tags.
-/

namespace LargeTransversals.Upper.Search.Inherit

open Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ r M d cap n : ℕ}
variable {t : Track G P σ} {A B : Frame t} {E : Finset V}

namespace Band

variable {b : Band} {fw : Bool}

theorem bounds (b : Band) : b.lo ≤ b.root ∧ b.root ≤ b.hi :=
  ⟨min_le_left _ _,le_max_left _ _⟩

theorem Directed.cuts (hb : b.Directed fw) : b.cuts ⊆ b.points := by
  intro x hx
  simp only [Band.cuts,mem_insert,mem_singleton] at hx
  rw [points,mem_Icc,lo,hi]
  cases fw <;> simp [Directed] at hb <;> omega

theorem Directed.gap (hb : b.Directed fw) (a e : ℕ) :
    let c := b.gap fw a e
    b.lo ≤ c.lo ∧ c.lo < c.hi ∧ c.hi ≤ b.hi := by
  cases fw <;> simp [Directed,Band.gap,lo,hi] at hb ⊢ <;> omega

theorem Directed.no_trim (hb : b.Directed fw) {x i : ℕ}
    (hx : Between b.port b.last x) (h : Cross b.port x i) :
    ¬ Cross b.root b.port i := by
  cases fw <;> simp [Directed] at hb <;> unfold Between at hx <;> unfold Cross at * <;> omega

theorem gap_ends (b : Band) (fw : Bool) (a e : ℕ) :
    let c := b.gap fw a e
    (c.lo = b.root ∧ c.hi = b.port) ∨ (c.lo = b.port ∧ c.hi = b.root) := by
  cases fw <;> simp [gap]

theorem endpoints {a e x u : ℕ} :
    let c := b.gap fw a e
    ((x = c.fst ∧ u = c.lo) ∨ (x = c.snd ∧ u = c.hi)) ↔
      (x = a ∧ u = b.root) ∨ (x = e ∧ u = b.port) := by
  cases fw <;> simp [gap,or_comm]

end Band

namespace Step

variable (S : Step t D M d cap A B)

theorem in_area {p x : ℕ} (hp : p ∈ S.pool) (hx : x ∈ (S.band p).points) :
    t.p.getVert x ∈ S.area p := by
  apply S.held p hp
  exact t.mem_span.mpr ⟨x,(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,rfl⟩

theorem root_held {p : ℕ} (hp : p ∈ S.pool) : t.p.getVert p ∈ S.area p := by
  apply S.in_area hp
  have h := (S.band p).bounds
  rw [S.root p hp] at h
  exact mem_Icc.mpr h

theorem disjoint {p q : ℕ} (hp : p ∈ S.pool) (hq : q ∈ S.pool) (lt : p < q) :
    (S.band p).hi < (S.band q).lo := by
  have a := S.apart p hp q hq lt.ne
  rw [Nat.dist_eq_sub_of_le lt.le] at a
  have b := (S.band p).bounds
  have c := (S.band q).bounds
  rw [S.root p hp] at b
  rw [S.root q hq] at c
  have e := S.narrow p hp
  have f := S.narrow q hq
  omega

def forbidden (E : Finset V) := S.pool.filter fun p => ¬ Disjoint (S.area p) E

theorem forbidden_bound (E : Finset V) : (S.forbidden E).card ≤ E.card := by
  have hit (p : ℕ) (hp : p ∈ S.forbidden E) : ∃ v, v ∈ S.area p ∧ v ∈ E :=
    not_disjoint_iff.mp (mem_filter.mp hp).2
  choose f hf using hit
  rw [← card_attach]
  apply card_le_card_of_injOn (fun p => f p.1 p.2)
  · exact fun p _ => (hf p.1 p.2).2
  · intro p _ q _ he
    apply Subtype.ext
    by_contra hne
    have sep := S.separate _ (mem_filter.mp p.2).1 _ (mem_filter.mp q.2).1 hne
    change f p.1 p.2 = f q.1 q.2 at he
    exact disjoint_left.mp sep (hf p.1 p.2).1 (he.symm ▸ (hf q.1 q.2).1)

def slot (pos : Fin r → ℕ) (roots : ∀ i, pos i ∈ B.roots) :
    Subst.Slots {p // p ∈ S.pool} r (width M) d where
  root p := p.val
  lo p := (S.band p.val).lo
  hi p := (S.band p.val).hi
  hull p := by
    have h := (S.band p.val).bounds
    rw [S.root p p.property] at h
    exact h
  short p := S.narrow p.val p.property
  apart p q h := S.apart p p.property q q.property (fun e => h (Subtype.ext e))
  options j a := (S.options j (pos a)).attach.image
    (fun u => ⟨u.val,S.supplies j _ (roots a) u.property⟩)
  ordered := by
    intro i j hij a b p q hp hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hq
    exact S.ordered i j hij _ (roots a) _ (roots b) _ p.property _ q.property

variable {pos : Fin r → ℕ} {roots : ∀ i, pos i ∈ B.roots}

theorem slot_card (j : Fin (width M)) (a : Fin r) :
    ((S.slot pos roots).options j a).card = choices M := by
  change ((S.options j (pos a)).attach.image
    (fun u => (⟨u.val,S.supplies j _ (roots a) u.property⟩ : {p // p ∈ S.pool}))).card = _
  rw [card_image_of_injective _ (by
    intro x y he
    exact Subtype.ext (congrArg (fun p : {p // p ∈ S.pool} => p.val) he)),card_attach]
  exact S.number j _ (roots a)

theorem slot_mem {j : Fin (width M)} {a : Fin r} {p : {p // p ∈ S.pool}}
    (hp : p ∈ (S.slot pos roots).options j a) : p.val ∈ S.options j (pos a) := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact q.property

def erased (E : Finset V) :=
  S.pool.attach.filter fun p => ¬ Disjoint (S.area p.1) E

theorem erased_bound (E : Finset V) : (S.erased E).card ≤ E.card := by
  apply le_trans _ (S.forbidden_bound E)
  apply card_le_card_of_injOn Subtype.val
  · intro p hp
    exact mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩
  · exact Subtype.val_injective.injOn

theorem avoids {p : {p // p ∈ S.pool}} (hp : p ∉ S.erased E) :
    Disjoint (S.area p.val) E := by
  by_contra bad
  exact hp (mem_filter.mpr ⟨mem_attach _ _,bad⟩)

theorem candidates {cs : List Cut} (hd : 0 < d) (hr : 0 < r) (six : r ≤ 6)
    (few : E.card ≤ allowance M) (count : cs.length ≤ allowance M)
    (geo : Geometry n cs) (short : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d) :
    Nonempty ((S.slot pos roots).Selected (S.erased E) cs Cut.lo Cut.hi blockCount.val) := by
  refine Subst.screening _ _ _ _ _ (B:=allowance M) hd hr le_rfl ?_
    ((S.erased_bound _).trans few) count ?_ ?_
  · intro j a
    rw [S.slot_card]
    exact Nat.add_le_add_left six _
  · exact geo.ordered.imp fun h => le_of_lt h
  · exact fun c hc => ⟨(geo.valid c hc).1.le,short c hc⟩

end Step

end LargeTransversals.Upper.Search.Inherit

end

end

section

noncomputable section

/-!
# Immediate parents in tests with one or two current connections

The immediate parents do not have to lie in a common interval. The
order table prescribes their individual cuts. A supply contains genuine
histories for these choices. The older ancestors are still handled by
the class on which the supply was built.
-/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset Restore

variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} {P D : Finset V} {σ cap r : ℕ}
variable {t : Track G P σ} {A : Frame t}

/-- A reservoir of immediate parents, indexed by original coordinates.
Older roots and their retained supports are those of the frame A. -/
structure Supply (t : Track G P σ) (A : Frame t) (D : Finset V) (cap : ℕ) where
  pool : Finset ℕ
  band : ℕ → Band
  area : ℕ → Finset V
  parents : ℕ → Finset ℕ
  sampled : pool ⊆ A.roots
  options : ∀ y, parents y ⊆ pool
  root : ∀ p ∈ pool, (band p).root = p
  aligned : ∀ p ∈ pool, ∃ f, (band p).Directed f
  length : ∀ p ∈ pool, (band p).hi ≤ t.p.length
  held : ∀ p ∈ pool, (band p).span t ⊆ area p
  links : ∀ p ∈ pool, A.tail p ⊆ area p
  away : ∀ p ∈ pool, Disjoint (area p) (D ∪ A.reserve)
  separate : ∀ p ∈ pool, ∀ q ∈ pool, p ≠ q → Disjoint (area p) (area q)
  free : ∀ y p, p ∈ parents y → t.p.getVert y ∉ A.reserve ∧
    ∀ q ∈ pool, t.p.getVert y ∉ area q
  history : ∀ y p, p ∈ parents y →
    ∃ W, Registered t (band p) (area p \ A.tail p) y cap W

namespace Supply

variable (S : Supply t A D cap)

theorem offTails {p y : ℕ} (h : p ∈ S.parents y) :
    ∃ W, Registered t (S.band p) (S.area p) y cap W ∧
      ∀ q ∈ S.pool, ∀ v ∈ A.tail q, Sum.inl v ∉ W.exterior := by
  obtain ⟨W,hW⟩ := S.history y p h
  refine ⟨W,hW.mono sdiff_subset,?_⟩
  intro q hq v hv hm
  obtain ⟨x,hx,_,hxv⟩ := hW.exterior _ hm
  obtain rfl := Sum.inl.inj hxv
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  by_cases e : p = q
  · exact h2 (e.symm ▸ hv)
  · exact disjoint_left.mp (S.separate p (S.options y h) q hq e) h1 (S.links _ hq hv)

end Supply

/-- Names of an immediate parent cable. Its marker is letter + 1. -/
structure Gate where
  letter : ℕ
  parent : ℕ
  gate : ℕ
  deriving DecidableEq, Repr

/-- Neither endpoint of a different cut lies in this parent's territory.
A whole older slot may have disappeared. -/
structure GateUse (S : Supply t A D cap) (cs : List Cut) (g : Gate) : Prop where
  large : 6 ≤ g.letter
  small : g.letter < 12
  valid : g.parent ∈ S.parents g.gate
  stop : port cs g.letter g.gate
  start : port cs g.letter (S.band g.parent).port
  own : ∃ c ∈ cs, c.lo = min g.parent (S.band g.parent).port ∧
    c.hi = max g.parent (S.band g.parent).port ∧
    ∀ d ∈ cs, d ≠ c → t.p.getVert d.lo ∉ S.area g.parent ∧
      t.p.getVert d.hi ∉ S.area g.parent

/-- The selected gates account exactly for the parent letters. -/
structure GateList (S : Supply t A D cap) (pos : Fin r → ℕ) (cs : List Cut)
    (uses : List Gate) : Prop where
  each : ∀ g ∈ uses, GateUse S cs g
  pairs : uses.Pairwise (fun g f => g.letter ≠ f.letter ∧ g.parent ≠ f.parent)
  complete : ∀ a, 6 ≤ a → a < 12 → ∀ x, port cs a x → ∃ g ∈ uses, a = g.letter
  prior : ∀ i, pos i ∈ S.pool

def shield (S : Supply t A D cap) (E : Finset V) (uses : List Gate) : Finset V :=
  region A E ∪ uses.toFinset.biUnion (fun g => S.area g.parent)

/-- After the new connection(s), before the immediate parent cables.
Any current or old label may have lost entire ordinary ranges. -/
structure Checkpoint (S : Supply t A D cap) (E : Finset V)
    (selected : Finset Band) (uses : List Gate)
    {u v : V ⊕ ℕ} (p : (Over G).Walk u u) (q : (Over G).Walk v v) (spent : ℕ) : Prop where
  cycle : q.IsCycle
  left : s(.inl t.x,.inr 0) ∈ q.edges
  right : s(.inl t.y,.inr 0) ∈ q.edges
  markers : ∀ m, .inr m ∈ q.support → m = 0 ∨ 6 < m ∧ .inr m ∈ p.support
  retained : ∀ m, 6 < m → ∀ e ∈ p.edges, .inr m ∈ e → e ∈ q.edges
  sound : ∀ i ≤ t.p.length, t.p.getVert i ∈ shield S E uses →
    Sound (t.p.map (embed G)) p i → Sound (t.p.map (embed G)) q i
  keep : ∀ b ∈ selected, ∀ i, b.lo ≤ i → i < b.hi →
    Splice.railEdge t i ∈ p.edges → Splice.railEdge t i ∈ q.edges
  held : ∀ g ∈ uses, ∀ i, (S.band g.parent).lo ≤ i → i < (S.band g.parent).hi →
    Splice.railEdge t i ∈ p.edges → Splice.railEdge t i ∈ q.edges
  clear : ∀ x ∈ shield S E uses, x ∉ P → .inl x ∈ q.support → .inl x ∈ p.support
  cost : p.length ≤ q.length + spent

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

def Immediate (z : Arms G F X σ a) : Prop :=
  ∀ {M cap r : ℕ} {A : Frame z.t} {pos : Fin r → ℕ} {cs : List Cut}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band} {u v : V ⊕ ℕ}
    {p : (Over G).Walk u u} {q : (Over G).Walk v v}
    {S : Supply z.t A z.d.support.toFinset cap} {uses : List Gate} {spent : ℕ},
    Trial z M cap A pos cs E coords selected p → Splice.Layout z.t.p.length cs →
    GateList S pos cs uses →
    Checkpoint S E selected uses p q spent →
    (z.hi-z.lo) + loss cs + 12*M*cap + spent + uses.length*cap + σ < z.d.length → False

end LargeTransversals.Upper.Search.Inherit

end

end
