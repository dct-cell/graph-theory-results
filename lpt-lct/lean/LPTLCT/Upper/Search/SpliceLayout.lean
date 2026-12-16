module

public import LPTLCT.Upper.ArmParameters

@[expose] public section

section

/-!
# Cut words and the graph in which provisional edges are resolved

Each cut in a word has two incidences, in their order on the original path.
Equal letters describe the two ends of an inserted cable. The rails are the
portions of the path left between cuts, including the protected closure.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {α V : Type*}

abbrev Word (α : Type*) := List (α × α)

def letters (w : Word α) : List α := w.map Prod.fst ++ w.map Prod.snd

def Rails (w : Word α) : Word α := (w.map Prod.snd).zip ((w.map Prod.fst).rotate 1)

def PairCount [DecidableEq α] (l : List α) : Prop := ∀ x ∈ l, l.count x = 2

def Connected (w : Word α) : Prop :=
  ∀ x ∈ letters w, ∀ y ∈ letters w, Relation.EqvGen (fun x y => (x,y) ∈ w) x y

def Circuit [DecidableEq α] (w : Word α) : Prop :=
  PairCount (letters w) ∧ Connected (Rails w)

/-- Adjoining pairwise nonadjacent temporary vertices, all joined to every
real vertex. A positive index stands for the midpoint of a formal cable.
Index zero stands for the midpoint of the protected edge. -/
def Over (G : SimpleGraph V) : SimpleGraph (V ⊕ ℕ) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr _, .inr _ => False
    | _, _ => True
  symm := by
    constructor
    rintro (_ | _) (_ | _) h
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact h
  loopless := by
    constructor
    rintro (_ | _)
    · exact G.loopless.irrefl _
    · exact id

variable {G : SimpleGraph V} {x y : V} {i j : ℕ}

@[simp] theorem over_real : (Over G).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem over_marker : ¬ (Over G).Adj (.inr i) (.inr j) := id

@[simp] theorem real_marker : (Over G).Adj (.inl x) (.inr i) := True.intro

@[simp] theorem marker_real : (Over G).Adj (.inr i) (.inl x) := True.intro

/-- The inclusion of the physical graph. -/
def embed (G : SimpleGraph V) : G →g Over G where
  toFun := Sum.inl
  map_rel' := id

@[simp] theorem embed_apply (G : SimpleGraph V) (x : V) : embed G x = .inl x := rfl

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Basic tests for cut words -/

namespace LargeTransversals.Upper.Search.Splice

open Relation

variable {α : Type*}

theorem rails_head (a b : α) (w : Word α) :
    Rails ((a,b)::w) = (b :: w.map Prod.snd).zip ((w.map Prod.fst) ++ [a]) := by
  simp only [Rails, List.map_cons, List.rotate_cons_succ, List.rotate_zero]

theorem rails_perm_letters (w : Word α) : (letters (Rails w)).Perm (letters w) := by
  unfold letters Rails
  rw [List.map_fst_zip (by simp), List.map_snd_zip (by simp)]
  exact ((List.Perm.refl _).append (List.rotate_perm _ _)).trans List.perm_append_comm

theorem mem_letters {w : Word α} {x : α} :
    x ∈ letters w ↔ ∃ e ∈ w, x = e.1 ∨ x = e.2 := by
  simp only [letters, List.mem_append, List.mem_map]
  grind

theorem constant_of_reach {w : Word α} {β : Type*} {x y : α} {f : α → β}
    (agree : ∀ e ∈ w, f e.1 = f e.2)
    (h : EqvGen (fun x y => (x,y) ∈ w) x y) : f x = f y := by
  induction h with
  | rel a b hab => exact agree _ hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

theorem connected_iff (w : Word α) :
    Connected w ↔ ∀ f : α → Bool, (∀ e ∈ w, f e.1 = f e.2) →
      ∀ x ∈ letters w, ∀ y ∈ letters w, f x = f y := by
  classical
  constructor
  · exact fun h _ agree x hx y hy => constant_of_reach agree (h x hx y hy)
  · intro h x hx y hy
    let R (a b : α) := EqvGen (fun u v => (u,v) ∈ w) a b
    let f (a : α) := decide (R x a)
    have agree : ∀ e ∈ w, f e.1 = f e.2 := by
      rintro ⟨a,b⟩ hab
      have edge : R a b := EqvGen.rel _ _ hab
      have iff : R x a ↔ R x b := ⟨fun h' => EqvGen.trans _ _ _ h' edge,
        fun h' => EqvGen.trans _ _ _ h' (EqvGen.symm _ _ edge)⟩
      simp only [f, iff]
    have e := h f agree x hx y hy
    have hxx : R x x := EqvGen.refl _
    have hxy : R x y := by simpa only [f, hxx, decide_true, Bool.true_eq,
      decide_eq_true_eq] using e
    exact hxy

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Physical sites of a cut word

Intervals are indexed by the vertices of the opened track.  Each interval
removes all its edges but only its interior vertices. The indices of
formal letters are independent of the indices of temporary vertices.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

structure Cut where
  lo : ℕ
  hi : ℕ
  fst : ℕ
  snd : ℕ
deriving DecidableEq

def Cut.word (c : Cut) := (c.fst,c.snd)

def cutWord (cs : List Cut) : Word ℕ := cs.map Cut.word

def port (cs : List Cut) (a u : ℕ) : Prop :=
  ∃ c ∈ cs, (a = c.fst ∧ u = c.lo) ∨ (a = c.snd ∧ u = c.hi)

def loss (cs : List Cut) := (cs.map (fun c => c.hi-c.lo)).sum

/-- The edge at index i survives the original cuts. -/
def keep (cs : List Cut) (i : ℕ) := ∀ c ∈ cs, i < c.lo ∨ c.hi ≤ i

/-- The vertex at index i survives the original cuts. -/
def alive (cs : List Cut) (i : ℕ) := ∀ c ∈ cs, i ≤ c.lo ∨ c.hi ≤ i

structure Layout (n : ℕ) (cs : List Cut) : Prop where
  nonempty : cs ≠ []
  valid : ∀ c ∈ cs, c.lo < c.hi ∧ c.hi ≤ n
  ordered : cs.Pairwise (fun c d => c.hi < d.lo)
  circuit : Circuit (cutWord cs)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- An inserted connection between two positions of the track. -/
structure Stitch (t : Track G P σ) where
  start : ℕ
  stop : ℕ
  path : (Over G).Walk (.inl (t.p.getVert start)) (.inl (t.p.getVert stop))

variable {t : Track G P σ}

def Stitch.hasEnd (s : Stitch t) (u : ℕ) : Prop := u = s.start ∨ u = s.stop

structure Stitch.Valid (s : Stitch t) : Prop where
  distinct : s.start ≠ s.stop
  start_le : s.start ≤ t.p.length
  stop_le : s.stop ≤ t.p.length
  simple : s.path.IsPath
  outside : ∀ u ≤ t.p.length, .inl (t.p.getVert u) ∈ s.path.support → s.hasEnd u
  free : .inr 0 ∉ s.path.support

structure Fits (t : Track G P σ) (cs : List Cut) (wire : ℕ → Stitch t) : Prop where
  valid : ∀ a ∈ letters (cutWord cs), (wire a).Valid
  ports : ∀ a ∈ letters (cutWord cs), ∀ u, (wire a).hasEnd u ↔ port cs a u
  disjoint : ∀ a ∈ letters (cutWord cs), ∀ b ∈ letters (cutWord cs), a ≠ b →
    (wire a).path.support.Disjoint (wire b).path.support

def gain (cs : List Cut) (wire : ℕ → Stitch t) :=
  ∑ a ∈ (letters (cutWord cs)).toFinset, (wire a).path.length

def railEdge (t : Track G P σ) (i : ℕ) : Sym2 (V ⊕ ℕ) :=
  s(.inl (t.p.getVert i), .inl (t.p.getVert (i+1)))

/-- The exchange before following any histories. -/
structure Realized (t : Track G P σ) (cs : List Cut) (wire : ℕ → Stitch t)
    {z : V ⊕ ℕ} (c : (Over G).Walk z z) : Prop where
  cycle : c.IsCycle
  left : s(.inl t.x, .inr 0) ∈ c.edges
  right : s(.inl t.y, .inr 0) ∈ c.edges
  wires : ∀ a ∈ letters (cutWord cs), (wire a).path.edges ⊆ c.edges
  rails : ∀ i < t.p.length, keep cs i → railEdge t i ∈ c.edges
  vertices : ∀ v, v ∈ c.support ↔ v = .inr 0 ∨
    (∃ i ≤ t.p.length, alive cs i ∧ v = .inl (t.p.getVert i)) ∨
    ∃ a ∈ letters (cutWord cs), v ∈ (wire a).path.support
  length : c.length + loss cs = t.p.length + 2 + gain cs wire

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

/-- Letter on D at a slot of an ordered list of roots. -/
def dLetter (base : ℕ) {r : ℕ} (i : Fin r) := base + ((i.val+1)/2 % (r/2))

structure Detours (z : Arms G F X σ a) {r : ℕ} (p : Fin r → Fin a.q)
    (base : ℕ) (wire : ℕ → Stitch z.t) : Prop where
  valid : ∀ i : Fin r, (wire (dLetter base i)).Valid
  ports : ∀ (i : Fin r) u, (wire (dLetter base i)).hasEnd u ↔
    ∃ j : Fin r, dLetter base j = dLetter base i ∧ u = z.rootPos (p j)
  disjoint : ∀ i j : Fin r, dLetter base i ≠ dLetter base j →
    (wire (dLetter base i)).path.support.Disjoint (wire (dLetter base j)).path.support
  real : ∀ (i : Fin r) v, v ∈ (wire (dLetter base i)).path.support →
    ∃ x, v = .inl x ∧ (x ∈ z.d.support ∨ ∃ j, x ∈ (z.links.link (p j)).verts)
  gain : z.d.length ≤ (wire base).path.length + (z.hi-z.lo)

end LargeTransversals.Upper.Search.Splice

end
