module

public import LPTLCT.Upper.Search.PatternTable
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

section

noncomputable section

/-!
# First arrivals with histories

Bands and contacts are supplied in the orientation of the pattern test.
Work records always use the original track. The two orientations agree
on actual vertices after applying the single coordinate change below.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset SimpleGraph Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

def reflectBand (rev : Bool) (n : ℕ) (b : Band) : Band :=
  ⟨flip rev n b.root,flip rev n b.port,flip rev n b.last⟩

def pool (z : Scene) (X : Finset ℕ) (initial : Bool) : Finset ℕ :=
  if initial then X else X.biUnion z.parents

/-- The physical supports contain the whole of the corresponding extended
start, including any protected initial portion. -/
structure Areas (t : Track G P σ) (A : Frame t) (D : Finset V)
    (rev : Bool) (X : Finset ℕ) (band : ℕ → Band) (area : ℕ → Finset V) : Prop where
  held : ∀ x ∈ X, (reflectBand rev t.p.length (band x)).span t ⊆ area x
  apart : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (area x) (area y)
  safe : ∀ x ∈ X, Disjoint (area x) (D ∪ A.reserve)

/-- Original links to D are never used in a search. At later levels
the frame has empty tails, so this part of the certificate is automatic. -/
def OffTails (t : Track G P σ) (A : Frame t) (rev : Bool) (roots : Finset ℕ)
    (W : Work (t.p.map (embed G))) : Prop :=
  ∀ x ∈ roots, ∀ v ∈ A.tail (flip rev t.p.length x), Sum.inl v ∉ W.exterior

/-- The terminal need not be outside its own final territory. The work
uses only the history before the contact was issued, so its ordinary
ranges avoid that terminal. -/
structure Live (t : Track G P σ) (A : Frame t) (D : Finset V) (cap : ℕ)
    (z : Scene) (X : Finset ℕ) (M : Edges) (initial rev : Bool)
    (current older : ℕ → Band) (area past : ℕ → Finset V) : Prop where
  roots : ∀ p ∈ pool z X initial, flip rev t.p.length p ∈ A.roots
  rank : ∀ p ∈ pool z X initial, A.rank (flip rev t.p.length p) = z.detour p
  active : Areas t A D rev X current area
  previous : initial = false → Areas t A D rev (X.biUnion z.parents) older past
  separate : initial = false → ∀ x ∈ X, ∀ p ∈ X.biUnion z.parents, Disjoint (area x) (past p)
  owner : ∀ e ∈ M, ∀ x ∈ X, t.p.getVert (flip rev t.p.length e.2) ∈ area x →
    x ∈ z.owner e.2
  prior : initial = false → ∀ e ∈ M, ∀ p ∈ X.biUnion z.parents,
    t.p.getVert (flip rev t.p.length e.2) ∈ past p → p ∈ z.prior e.2
  issue : ∀ e ∈ M, e.2 ∉ (current e.1).points →
    ∃ W, Registered t (reflectBand rev t.p.length (current e.1)) (area e.1)
      (flip rev t.p.length e.2) cap W ∧
      (∀ j i, Clock.InRange (W.file.book.tags j) i → i ≠ W.stop) ∧
      OffTails t A rev (pool z X initial) W
  gate : initial = false → ∀ x ∈ X, ∀ p ∈ z.parents x,
    ∃ W, Registered t (reflectBand rev t.p.length (older p)) (past p)
      (flip rev t.p.length x) cap W ∧ OffTails t A rev (pool z X initial) W

end LargeTransversals.Upper.Search.Form

end

end

section

/-!
# Two finite Ramsey restrictions

Restrict the rows first, coloring a pair by its full comparison table.
The second restriction homogenizes column pairs. We take four columns and
use the last only to read the diagonal comparisons of the first three.
-/

namespace LargeTransversals.Upper.Search.Form

open Pattern

theorem classify (f : Matrix) (diag left right : Bool)
    (sep : ∀ i j, i < j → ∀ a b, f i a ≠ f j b)
    (same : ∀ i j, i < j → ∀ a b, decide (f i a < f j b) =
      if a = b then diag else if a < b then left else right) :
    ∃ s : Shape, s.Fits f := by
  by_cases h : right = !left
  · refine ⟨.col left diag, ?_⟩
    intro i j hij a b
    refine ⟨sep i j hij a b, ?_⟩
    simpa only [Shape.test,h,decide_eq_true_eq] using
      (iff_of_eq (congrArg (· = true) (same i j hij a b)))
  · have he : right = left := by
      cases left <;> cases right <;> simp_all only [Bool.not_true, Bool.not_false, not_true_eq_false]
    subst right
    have hd : diag = left := by
      have ha := same 0 1 (by decide) 0 1
      have hb := same 1 2 (by decide) 1 0
      have hc := same 0 2 (by decide) 0 0
      have hab := sep 0 1 (by decide) 0 1
      have hbc := sep 1 2 (by decide) 1 0
      cases left <;> cases diag <;> try rfl
      all_goals
        simp at ha hb hc
        omega
    subst diag
    refine ⟨.row left, ?_⟩
    intro i j hij a b
    refine ⟨sep i j hij a b, ?_⟩
    simpa only [Shape.test,ite_self,decide_eq_true_eq] using
      (iff_of_eq (congrArg (· = true) (same i j hij a b)))

variable {m n : ℕ}

abbrev Board (m n : ℕ) := Fin m → Fin n → ℕ

def sample (f : Board m n) (ι : Fin 6 → Fin m) (κ : Fin 3 → Fin n) : Matrix :=
  fun i a => f (ι i) (κ a)

def comparisons (p d t : Board m n) (i j : Fin m) (a b : Fin n) : Triple :=
  (decide (p i a < p j b), decide (d i a < d j b), decide (t i a < t j b))

theorem three_columns (cap : Ramsey.R ColColor 4 ≤ n) (B : RowColor n) :
    ∃ (κ : Fin 3 → Fin n) (u v w : Triple), StrictMono κ ∧
      ∀ a b, B (κ a) (κ b) = if a = b then u else if a < b then v else w := by
  obtain ⟨s,c,hs,hc⟩ := Ramsey.homogeneous cap (fun a b => (B a a,B a b,B b a))
  let κ : Fin 3 → Fin n := fun a => s a.castSucc
  refine ⟨κ,c.1,c.2.1,c.2.2,fun _ _ h => hs h,?_⟩
  intro a b
  split
  · next h =>
      subst b
      exact congrArg Prod.fst (hc a.castSucc 3 (show a.val < 3 from a.isLt))
  · next h =>
      split
      · next hab =>
          exact congrArg (fun x : ColColor => x.2.1) (hc a.castSucc b.castSucc hab)
      · next hn =>
          exact congrArg (fun x : ColColor => x.2.2) (hc b.castSucc a.castSucc (show b < a by omega))

theorem homogeneous (rowCap : Ramsey.R (RowColor n) 6 ≤ m) (colCap : Ramsey.R ColColor 4 ≤ n)
    (p d t : Board m n)
    (pneq : ∀ i j, i < j → ∀ a b, p i a ≠ p j b)
    (dneq : ∀ i j, i < j → ∀ a b, d i a ≠ d j b)
    (tneq : ∀ i j, i < j → ∀ a, t i a ≠ t j a) :
    ∃ (ι : Fin 6 → Fin m) (κ : Fin 3 → Fin n) (sp sd : Shape) (inc : Bool),
      StrictMono ι ∧ StrictMono κ ∧ sp.Fits (sample p ι κ) ∧
        sd.Fits (sample d ι κ) ∧ Contacts inc (sample t ι κ) := by
  obtain ⟨ι,B,hi,hB⟩ := Ramsey.homogeneous rowCap (comparisons p d t)
  obtain ⟨κ,u,v,w,hk,hc⟩ := three_columns colCap B
  have same (i j : Fin 6) (h : i < j) (a b : Fin 3) :
      comparisons p d t (ι i) (ι j) (κ a) (κ b) =
        if a = b then u else if a < b then v else w :=
    (congrFun (congrFun (hB i j h) (κ a)) (κ b)).trans (hc a b)
  have hp : ∃ sp, Shape.Fits sp (sample p ι κ) := by
    apply classify _ u.1 v.1 w.1
    · exact fun i j h a b => pneq (ι i) (ι j) (hi h) (κ a) (κ b)
    · intro i j h a b
      have h' := congrArg Prod.fst (same i j h a b)
      by_cases e : a = b
      · rw [ite_eq_left e] at h' ⊢
        exact h'
      · rw [ite_eq_right e] at h' ⊢
        by_cases k : a < b
        · rw [ite_eq_left k] at h' ⊢
          exact h'
        · rw [ite_eq_right k] at h' ⊢
          exact h'
  have hd : ∃ sd, Shape.Fits sd (sample d ι κ) := by
    apply classify _ u.2.1 v.2.1 w.2.1
    · exact fun i j h a b => dneq (ι i) (ι j) (hi h) (κ a) (κ b)
    · intro i j h a b
      have h' := congrArg (fun x : Triple => x.2.1) (same i j h a b)
      by_cases e : a = b
      · rw [ite_eq_left e] at h' ⊢
        exact h'
      · rw [ite_eq_right e] at h' ⊢
        by_cases k : a < b
        · rw [ite_eq_left k] at h' ⊢
          exact h'
        · rw [ite_eq_right k] at h' ⊢
          exact h'
  obtain ⟨sp,hp⟩ := hp
  obtain ⟨sd,hd⟩ := hd
  refine ⟨ι,κ,sp,sd,u.2.2,hi,hk,hp,hd,?_⟩
  intro i j h a
  refine ⟨tneq (ι i) (ι j) (hi h) (κ a), ?_⟩
  have h' := congrArg (fun x : Triple => x.2.2) (same i j h a a)
  rw [ite_eq_left rfl] at h'
  have hcmp : decide (sample t ι κ i a < sample t ι κ j a) = u.2.2 := h'
  rw [← hcmp,decide_eq_true_eq]

end LargeTransversals.Upper.Search.Form

end

section

/-!
# Thinning rows of a grid

A homogeneous family of rows either lies in one pair of sectors or has
strictly disjoint sector ranges. For removing interference we color a pair
by its two directed incidences. A homogeneous pair of nonzero color would
give one row more outgoing incidences than its budget.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset

variable {m n r : ℕ}

/-- On these rows either there is just one sector or the sectors are
ordered across any two rows, regardless of the two columns used. -/
def Aligned (y : Board n r) (s : ℕ → ℕ) : Prop :=
  (∀ i a j b, s (y i a) = s (y j b)) ∨
  (∀ i j, i < j → ∀ a b, s (y i a) < s (y j b))

theorem Aligned.select {y : Board n r} {s : ℕ → ℕ} (ok : Aligned y s)
    {q : ℕ} {ι : Fin m → Fin n} (h : StrictMono ι) (κ : Fin q → Fin r) :
    Aligned (fun i a => y (ι i) (κ a)) s := by
  rcases ok with e | e
  · exact .inl fun i a j b => e (ι i) (κ a) (ι j) (κ b)
  · exact .inr fun i j hij a b => e (ι i) (ι j) (h hij) (κ a) (κ b)

theorem align (cap : Ramsey.R Bool (3*m + 2) ≤ n) (hr : 0 < r)
    (y : Board n r) (s : ℕ → ℕ)
    (mono : ∀ i j, i < j → ∀ a b, s (y i a) ≤ s (y j b)) :
    ∃ ι : Fin m → Fin n, StrictMono ι ∧ Aligned (fun i => y (ι i)) s := by
  let c : Fin r := ⟨0,hr⟩
  obtain ⟨f,b,hf,hb⟩ := Ramsey.homogeneous cap
    (fun i j => decide (s (y i c) = s (y j c)))
  let l : Fin (3*m+2) := ⟨0,by omega⟩
  let h : Fin (3*m+2) := ⟨3*m+1,by omega⟩
  let q : Fin m → Fin (3*m+2) := fun i => ⟨3*i.val+1,by omega⟩
  have hq : StrictMono q := by
    intro i j hij
    exact show 3*i.val+1 < 3*j.val+1 by omega
  refine ⟨f ∘ q,hf.comp hq,?_⟩
  cases b with
  | true =>
    have eq : s (y (f l) c) = s (y (f h) c) :=
      of_decide_eq_true (hb l h (show 0 < 3*m+1 by omega))
    have const (i : Fin m) (a : Fin r) : s (y (f (q i)) a) = s (y (f l) c) := by
      have low := mono _ _ (hf (show l < q i from show 0 < 3*i.val+1 by omega)) c a
      have high := mono _ _ (hf (show q i < h from show 3*i.val+1 < 3*m+1 by omega)) a c
      omega
    exact .inl fun i a j b => (const i a).trans (const j b).symm
  | false =>
    right
    intro i j hij a b
    let p : Fin (3*m+2) := ⟨3*i.val+2,by omega⟩
    let t : Fin (3*m+2) := ⟨3*i.val+3,by omega⟩
    have hp : q i < p := show 3*i.val+1 < 3*i.val+2 by omega
    have hpt : p < t := show 3*i.val+2 < 3*i.val+3 by omega
    have ht : t < q j := show 3*i.val+3 < 3*j.val+1 by omega
    have ne : s (y (f p) c) ≠ s (y (f t) c) := of_decide_eq_false (hb p t hpt)
    exact lt_of_le_of_lt (mono _ _ (hf hp) a c)
      (lt_of_lt_of_le (lt_of_le_of_ne (mono _ _ (hf hpt) c c) ne)
        (mono _ _ (hf ht) c b))

theorem no_fan {b : ℕ} (y : Board n r)
    (ordered : ∀ i j, i < j → ∀ a c, y i a < y j c)
    (S : Finset ℕ) (small : S.card ≤ b)
    (q : Fin (b+1) → Fin n) (mono : StrictMono q)
    (all : ∀ i, ∃ a, y (q i) a ∈ S) : False := by
  choose a ha using all
  let f : Fin (b+1) → S := fun i => ⟨y (q i) (a i),ha i⟩
  have inj : Function.Injective f := by
    intro i j e
    have he : y (q i) (a i) = y (q j) (a j) := congrArg Subtype.val e
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((ordered _ _ (mono h) _ _).ne he)
    · exact h
    · exact False.elim ((ordered _ _ (mono h) _ _).ne he.symm)
  have big := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at big
  omega

theorem avoid_rows {b : ℕ} (cap : Ramsey.R (Bool × Bool) (m+b+2) ≤ n)
    (y : Board n r) (ordered : ∀ i j, i < j → ∀ a c, y i a < y j c)
    (ban : Fin n → Finset ℕ) (small : ∀ i, (ban i).card ≤ b) :
    ∃ (s : Fin m → Fin n) (z : Fin n), StrictMono s ∧
      (∀ i j, i ≠ j → ∀ a, y (s j) a ∉ ban (s i)) ∧
      (∀ j a, y (s j) a ∉ ban z) := by
  classical
  let conflict : Fin n → Fin n → Prop := fun i j => ∃ a, y j a ∈ ban i
  obtain ⟨f,c,hf,hc⟩ := Ramsey.homogeneous cap
    (fun i j => (decide (conflict i j), decide (conflict j i)))
  let lo : Fin (m+b+2) := ⟨0,by omega⟩
  let hi : Fin (m+b+2) := ⟨m+b+1,by omega⟩
  have forward : c.1 ≠ true := by
    intro h
    let q : Fin (b+1) → Fin (m+b+2) := fun i => ⟨i.val+1,by omega⟩
    have hq : StrictMono q :=
      fun i j hij => show i.val+1 < j.val+1 by omega
    apply no_fan y ordered _ (small (f lo)) (f ∘ q) (hf.comp hq)
    intro i
    have he := congrArg Prod.fst (hc lo (q i) (show 0 < i.val+1 by omega))
    exact of_decide_eq_true (he.trans h)
  have backward : c.2 ≠ true := by
    intro h
    let q : Fin (b+1) → Fin (m+b+2) := fun i => ⟨i.val,by omega⟩
    have hq : StrictMono q := fun _ _ h => h
    apply no_fan y ordered _ (small (f hi)) (f ∘ q) (hf.comp hq)
    intro i
    have he := congrArg Prod.snd (hc (q i) hi (show i.val < m+b+1 by omega))
    exact of_decide_eq_true (he.trans h)
  have clear (i j : Fin (m+b+2)) (ne : i ≠ j) : ¬ conflict (f i) (f j) := by
    intro h
    rcases lt_or_gt_of_ne ne with hlt | hlt
    · exact forward ((congrArg Prod.fst (hc i j hlt)).symm.trans (decide_eq_true h))
    · exact backward ((congrArg Prod.snd (hc j i hlt)).symm.trans (decide_eq_true h))
  let q : Fin m → Fin (m+b+2) := fun i => ⟨i.val+1,by omega⟩
  have hq : StrictMono q := fun i j hij => show i.val+1 < j.val+1 by omega
  exact ⟨f ∘ q, f lo, hf.comp hq,
    fun i j h a ha => clear (q i) (q j) (hq.injective.ne h) ⟨a,ha⟩,
    fun j a ha => clear lo (q j)
      (show lo < q j from show 0 < j.val+1 by omega).ne ⟨a,ha⟩⟩

end LargeTransversals.Upper.Search.Form

end

section

/-!
# Lifting a grid of names to its actual arrivals

A row excludes one label per contact position and one per receiving block.
The spare row in the thinning theorem enforces the block exclusion even
when the affected entry belongs to the row itself.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset

def incidences (z : Scene) (M : Edges) : Edges :=
  M.image fun e => (e.1,z.block e.2)

structure Actual (z : Scene) (M : Edges) (A B : Finset ℕ) (m n : ℕ) where
  y : Board m n
  t : Board m n
  hit : ∀ i a, (y i a,t i a) ∈ M
  label : ∀ i a, y i a ∈ A
  receiver : ∀ i a, z.block (t i a) ∈ B
  rows : ∀ i j, i < j → ∀ a b, y i a < y j b
  blocks : ∀ a i j, z.block (t i a) = z.block (t j a)
  order : ∀ a b, a < b → ∀ i j, z.block (t i a) < z.block (t j b)

variable {z : Scene} {M F : Edges} {X A B : Finset ℕ} {d μ m n : ℕ}

namespace Actual

theorem lift (sub : F ⊆ incidences z M) (ab : F ⊆ A ×ˢ B) (g : Grid F m n) :
    Nonempty (Actual z M A B m n) := by
  have contact (i : Fin m) (a : Fin n) :
      ∃ x, (g.row i a,x) ∈ M ∧ z.block x = g.col a := by
    obtain ⟨⟨p,x⟩,hm,he⟩ := mem_image.mp (sub (g.edge i a))
    obtain ⟨hp,hb⟩ := Prod.mk.inj he
    change p = g.row i a at hp
    exact ⟨x,hp ▸ hm,hb⟩
  choose t ht using contact
  refine ⟨⟨g.row,t,fun i a => (ht i a).1,
    fun i a => (mem_product.mp (ab (g.edge i a))).1,?_,g.before,?_,?_⟩⟩
  · intro i a
    rw [(ht i a).2]
    exact (mem_product.mp (ab (g.edge i a))).2
  · exact fun a i j => (ht i a).2.trans (ht j a).2.symm
  · intro a b h i j
    rw [(ht i a).2,(ht j b).2]
    exact g.columns h

variable (R : Actual z M A B m n)

def select {u v : ℕ} {ι : Fin u → Fin m} {κ : Fin v → Fin n}
    (hi : StrictMono ι) (hk : StrictMono κ) : Actual z M A B u v where
  y i a := R.y (ι i) (κ a)
  t i a := R.t (ι i) (κ a)
  hit i a := R.hit (ι i) (κ a)
  label i a := R.label (ι i) (κ a)
  receiver i a := R.receiver (ι i) (κ a)
  rows i j h a b := R.rows (ι i) (ι j) (hi h) (κ a) (κ b)
  blocks a i j := R.blocks (κ a) (ι i) (ι j)
  order a b h i j := R.order (κ a) (κ b) (hk h) (ι i) (ι j)

theorem ordered (h : Distinct z X M d μ) :
    ∀ a b, a < b → ∀ i j, R.t i a < R.t j b :=
  fun a b hab i j => lt_of_not_ge fun hle =>
    (R.order a b hab i j).not_ge (h.ordered hle)

theorem distinct (h : Distinct z X M d μ) :
    ∀ i j, i < j → ∀ a, R.t i a ≠ R.t j a := by
  intro i j hij a he
  have eq := h.single (R.hit i a) (R.hit j a) he
  exact (R.rows _ _ hij a a).ne (congrArg Prod.fst eq)

structure Clean : Prop where
  away : ∀ i j a b, R.y j b ∉ z.starts (z.block (R.t i a))
  clear : ∀ i j, i ≠ j → ∀ a b, R.y j b ∉ z.owner (R.t i a)

def excluded (i : Fin m) : Finset ℕ :=
  univ.biUnion fun a => z.starts (z.block (R.t i a)) ∪ z.owner (R.t i a)

theorem excluded_le (h : Distinct z X M d μ) (i : Fin m) : (R.excluded i).card ≤ 2*n := by
  have small : ∀ a : Fin n, a ∈ univ →
      (z.starts (z.block (R.t i a)) ∪ z.owner (R.t i a)).card ≤ 2 := by
    intro a _
    exact le_trans (card_union_le _ _)
      (Nat.add_le_add (h.starts _ (R.hit i a)) (h.owner _ (R.hit i a)))
  have hb := card_biUnion_le_card_mul _ _ 2 small
  rw [card_univ,Fintype.card_fin,Nat.mul_comm] at hb
  exact hb

theorem isolate {u : ℕ} (h : Distinct z X M d μ)
    (cap : Ramsey.R (Bool × Bool) (u + 2*n + 2) ≤ m) :
    ∃ (f : Fin u → Fin m) (hf : StrictMono f), (R.select hf strictMono_id).Clean := by
  obtain ⟨f,g,hf,indep,aux⟩ := avoid_rows cap R.y R.rows R.excluded (R.excluded_le h)
  refine ⟨f,hf,?_,?_⟩
  · intro i j a b he
    change R.y (f j) b ∈ z.starts (z.block (R.t (f i) a)) at he
    rw [R.blocks a (f i) g] at he
    exact aux j b (mem_biUnion.mpr ⟨a,mem_univ _,mem_union_left _ he⟩)
  · intro i j hij a b he
    exact indep i j hij b (mem_biUnion.mpr ⟨a,mem_univ _,mem_union_right _ he⟩)

theorem press (W : Widths) (h : Distinct z X M d μ) (sub : F ⊆ incidences z M)
    (ab : F ⊆ A ×ˢ B) (g : Grid F W.groups W.cols) (idx : ℕ → ℕ)
    (midx : MonotoneOn idx (X : Set ℕ)) :
    ∃ R : Actual z M A B W.rows W.cols, R.Clean ∧ Aligned R.y idx := by
  obtain ⟨S⟩ := lift sub ab g
  have mono : ∀ i j, i < j → ∀ a b, idx (S.y i a) ≤ idx (S.y j b) :=
    fun i j hij a b => midx (h.send _ (S.hit i a)) (h.send _ (S.hit j b))
      (S.rows i j hij a b).le
  have positive : 0 < W.cols := (Ramsey.R_pos _ _).trans_le W.colsMany
  obtain ⟨f,hf,hs⟩ := align W.groupsMany positive S.y idx mono
  obtain ⟨j,hj,hc⟩ := (S.select hf strictMono_id).isolate h W.freeMany
  exact ⟨_,hc,hs.select hj id⟩

end Actual
end LargeTransversals.Upper.Search.Form

end

section

/-!
# Different parent choices avoiding all earlier owners
-/

namespace LargeTransversals.Upper.Search.Form

open Finset

theorem choose_distinct {α : Type*} (S : Finset α) (F : α → Finset ℕ)
    (B : Finset ℕ) (size : ∀ i ∈ S, B.card + S.card < (F i).card) :
    ∃ p : α → ℕ, (∀ i ∈ S, p i ∈ F i ∧ p i ∉ B) ∧ Set.InjOn p (S : Set α) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by intro i hi; simp at hi⟩
  | @insert i S hi ih =>
    have old : ∀ j ∈ S, B.card + S.card < (F j).card := by
      intro j hj
      have := size j (mem_insert_of_mem hj)
      rw [card_insert_of_notMem hi] at this
      omega
    obtain ⟨p,hp,inj⟩ := ih old
    have enough : (B ∪ S.image p).card < (F i).card := by
      have := size i (mem_insert_self _ _)
      rw [card_insert_of_notMem hi] at this
      exact lt_of_le_of_lt (card_union_le _ _)
        (lt_of_le_of_lt (Nat.add_le_add_left card_image_le B.card) (by omega))
    obtain ⟨q,hq,avoid⟩ := exists_mem_notMem_of_card_lt_card enough
    have fresh : ∀ j ∈ S, p j ≠ q := by
      intro j hj he
      exact avoid (mem_union_right _ (mem_image.mpr ⟨j,hj,he⟩))
    let g := Function.update p i q
    have gi : g i = q := Function.update_self _ _ _
    have go (j) (hj : j ∈ S) : g j = p j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [gi]
        exact ⟨hq,fun he => avoid (mem_union_left _ he)⟩
      · rw [go j h]
        exact hp j h
    · intro j hj k hk he
      rcases mem_insert.mp hj with hji | hjs <;> rcases mem_insert.mp hk with hki | hks
      · exact hji.trans hki.symm
      · rw [hji,gi,go k hks] at he
        exact False.elim (fresh k hks he.symm)
      · rw [hki,gi,go j hjs] at he
        exact False.elim (fresh j hjs he)
      · rw [go j hjs,go k hks] at he
        exact inj hjs hks he

variable {m n μ : ℕ}

theorem parents (P B : ℕ → Finset ℕ) (y t : Board m n)
    (budget : ∀ i a, (B (t i a)).card ≤ μ)
    (supply : ∀ i a, m*n*(μ+1)+1 ≤ (P (y i a)).card) :
    ∃ p : Board m n, (∀ i a, p i a ∈ P (y i a)) ∧
      Function.Injective (fun e : Fin m × Fin n => p e.1 e.2) ∧
      (∀ i a j b, p i a ∉ B (t j b)) := by
  let I := (univ : Finset (Fin m × Fin n))
  have card : I.card = m*n := by
    rw [show I = univ from rfl,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  let ban := I.biUnion fun e => B (t e.1 e.2)
  have small : ban.card ≤ m*n*μ := by
    rw [← card]
    exact card_biUnion_le_card_mul I _ μ (fun e _ => budget e.1 e.2)
  let F : Fin m × Fin n → Finset ℕ := fun e => P (y e.1 e.2)
  have enough : ∀ i ∈ I, ban.card + I.card < (F i).card := by
    intro e _
    have h := supply e.1 e.2
    rw [Nat.mul_add, Nat.mul_one] at h
    unfold F
    omega
  obtain ⟨p,hp,inj⟩ := choose_distinct I F ban enough
  refine ⟨fun i a => p (i,a),fun i a => (hp (i,a) (mem_univ _)).1,
    fun {a b} h => inj (mem_univ a) (mem_univ b) h,?_⟩
  intro i a j b he
  exact (hp (i,a) (mem_univ _)).2 (mem_biUnion.mpr ⟨(j,b),mem_univ _,he⟩)

end LargeTransversals.Upper.Search.Form

end

section

/-!
# The homogeneous matrix of actual first arrivals

The turn of the rail is chosen after the row and column restrictions.
It preserves comparisons inside the parent and contact sets, which are
the comparisons fixed by the two Ramsey steps.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern

variable {z : Scene} {M F : Edges} {X A B : Finset ℕ} {d μ : ℕ}

namespace Actual

theorem coords_labels (R : Actual z M A B 6 3) : Split.coords R.y ⊆ A :=
  Split.coords_sub R.label

theorem coords_blocks (R : Actual z M A B 6 3) :
    (Split.coords R.t).image z.block ⊆ B := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
  obtain ⟨i,a,rfl⟩ := Split.mem_coords.mp ht
  exact R.receiver i a

theorem make (W : Widths) (h : Distinct z X M d μ)
    (R : Actual z M A B W.rows W.cols) (clean : R.Clean) {initial : Bool}
    (p : Board W.rows W.cols)
    (base : initial = true → p = R.y)
    (eligible : initial = false → ∀ i a, p i a ∈ z.parents (R.y i a))
    (fresh : initial = false → Function.Injective
      (fun e : Fin W.rows × Fin W.cols => p e.1 e.2))
    (away : initial = false → ∀ i a j b, p i a ∉ z.prior (R.t j b))
    (rank : ∀ i j, i < j → ∀ a b, z.detour (p i a) ≠ z.detour (p j b))
    (turning : ∀ {ι : Fin 6 → Fin W.rows} {κ : Fin 3 → Fin W.cols},
      StrictMono ι → StrictMono κ →
        Nonempty (Split.Turned initial (2^d) (sample R.y ι κ) (sample p ι κ) (sample R.t ι κ))) :
    Nonempty (Witness z M initial (2^d)) := by
  have sep (i j) (hij : i < j) (a b) : p i a ≠ p j b :=
    fun he => rank i j hij a b (congrArg z.detour he)
  obtain ⟨ι,κ,sp,sd,inc,hi,hk,hp,hd,ht⟩ :=
    homogeneous W.rowsMany W.colsMany p (fun i a => z.detour (p i a)) R.t
      sep rank (R.distinct h)
  obtain ⟨u⟩ := turning hi hk
  let S := R.select hi hk
  refine ⟨{
    l := u.l
    y := sample R.y ι κ
    p := sample p ι κ
    t := sample R.t ι κ
    q := u.q
    cut := u.cut
    kind := u.kind
    hit := S.hit
    rows := S.rows
    blocks := S.blocks
    order := S.order
    away := fun i j a b => clean.away (ι i) (ι j) (κ a) (κ b)
    clean := fun i j hij a b => clean.clear (ι i) (ι j) (hi.injective.ne hij) (κ a) (κ b)
    base := fun h => congrArg (fun q => sample q ι κ) (base h)
    eligible := fun h i a => eligible h (ι i) (κ a)
    distinct := ?_
    free := fun h i a j b => away h (ι i) (κ a) (ι j) (κ b)
    gateTurn := u.base
    parentTurn := u.parent
    contactTurn := u.contact
    shapes := ⟨sp,sd,inc,u.fits hp hd ht⟩
  }⟩
  intro e v w he
  have eq := fresh e (a₁ := (ι v.1, κ v.2)) (a₂ := (ι w.1, κ w.2)) he
  exact Prod.ext (hi.injective (congrArg Prod.fst eq)) (hk.injective (congrArg Prod.snd eq))

end Actual
end LargeTransversals.Upper.Search.Form

end

section

/-!
# A word without a fixed ordered grid has few incidences

At a split the common letters on either side avoid a grid with one fewer
row. The other letters on the two sides are disjoint, so the total local
alphabet size does not increase.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset

namespace Word

variable {E L R : Edges} {X Y : Finset ℕ} {u r d : ℕ}

def unique (L R : Edges) : Edges := L.filter fun e => e.2 ∉ R.image Prod.snd
def shared (L R : Edges) : Edges := L.filter fun e => e.2 ∈ R.image Prod.snd
def alphabet (L R : Edges) : Finset ℕ := L.image Prod.snd \ R.image Prod.snd

theorem parts (L R : Edges) :
    (shared L R).card + (unique L R).card = L.card :=
  card_filter_add_card_filter_not _

theorem symbols (sub : L ⊆ X ×ˢ Y) : L.image Prod.snd ⊆ Y := by
  intro b hb
  obtain ⟨e,he,rfl⟩ := mem_image.mp hb
  exact (mem_product.mp (sub he)).2

theorem unique_sub (sub : L ⊆ X ×ˢ Y) : unique L R ⊆ X ×ˢ alphabet L R := by
  intro e he
  obtain ⟨he,hn⟩ := mem_filter.mp he
  exact mem_product.mpr ⟨(mem_product.mp (sub he)).1,
    mem_sdiff.mpr ⟨mem_image_of_mem _ he,hn⟩⟩

theorem alphabet_sum {Z : Finset ℕ} (l : L ⊆ X ×ˢ Y) (r : R ⊆ Z ×ˢ Y) :
    (alphabet L R).card + (alphabet R L).card ≤ Y.card := by
  have dis : Disjoint (alphabet L R) (alphabet R L) := by
    apply disjoint_left.mpr
    intro x hs ht
    exact (mem_sdiff.mp hs).2 (mem_sdiff.mp ht).1
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (sdiff_subset.trans (symbols l))
    (sdiff_subset.trans (symbols r)))

theorem shared_sub (L R : Edges) : shared L R ⊆ L := filter_subset _ _

theorem shared_support (L R : Edges) : (shared L R).image Prod.snd ⊆ R.image Prod.snd := by
  intro b hb
  obtain ⟨e,he,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp he).2

theorem unique_avoid (avoid : Grid E u r → False) (hl : L ⊆ E) (R : Edges) :
    Grid (unique L R) u r → False :=
  fun g => avoid (g.transfer ((filter_subset _ _).trans hl))

theorem shared_avoid (avoid : Grid E (u+1) r → False) (hl : L ⊆ E) (hr : R ⊆ E)
    (sep : (∀ e ∈ L, ∀ f ∈ R, e.1 < f.1) ∨ (∀ e ∈ L, ∀ f ∈ R, f.1 < e.1)) :
    Grid (shared L R) u r → False := by
  intro g
  have bigger : Nonempty (Grid (shared L R ∪ R) (u+1) r) := by
    rcases sep with h | h
    · exact g.extend_right (shared_support L R)
        (fun e he => h e (shared_sub _ _ he))
    · exact g.extend_left (shared_support L R)
        (fun e he => h e (shared_sub _ _ he))
  obtain ⟨g'⟩ := bigger
  exact avoid (g'.transfer (union_subset ((shared_sub _ _).trans hl) hr))

def cost (u r d : ℕ) : ℕ := (r+1) * (2*d+1)^u

theorem cost_step (u r d : ℕ) :
    cost (u+1) r d + 2*cost u r d ≤ cost (u+1) r (d+1) := by
  have h : (2*d+1)^u ≤ (2*(d+1)+1)^u := Nat.pow_le_pow_left (by omega) u
  unfold cost
  rw [Nat.pow_succ, Nat.pow_succ (2*(d+1)+1)]
  calc
    _ = (r+1) * ((2*d+1)^u * (2*(d+1)+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

theorem combine {l t a b x y : ℕ} (hx : l+t = x) (hy : a+b ≤ y)
    (ul : (unique L R).card ≤ (l+a)*cost (u+1) r d)
    (ur : (unique R L).card ≤ (t+b)*cost (u+1) r d)
    (sl : (shared L R).card ≤ (l+y)*cost u r d)
    (sr : (shared R L).card ≤ (t+y)*cost u r d) :
    L.card + R.card ≤ (x+y)*cost (u+1) r (d+1) := by
  have unique_sum : (unique L R).card + (unique R L).card ≤ (x+y)*cost (u+1) r d := by
    apply le_trans (Nat.add_le_add ul ur)
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have shared_sum : (shared L R).card + (shared R L).card ≤
      (x+y)*(2*cost u r d) := by
    apply le_trans (Nat.add_le_add sl sr)
    rw [← Nat.add_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  apply le_trans _ (Nat.mul_le_mul_left (x+y) (cost_step u r d))
  rw [Nat.mul_add]
  have := parts L R
  have := parts R L
  omega

theorem base (sub : E ⊆ X ×ˢ Y) (avoid : Grid E 0 r → False) (d : ℕ) :
    E.card ≤ (X.card+Y.card)*cost 0 r d := by
  have small : (E.image Prod.snd).card < r := by
    by_contra! h
    obtain ⟨g⟩ := Grid.empty_rows h
    exact avoid g
  have sub' : E ⊆ X ×ˢ E.image Prod.snd :=
    fun e he => mem_product.mpr ⟨(mem_product.mp (sub he)).1, mem_image_of_mem _ he⟩
  apply le_trans (card_le_card sub')
  rw [card_product, cost, pow_zero, Nat.mul_one]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem leaf (sub : E ⊆ X ×ˢ Y) (one : X.card ≤ 1) (r u : ℕ) :
    E.card ≤ (X.card+Y.card)*cost u r 0 := by
  apply le_trans (card_le_card sub)
  rw [card_product, cost]
  have h : X.card * Y.card ≤ 1*Y.card := Nat.mul_le_mul_right _ one
  rw [Nat.one_mul] at h
  apply le_trans (show X.card*Y.card ≤ (X.card+Y.card)*1 by omega)
  exact Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _)))

theorem count_from (z : ℕ) (sub : E ⊆ X ×ˢ Y)
    (width : ∀ x ∈ X, z ≤ x ∧ x < z + 2^d) (avoid : Grid E u r → False) :
    E.card ≤ (X.card+Y.card)*cost u r d := by
  induction u generalizing d z X Y E with
  | zero => exact base sub avoid d
  | succ u smaller =>
    induction d generalizing z X Y E with
    | zero =>
      apply leaf sub
      exact card_le_one.mpr (fun x hx y hy => by
        have := width x hx
        have := width y hy
        omega)
    | succ d deeper =>
      let cut := z + 2^d
      let A := X.filter (fun x => x < cut)
      let B := X.filter (fun x => ¬ x < cut)
      let L := E.filter (fun e => e.1 < cut)
      let R := E.filter (fun e => ¬ e.1 < cut)
      have hL : L ⊆ E := filter_subset _ _
      have hR : R ⊆ E := filter_subset _ _
      have sl : L ⊆ A ×ˢ Y := by
        intro e he
        obtain ⟨hx,hy⟩ := mem_product.mp (sub (hL he))
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,(mem_filter.mp he).2⟩,hy⟩
      have sr : R ⊆ B ×ˢ Y := by
        intro e he
        obtain ⟨hx,hy⟩ := mem_product.mp (sub (hR he))
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,(mem_filter.mp he).2⟩,hy⟩
      have wa : ∀ x ∈ A, z ≤ x ∧ x < z + 2^d := by
        intro x hx
        obtain ⟨h,e⟩ := mem_filter.mp hx
        exact ⟨(width x h).1,e⟩
      have wb : ∀ x ∈ B, cut ≤ x ∧ x < cut + 2^d := by
        intro x hx
        obtain ⟨h,e⟩ := mem_filter.mp hx
        have := (width x h).2
        rw [Nat.pow_succ] at this
        exact ⟨le_of_not_gt e,by unfold cut; omega⟩
      have sep : ∀ e ∈ L, ∀ f ∈ R, e.1 < f.1 :=
        fun _ he _ hf => lt_of_lt_of_le (mem_filter.mp he).2 (le_of_not_gt (mem_filter.mp hf).2)
      have hx : A.card + B.card = X.card := card_filter_add_card_filter_not _
      have he : L.card + R.card = E.card := card_filter_add_card_filter_not _
      rw [← he]
      exact combine hx (alphabet_sum sl sr)
        (deeper z (unique_sub sl) wa (unique_avoid avoid hL R))
        (deeper cut (unique_sub sr) wb (unique_avoid avoid hR L))
        (smaller z ((shared_sub L R).trans sl) wa (shared_avoid avoid hL hR (.inl sep)))
        (smaller cut ((shared_sub R L).trans sr) wb (shared_avoid avoid hR hL
          (.inr fun f hf e he => sep e he f hf)))

end Word

/-- A fixed forbidden grid suffices for the logarithmic first-arrival bound. -/
theorem word_count {E : Edges} {X Y : Finset ℕ} {u r d : ℕ} (sub : E ⊆ X ×ˢ Y)
    (width : ∀ x ∈ X, x < 2^d) (avoid : Grid E u r → False) :
    E.card ≤ (X.card+Y.card)*((r+1)*(2*d+1)^u) :=
  Word.count_from 0 sub (fun x hx => ⟨Nat.zero_le _,by simpa using width x hx⟩) avoid

end LargeTransversals.Upper.Search.Form

end

section

noncomputable section

/-!
# First-arrival sparsity

The same bound holds for every selected set of receivers. The hypothesis
excluding a witness is discharged by the single-circuit and replay tests.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern

variable {z : Scene} {M : Edges} {X Y : Finset ℕ} {d μ : ℕ}

theorem initial_estimate (h : Distinct z X M d μ)
    (hinj : Set.InjOn z.detour (X : Set ℕ))
    (avoid : Witness z M true (2^d) → False) :
    Split.InitialEstimate X Y (incidences z M) (localFactor d) := by
  intro A B F subA _ sub ab sep
  apply word_count ab (fun x hx => h.range x (subA hx))
  intro g
  obtain ⟨R,clean,_⟩ := Actual.press widths h sub ab g id (monotone_id.monotoneOn _)
  have rank : ∀ i j, i < j → ∀ a b, z.detour (R.y i a) ≠ z.detour (R.y j b) := by
    intro i j hij a b he
    exact (R.rows i j hij a b).ne
      (hinj (h.send _ (R.hit i a)) (h.send _ (R.hit j b)) he)
  have test : Nonempty (Witness z M true (2^d)) := by
    apply Actual.make widths h R clean R.y (fun _ => rfl)
      (fun e => by contradiction) (fun e => by contradiction) (fun e => by contradiction) rank
    intro ι κ hi hk
    let S := R.select hi hk
    exact Split.turnInitial h S.rows (S.ordered h) S.hit
      (sep.mono S.coords_labels S.coords_blocks)
  exact test.elim avoid

theorem left_estimate (h : Distinct z X M d μ)
    (s : Sectors X z.parents)
    (hP : ∀ p ∈ X.biUnion z.parents, p < 2^d ∧ z.block p = p)
    (hinj : Set.InjOn z.detour ((X.biUnion z.parents : Finset ℕ) : Set ℕ))
    (avoid : Witness z M false (2^d) → False) :
    Split.LeftEstimate X Y (incidences z M) z.parents (reserve μ) (localFactor d) := by
  intro A B F P subA _ sub ab subset many sep sep'
  apply word_count ab (fun x hx => h.range x (subA hx))
  intro g
  obtain ⟨R,clean,aligned⟩ := Actual.press widths h sub ab g s.idx s.mono
  obtain ⟨p,hp,fresh,away⟩ := parents P z.prior R.y R.t
    (fun i a => h.prior _ (R.hit i a)) (fun i a => many _ (R.label i a))
  have elig (i a) : p i a ∈ z.parents (R.y i a) := subset _ (R.label i a) (hp i a)
  have member (i a) : p i a ∈ X.biUnion z.parents :=
    mem_biUnion.mpr ⟨_,subA (R.label i a),elig i a⟩
  have rank : ∀ i j, i < j → ∀ a b, z.detour (p i a) ≠ z.detour (p j b) := by
    intro i j hij a b he
    have hneq : (i,a) ≠ (j,b) := fun e => hij.ne (congrArg Prod.fst e)
    exact fresh.ne hneq (hinj (member i a) (member j b) he)
  have test : Nonempty (Witness z M false (2^d)) := by
    apply Actual.make widths h R clean p (fun e => by contradiction)
      (fun _ => elig) (fun _ => fresh) (fun _ => away) rank
    intro ι κ hi hk
    let S := R.select hi hk
    have subP : Split.coords (sample p ι κ) ⊆ A.biUnion P :=
      Split.coords_sub (fun i a => mem_biUnion.mpr
        ⟨_,R.label (ι i) (κ a),hp (ι i) (κ a)⟩)
    exact Split.turnLeft h hP s S.rows (S.ordered h) S.hit
      (fun i a => elig (ι i) (κ a)) (sep.mono S.coords_labels S.coords_blocks)
      (sep'.mono subP S.coords_blocks) (aligned.select hi κ)
  exact test.elim avoid

theorem estimate (z : Scene) (X : Finset ℕ) (M : Edges) (d μ : ℕ) (initial : Bool) :
    Estimate z X M d μ initial := by
  intro h ready avoid
  let Y := M.image fun e => z.block e.2
  have hY : ∀ y ∈ Y, y < 2^d := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact lt_of_le_of_lt (h.left _ he) (h.reach _ he)
  have sub : incidences z M ⊆ X ×ˢ Y := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨h.send a ha,mem_image_of_mem _ ha⟩
  have card : (incidences z M).card = M.card := card_image_of_injOn h.names
  rw [← card]
  cases initial with
  | true =>
    have bound := Split.initial sub h.range hY (initial_estimate h ready avoid)
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  | false =>
    change Nonempty (Sectors X z.parents) ∧ _ at ready
    obtain ⟨⟨s⟩,many,hP,hinj⟩ := ready
    have bound := Split.left sub h.range hY
      (fun x hx p hp => (hP p (mem_biUnion.mpr ⟨x,hx,hp⟩)).1)
      (show 0 < reserve μ from Nat.succ_pos _) many
      (left_estimate h s hP hinj avoid)
    apply bound.trans
    apply Nat.mul_le_mul_left
    unfold factor demand
    omega

end LargeTransversals.Upper.Search.Form

end

end

section

/-!
# Indices of the ordinary histories

There is one contact marker per selected row and, in a later generation,
one more marker per selected row for the connection from its parent.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern Inherit

abbrev Pin (initial : Bool) (p : Plan) :=
  {u : Bool × Entry // u.2 ∈ p.chosen ∧ (u.1 = true → initial = false)}

variable {initial rev : Bool} {p : Plan} {z : Scene} {M : Edges} {N : ℕ}
    {X : Finset ℕ} {d μ n g : ℕ} {current older : ℕ → Band}

namespace Pin

def now (initial : Bool) (e : Entry) (h : e ∈ p.chosen) : Pin initial p :=
  ⟨(false,e),h,fun he => by contradiction⟩

def prev (e : Entry) (h : e ∈ p.chosen) (old : initial = false) : Pin initial p :=
  ⟨(true,e),h,fun _ => old⟩

theorem cases {R : Pin initial p → Prop} (i : Pin initial p)
    (main : ∀ e h, R (now initial e h))
    (parent : ∀ e h hi, R (prev e h hi)) : R i := by
  rcases i with ⟨⟨b,e⟩,he,hi⟩
  cases b
  · exact main e he
  · exact parent e he (hi rfl)

def letter (i : Pin initial p) : ℕ :=
  if i.1.1 then 6+i.1.2.1.val else i.1.2.1.val

theorem letter_small (i : Pin initial p) : i.letter < 12 := by
  unfold letter
  split <;> omega

theorem letter_unique (v : p.Valid) : Function.Injective (letter (initial := initial) (p := p)) := by
  intro i j e
  have hi := i.1.2.1.isLt
  have hj := j.1.2.1.isLt
  unfold letter at e
  have eq : i.1.1 = j.1.1 ∧ i.1.2.1.val = j.1.2.1.val := by
    cases ha : i.1.1 <;> cases hb : j.1.1 <;> simp [ha,hb] at e ⊢ <;> omega
  exact Subtype.ext (Prod.ext eq.1 (v.row_inj i.2.1 j.2.1 (Fin.ext eq.2)))

def origin (w : Witness z M initial N) (i : Pin initial p) : ℕ :=
  if i.1.1 then atEntry w.p i.1.2 else atEntry w.y i.1.2

def endAt (w : Witness z M initial N) (i : Pin initial p) : ℕ :=
  if i.1.1 then atEntry w.y i.1.2 else atEntry w.t i.1.2

def band (w : Witness z M initial N) (current older : ℕ → Band)
    (rev : Bool) (n : ℕ) (i : Pin initial p) : Band :=
  reflectBand rev n ((if i.1.1 then older else current) (i.origin w))

def zone {V : Type*} (w : Witness z M initial N) (area past : ℕ → Finset V)
    (i : Pin initial p) : Finset V :=
  (if i.1.1 then past else area) (i.origin w)

end Pin

variable (w : Witness z M initial N)

theorem Witness.label_mem (h : Distinct z X M d μ) (e : Entry) : atEntry w.y e ∈ X :=
  h.send _ (w.hit e.1 e.2)

theorem Witness.parent_mem (h : Distinct z X M d μ) (old : initial = false)
    (e : Entry) : atEntry w.p e ∈ X.biUnion z.parents :=
  mem_biUnion.mpr ⟨_,w.label_mem h e,w.eligible old e.1 e.2⟩

theorem Witness.pool_mem (h : Distinct z X M d μ) :
    Split.coords w.p ⊆ pool z X initial := by
  apply Split.coords_sub
  intro i a
  cases initial with
  | false => exact w.parent_mem h rfl (i,a)
  | true =>
    rw [w.base rfl]
    exact w.label_mem h (i,a)

theorem Witness.labels_ne {e f : Entry} (v : p.Valid) (he : e ∈ p.chosen)
    (hf : f ∈ p.chosen) (ne : e ≠ f) : atEntry w.y e ≠ atEntry w.y f := by
  have nr : e.1 ≠ f.1 := fun h => ne (v.row_inj he hf h)
  rcases lt_or_gt_of_ne nr with lt | lt
  · exact (w.rows _ _ lt e.2 f.2).ne
  · exact (w.rows _ _ lt f.2 e.2).ne'

theorem Witness.outside (h : Distinct z X M d μ)
    (ge : Shape.Geometry z X M initial n g current older) (e : Entry) :
    atEntry w.t e ∉ (current (atEntry w.y e)).points :=
  fun inBand => w.away e.1 e.1 e.2 e.2
    (ge.record _ (w.hit _ _) _ (w.label_mem h e) inBand)

theorem reflect_directed (b : Band) (rev : Bool) (hn : b.hi ≤ n)
    {fw : Bool} (dir : b.Directed fw) :
    ∃ forward, (reflectBand rev n b).Directed forward := by
  cases rev
  · exact ⟨fw,dir⟩
  · refine ⟨!fw,?_⟩
    cases fw <;> simp [reflectBand,Pattern.flip,Band.Directed] at dir ⊢ <;>
      unfold Band.hi at hn <;> omega

theorem reflect_outside (b : Band) (rev : Bool) (hn : b.hi ≤ n)
    {x : ℕ} (hx : x ≤ n) (off : x ∉ b.points) :
    Pattern.flip rev n x ∉ (reflectBand rev n b).points := by
  cases rev <;>
    simp only [reflectBand,Pattern.flip,ite_true,Bool.false_eq_true,ite_false,
      Band.points,mem_Icc,Band.lo,Band.hi] at * <;> omega

theorem Pin.directed (h : Distinct z X M d μ)
    (ge : Shape.Geometry z X M initial n g current older) (rev : Bool) (i : Pin initial p) :
    ∃ forward, (i.band w current older rev n).Directed forward := by
  apply Pin.cases i
  · intro e _
    exact reflect_directed _ rev (ge.active.within _ (w.label_mem h e))
      (ge.active.directed _ (w.label_mem h e))
  · intro e _ hi
    exact reflect_directed _ rev ((ge.past hi).within _ (w.parent_mem h hi e))
      ((ge.past hi).directed _ (w.parent_mem h hi e))

theorem Pin.root_eq (h : Distinct z X M d μ)
    (ge : Shape.Geometry z X M initial n g current older) (i : Pin initial p) :
    (i.band w current older rev n).root = Pattern.flip rev n (i.origin w) := by
  apply Pin.cases i
  · intro e _
    exact congrArg (Pattern.flip rev n) (ge.active.root _ (w.label_mem h e))
  · intro e _ hi
    exact congrArg (Pattern.flip rev n) ((ge.past hi).root _ (w.parent_mem h hi e))

end LargeTransversals.Upper.Search.Form

end

section

/-!
# Locations of the selected markers

All assertions are on the original open track, with the test coordinates
possibly reflected. The exceptional positions of the current list of cuts
are exactly the bases, free ends, and stops used below.
-/

namespace LargeTransversals.Upper.Search.Form

open Finset Pattern Inherit

variable {initial rev : Bool} {p : Plan} {z : Scene} {M : Edges} {d μ n g : ℕ}
    {X : Finset ℕ} {current older : ℕ → Band}
    {w : Witness z M initial (2^d)}

theorem Witness.not_initial (old : initial = false) : w.l ≠ .initial :=
  fun e => Bool.false_ne_true (old.symm.trans (w.kind.mp e))

theorem Witness.old (later : w.l ≠ .initial) : initial = false :=
  Bool.eq_false_iff.mpr (fun e => later (w.kind.mpr e))

namespace Pin

variable (s : Shape.Cuts w p n g (Shape.ports current w.y) (Shape.ports older w.p))

theorem incident (i : Pin initial p) :
    Splice.port (flipSites rev n s.cs) i.letter (i.band w current older rev n).port ∧
    Splice.port (flipSites rev n s.cs) i.letter (Pattern.flip rev n (i.endAt w)) := by
  apply Pin.cases i
  · intro e he
    exact ⟨s.port_flip.mpr ⟨e,he,.inl ⟨rfl,.inl rfl⟩⟩,
      s.port_flip.mpr ⟨e,he,.inl ⟨rfl,.inr rfl⟩⟩⟩
  · intro e he old
    exact ⟨s.port_flip.mpr ⟨e,he,.inr (.inl ⟨w.not_initial old,rfl,.inr rfl⟩)⟩,
      s.port_flip.mpr ⟨e,he,.inr (.inl ⟨w.not_initial old,rfl,.inl rfl⟩)⟩⟩

theorem complete {a x : ℕ} (lt : a < 12) (at_port : Splice.port (flipSites rev n s.cs) a x) :
    ∃ i : Pin initial p, a = i.letter := by
  obtain ⟨e,he,h⟩ := s.port_flip.mp at_port
  rcases h with ⟨h,_⟩ | ⟨hl,h,_⟩ | ⟨h,_⟩
  · exact ⟨now initial e he,h⟩
  · exact ⟨prev e he (w.old hl),h⟩
  · unfold Plan.detour at h
    omega

theorem ends (h : Distinct z X M d μ) (ge : Shape.Geometry z X M initial n g current older)
    {a x : ℕ} (at_port : Splice.port (flipSites rev n s.cs) a x) :
    ∃ i : Pin initial p, x = (i.band w current older rev n).root ∨
      x = (i.band w current older rev n).port ∨ x = Pattern.flip rev n (i.endAt w) := by
  obtain ⟨e,he,hx⟩ := s.port_flip.mp at_port
  rcases hx with ⟨_,hp | hp⟩ | ⟨hl,_,hp | hp⟩ | ⟨_,hp⟩
  · exact ⟨now initial e he,.inr (.inl hp)⟩
  · exact ⟨now initial e he,.inr (.inr hp)⟩
  · exact ⟨prev e he (w.old hl),.inr (.inr hp)⟩
  · exact ⟨prev e he (w.old hl),.inr (.inl hp)⟩
  · by_cases hi : initial = true
    · refine ⟨now initial e he,.inl ?_⟩
      rw [Pin.root_eq w h ge]
      rw [w.base hi] at hp
      exact hp
    · refine ⟨prev e he (Bool.eq_false_iff.mpr hi),.inl ?_⟩
      rw [Pin.root_eq w h ge]
      exact hp

private theorem flip_gap {x y : ℕ} {cs : List Splice.Cut}
    (h : ∃ c ∈ cs, (c.lo = x ∧ c.hi = y) ∨ (c.lo = y ∧ c.hi = x)) :
    ∃ c ∈ flipSites rev n cs,
      (c.lo = Pattern.flip rev n x ∧ c.hi = Pattern.flip rev n y) ∨
      (c.lo = Pattern.flip rev n y ∧ c.hi = Pattern.flip rev n x) := by
  cases rev
  · exact h
  · obtain ⟨c,hc,e⟩ := h
    refine ⟨c.flip n,Splice.mem_mirror.mpr ⟨_,hc,rfl⟩,?_⟩
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,rfl⟩

theorem gaps (h : Distinct z X M d μ) (ge : Shape.Geometry z X M initial n g current older)
    (i : Pin initial p) :
    ∃ c ∈ flipSites rev n s.cs,
      (c.lo = (i.band w current older rev n).root ∧ c.hi = (i.band w current older rev n).port) ∨
      (c.lo = (i.band w current older rev n).port ∧ c.hi = (i.band w current older rev n).root) := by
  have v := Plan.Good.toValid s.good
  rw [Pin.root_eq w h ge]
  apply Pin.cases i
  · intro e he
    apply flip_gap (x := atEntry w.y e) (y := (current (atEntry w.y e)).port)
    by_cases init : w.l = .initial
    · have hr : Cut.root e ∈ p.cuts w.l := (v.mem_iff _ _).mpr ⟨init,he⟩
      exact ⟨_,s.mem_iff.mpr ⟨_,hr,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    · have hr : Cut.gate e ∈ p.cuts w.l := (v.mem_iff _ _).mpr ⟨init,he⟩
      exact ⟨_,s.mem_iff.mpr ⟨_,hr,rfl⟩,.inr ⟨rfl,rfl⟩⟩
  · intro e he old
    apply flip_gap (x := atEntry w.p e) (y := (older (atEntry w.p e)).port)
    have hr : Cut.parent e ∈ p.cuts w.l := (v.mem_iff _ _).mpr ⟨w.not_initial old,he⟩
    exact ⟨_,s.mem_iff.mpr ⟨_,hr,rfl⟩,.inl ⟨rfl,rfl⟩⟩

end Pin
end LargeTransversals.Upper.Search.Form

end
