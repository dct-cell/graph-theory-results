module

public import LPTLCT.Upper.Search.ArrivalGrid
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
  apply word_count (u := 40) (r := 2) ab (fun x hx => h.range x (subA hx))
  exact fun g => (Actual.witness h sub ab sep g hinj).elim avoid

theorem estimate (z : Scene) (X : Finset ℕ) (M : Edges) (d μ : ℕ) :
    Estimate z X M d μ true := by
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
  exact Split.initial sub h.range hY (initial_estimate h ready avoid)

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
