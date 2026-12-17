module

public import LPTLCT.Upper.Rail.Cells

@[expose] public section

section

noncomputable section

namespace PolyRail
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ}
    {z : I × Fin h → ℕ}

/-- Only the labels of the specified boxes matter. Connectedness is
expressed by propagation of any predicate across a box. -/
def Linked {A B : Type} (P : Finset B) (f : B → Finset A) (x y : A) : Prop :=
  ∀ C : A → Prop, (∀ b ∈ P, ∀ i ∈ f b, ∀ j ∈ f b, C i → C j) → C x → C y

def ThinBound : Prop :=
  ∀ {A B R : Type} [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (D : Finset A) (P : Finset B) (f : B → Finset A) (c : B → R) (L : ℕ),
    D.card ≤ 2^L → (∀ b ∈ P, f b ⊆ D) →
    (∀ b ∈ P, ∀ b' ∈ P, c b = c b' → b ≠ b' → Disjoint (f b) (f b')) →
    (∀ b ∈ P, ∀ i ∈ f b, ∀ j ∈ f b, i ≠ j →
      ¬Linked (P.filter fun b' => c b' ≠ c b) f i j) →
    ∑ b ∈ P, (f b).card ≤ P.card + L * D.card

/-- Use at most four times the maximum degree in colors and thin
the incidence relation to one box per color at each label. -/
structure Painting (T : Table z L d) where
  color : I → Fin (4*d)
  f : Box I → Finset I
  sub : ∀ b ∈ T.boxes, f b ⊆ b.2
  split : ∀ b ∈ T.boxes, ∀ b' ∈ T.boxes, color b.1 = color b'.1 →
    b ≠ b' → Disjoint (f b) (f b')
  mass : d*T.boxes.card ≤ 2 * ∑ b ∈ T.boxes, (f b).card

def Paint : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ},
    0 < d → ∀ T : Table z L d, Nonempty (Painting T)

/-- An alternating path starting and ending with labels. -/
structure Arc (P : Finset (Box I)) (f : Box I → Finset I) (x y : I) where
  n : ℕ
  v : ℕ → I
  e : ℕ → Box I
  first : v 0 = x
  last : v n = y
  labels_inj : Set.InjOn v (↑(Iic n) : Set ℕ)
  boxes_inj : Set.InjOn e (↑(Iio n) : Set ℕ)
  step : ∀ r < n, e r ∈ P ∧ v r ∈ f (e r) ∧ v (r+1) ∈ f (e r)

def FindArc : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Finset (Box I))
    (f : Box I → Finset I) (x y : I), Linked P f x y → Nonempty (Arc P f x y)

/-- A collection of disjoint cycles with one exposed box per cycle.
We use only the propagation and counting consequences of this condition. -/
structure Pack (V : Finset I) (f : Box I → Finset I) where
  tags : Finset I
  boxes : Finset (Box I)
  port : I → Fin 2 → Box I
  size : boxes.card = tags.card
  incident : ∀ i ∈ tags, ∀ a, port i a ∈ boxes ∧ i ∈ f (port i a)
  inj : ∀ i ∈ tags, Function.Injective (port i)
  two : ∀ b ∈ boxes, (tags.filter fun i => ∃ a, port i a = b).card = 2
  flat : ∀ C : I → Prop,
    (∀ i ∈ tags, ∀ j ∈ tags, ∀ a a', port i a = port j a' →
      (port i a).1 ∉ V → C i → C j) →
    ∀ i ∈ tags, ∀ j ∈ tags, ∀ a a', port i a = port j a' → C i → C j
  reaches : ∀ C : I → Prop,
    (∀ i ∈ tags, ∀ a, (port i a).1 ∈ V → C i) →
    (∀ i ∈ tags, ∀ j ∈ tags, ∀ a a', port i a = port j a' →
      (port i a).1 ∉ V → C i → C j) →
    ∀ i ∈ tags, C i

def MakePack : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {P : Finset (Box I)}
    {f : Box I → Finset I} {x y : I} (V : Finset I)
    (_outside : ∀ b ∈ P, b.1 ∉ V) (b : Box I) (_inside : b.1 ∈ V)
    (_hx : x ∈ f b) (_hy : y ∈ f b) (_ne : x ≠ y), Arc P f x y →
    ∃ p : Pack V f, p.tags.Nonempty ∧ p.boxes ⊆ insert b P

end PolyRail

end

end

section

noncomputable section

/-! # Unions of disjoint systems of detours -/

namespace PolyRail.Pack
open Finset

variable {I : Type} [DecidableEq I] {V : Finset I}
    {f g : Box I → Finset I}

def empty (V : Finset I) (f : Box I → Finset I) : Pack V f where
  tags := ∅
  boxes := ∅
  port := fun i _ => (i,∅)
  size := rfl
  incident := by simp
  inj := by simp
  two := by simp
  flat := by simp
  reaches := by simp

def enlarge (p : Pack V g) (inc : ∀ b ∈ p.boxes, g b ⊆ f b) : Pack V f where
  tags := p.tags
  boxes := p.boxes
  port := p.port
  size := p.size
  incident i hi a :=
    ⟨(p.incident i hi a).1,inc _ (p.incident i hi a).1 (p.incident i hi a).2⟩
  inj := p.inj
  two := p.two
  flat := p.flat
  reaches := p.reaches

variable (p q : Pack V f)

def choice (i : I) := if i ∈ p.tags then p.port i else q.port i

theorem left {i : I} (hi : i ∈ p.tags) : p.choice q i = p.port i := ite_eq_left hi

theorem right (dj : Disjoint p.tags q.tags) {i : I} (hi : i ∈ q.tags) :
    p.choice q i = q.port i := ite_eq_right (fun h => disjoint_left.mp dj h hi)

theorem separate (dj : Disjoint p.tags q.tags) (db : Disjoint p.boxes q.boxes)
    {i j : I} (hi : i ∈ p.tags) (hj : j ∈ q.tags) (a b : Fin 2) :
    p.choice q i a ≠ p.choice q j b := by
  rw [p.left q hi,p.right q dj hj]
  intro eq
  exact disjoint_left.mp db (p.incident i hi a).1 (eq.symm ▸ (q.incident j hj b).1)

/-- The two supports and the two sets of marks are disjoint. Color
propagation on the union can be verified one component at a time. -/
def merge (dj : Disjoint p.tags q.tags) (db : Disjoint p.boxes q.boxes) : Pack V f where
  tags := p.tags ∪ q.tags
  boxes := p.boxes ∪ q.boxes
  port := p.choice q
  size := by rw [card_union_of_disjoint dj,card_union_of_disjoint db,p.size,q.size]
  incident := by
    intro i hi a
    rcases mem_union.mp hi with h | h
    · rw [p.left q h]
      exact ⟨mem_union_left _ (p.incident i h a).1, (p.incident i h a).2⟩
    · rw [p.right q dj h]
      exact ⟨mem_union_right _ (q.incident i h a).1, (q.incident i h a).2⟩
  inj := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · rw [p.left q h]
      exact p.inj i h
    · rw [p.right q dj h]
      exact q.inj i h
  two := by
    intro b hb
    rcases mem_union.mp hb with h | h
    · refine Eq.trans ?_ (p.two b h)
      congr 1
      ext i
      simp only [mem_filter,mem_union]
      by_cases hi : i ∈ p.tags
      · rw [p.left q hi]
        simp [hi]
      · simp only [hi, false_or,false_and,iff_false]
        rintro ⟨h',a,eq⟩
        rw [p.right q dj h'] at eq
        exact disjoint_left.mp db h (eq ▸ (q.incident i h' a).1)
    · refine Eq.trans ?_ (q.two b h)
      congr 1
      ext i
      simp only [mem_filter,mem_union]
      by_cases hi : i ∈ q.tags
      · rw [p.right q dj hi]
        simp [hi]
      · simp only [hi, or_false,false_and,iff_false]
        rintro ⟨h',a,eq⟩
        rw [p.left q h'] at eq
        exact disjoint_left.mp db (eq ▸ (p.incident i h' a).1) h
  flat := by
    intro C step i hi j hj a b eq v
    rcases mem_union.mp hi with h | h <;> rcases mem_union.mp hj with e | e
    · apply p.flat C _ i h j e a b _ v
      · intro x hx y hy s t
        have act := step x (mem_union_left _ hx) y (mem_union_left _ hy) s t
        rwa [p.left q hx,p.left q hy] at act
      · rwa [p.left q h,p.left q e] at eq
    · exact (p.separate q dj db h e a b eq).elim
    · exact (p.separate q dj db e h b a eq.symm).elim
    · apply q.flat C _ i h j e a b _ v
      · intro x hx y hy s t
        have act := step x (mem_union_right _ hx) y (mem_union_right _ hy) s t
        rwa [p.right q dj hx,p.right q dj hy] at act
      · rwa [p.right q dj h,p.right q dj e] at eq
  reaches := by
    intro C atEnd step i hi
    rcases mem_union.mp hi with h | h
    · apply p.reaches C _ _ i h
      · intro x hx a
        have act := atEnd x (mem_union_left _ hx) a
        rwa [p.left q hx] at act
      · intro x hx y hy s t
        have act := step x (mem_union_left _ hx) y (mem_union_left _ hy) s t
        rwa [p.left q hx,p.left q hy] at act
    · apply q.reaches C _ _ i h
      · intro x hx a
        have act := atEnd x (mem_union_right _ hx) a
        rwa [p.right q dj hx] at act
      · intro x hx y hy s t
        have act := step x (mem_union_right _ hx) y (mem_union_right _ hy) s t
        rwa [p.right q dj hx,p.right q dj hy] at act

theorem maximum [Fintype I] (V : Finset I) (f : Box I → Finset I) (B : Finset (Box I)) :
    ∃ p : Pack V f, p.boxes ⊆ B ∧
      ∀ q : Pack V f, q.boxes ⊆ B → Disjoint p.tags q.tags →
        Disjoint p.boxes q.boxes → ¬ q.tags.Nonempty := by
  classical
  let Z := univ.filter fun S : Finset I => ∃ p : Pack V f, p.tags = S ∧ p.boxes ⊆ B
  have ne : Z.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty V f,rfl,empty_subset B⟩⟩
  obtain ⟨S,hS,top⟩ := exists_max_image Z card ne
  obtain ⟨p,rfl,hp⟩ := (mem_filter.mp hS).2
  refine ⟨p,hp,fun q hq dj db live => ?_⟩
  have good : (p.merge q dj db).tags ∈ Z :=
    mem_filter.mpr ⟨mem_univ _,p.merge q dj db,rfl,union_subset hp hq⟩
  have size : (p.tags ∪ q.tags).card ≤ p.tags.card := top _ good
  rw [card_union_of_disjoint dj] at size
  have := card_pos.mpr live
  omega

end PolyRail.Pack

end

end

section

noncomputable section

namespace PolyRail
open Finset

variable {I : Type}

/-- An alternating chain, before discarding repetitions. -/
private def ChainAt (P : Finset (Box I)) (f : Box I → Finset I) (x y : I) (n : ℕ) : Prop :=
  ∃ (v : ℕ → I) (e : ℕ → Box I), v 0 = x ∧ v n = y ∧
    ∀ r < n, e r ∈ P ∧ v r ∈ f (e r) ∧ v (r+1) ∈ f (e r)

private theorem chain_extend {P : Finset (Box I)} {f : Box I → Finset I}
    {x i j : I} {n : ℕ} {b : Box I} (c : ChainAt P f x i n)
    (hb : b ∈ P) (hi : i ∈ f b) (hj : j ∈ f b) : ChainAt P f x j (n+1) := by
  obtain ⟨v,e,hfirst,hlast,step⟩ := c
  refine ⟨fun t => if t ≤ n then v t else j, fun t => if t < n then e t else b,
    by simpa using hfirst, by simp, ?_⟩
  intro r hr
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h|rfl
  · simpa only [ite_eq_left h, ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] using step r h
  · simpa [hlast] using And.intro hb (And.intro hi hj)

/-- Propagate reachability through boxes and take a shortest chain.
Each prefix is shortest. Repeated labels would shorten a prefix, as
would entering a repeated box at its first visit and exiting at its last. -/
theorem findArc : FindArc := by
  classical
  intro I _ _ P f x y linked
  have exists_chain : ∃ n, ChainAt P f x y n := by
    apply linked (fun i => ∃ n, ChainAt P f x i n)
    · rintro b hb i hi j hj ⟨n,c⟩
      exact ⟨n+1, chain_extend c hb hi hj⟩
    · exact ⟨0, fun _ => x, fun _ => (x, ∅), rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let n := Nat.find exists_chain
  obtain ⟨v,e,hfirst,hlast,step⟩ : ChainAt P f x y n := Nat.find_spec exists_chain
  have pre (i : ℕ) (hi : i ≤ n) : ChainAt P f x (v i) i :=
    ⟨v,e,hfirst,rfl,fun r hr => step r (hr.trans_le hi)⟩
  have shortest (i : ℕ) (hi : i ≤ n) : ∀ m, ChainAt P f x (v i) m → i ≤ m := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [hlast]
      exact fun _ h => Nat.find_min' exists_chain h
    | of_succ i hi ih =>
      intro m c
      obtain ⟨hb,ha,hj⟩ := step i hi
      exact Nat.le_of_succ_le_succ (ih _ (chain_extend c hb ha hj))
  have label_le (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (h : v i = v j) : i ≤ j := by
    apply shortest i hi j
    rw [h]
    exact pre j hj
  have box_le (i j : ℕ) (hi : i < n) (hj : j < n) (h : e i = e j) : i ≤ j := by
    obtain ⟨hb,_,ha⟩ := step i hi
    have hv : v j ∈ f (e i) := h.symm ▸ (step j hj).2.1
    exact Nat.le_of_succ_le_succ
      (shortest (i+1) hi (j+1) (chain_extend (pre j hj.le) hb hv ha))
  refine ⟨⟨n,v,e,hfirst,hlast,?_,?_,step⟩⟩
  · intro i hi j hj eq
    exact le_antisymm (label_le i j (mem_Iic.mp hi) (mem_Iic.mp hj) eq)
      (label_le j i (mem_Iic.mp hj) (mem_Iic.mp hi) eq.symm)
  · intro i hi j hj eq
    exact le_antisymm (box_le i j (mem_Iio.mp hi) (mem_Iio.mp hj) eq)
      (box_le j i (mem_Iio.mp hj) (mem_Iio.mp hi) eq.symm)

end PolyRail

end

end

section

noncomputable section

namespace PolyRail
open Finset

/-! ## Closing one arc

Index the outgoing boxes by the same positions as the labels. The last
outgoing box is the exposed box. Removing it leaves the entire arc, so
propagation through the unexposed boxes makes a predicate constant. -/

namespace Arc

variable {I : Type} [DecidableEq I] {P : Finset (Box I)}
    {f : Box I → Finset I} {x y : I}

private def succAt (n r : ℕ) := if r < n then r+1 else 0
private def predAt (n r : ℕ) := if r = 0 then n else r-1

private theorem pred_le {n r : ℕ} (hr : r ≤ n) : predAt n r ≤ n := by
  unfold predAt
  split <;> omega

private theorem succ_le {n r : ℕ} : succAt n r ≤ n := by
  unfold succAt
  split <;> omega

private theorem pred_succ {n r : ℕ} (hr : r ≤ n) : predAt n (succAt n r) = r := by
  by_cases h : r < n
  · simp [predAt, succAt, h]
  · simp [predAt, succAt, le_antisymm hr (le_of_not_gt h)]

private theorem succ_pred {n r : ℕ} (hr : r ≤ n) : succAt n (predAt n r) = r := by
  unfold succAt predAt
  split_ifs <;> omega

private theorem succ_ne {n r : ℕ} (hn : 0 < n) : succAt n r ≠ r := by
  unfold succAt
  split <;> omega

omit [DecidableEq I] in
/-- Extend the outgoing and incoming ports to unused labels. -/
private theorem ports (A : Arc P f x y) (e : ℕ → Box I) :
    ∃ port : I → Fin 2 → Box I, ∀ r ≤ A.n,
      port (A.v r) 0 = e r ∧ port (A.v r) 1 = e (predAt A.n r) := by
  let label (r : ↥(Iic A.n)) := A.v r.val
  have inj : Function.Injective label :=
    fun i j eq => Subtype.ext (A.labels_inj i.property j.property eq)
  let atIndex (r : ↥(Iic A.n)) (u : Fin 2) := if u = 0 then e r.val else e (predAt A.n r.val)
  let unused (i : I) (_ : Fin 2) : Box I := (i, ∅)
  refine ⟨Function.extend label atIndex unused, ?_⟩
  intro r hr
  have eq := inj.extend_apply atIndex unused ⟨r, mem_Iic.mpr hr⟩
  change Function.extend label atIndex unused (A.v r) = _ at eq
  rw [eq]
  simp [atIndex]

/-- Each label meets the incoming and outgoing box. Exactly the two
adjacent labels meet a specified box. -/
private theorem two_ports (A : Arc P f x y) (hn : 0 < A.n)
    (e : ℕ → Box I) (inj : Set.InjOn e (↑(Iic A.n) : Set ℕ))
    (port : I → Fin 2 → Box I) (hp : ∀ r ≤ A.n,
      port (A.v r) 0 = e r ∧ port (A.v r) 1 = e (predAt A.n r))
    (b : Box I) (hb : b ∈ (Iic A.n).image e) :
    (((Iic A.n).image A.v).filter fun i => ∃ a, port i a = b).card = 2 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
  have h := mem_Iic.mp hr
  have hs : succAt A.n r ∈ Iic A.n := mem_Iic.mpr succ_le
  refine card_eq_two.mpr ⟨A.v r, A.v (succAt A.n r), ?_, ?_⟩
  · exact fun eq => succ_ne hn (A.labels_inj hs hr eq.symm)
  ext i
  rw [mem_filter, mem_insert, mem_singleton, Fin.exists_fin_two]
  constructor
  · rintro ⟨hi,hi'⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' := mem_Iic.mp hj
    rw [(hp j hj').1, (hp j hj').2] at hi'
    rcases hi' with eq|eq
    · exact Or.inl (congrArg A.v (inj hj hr eq))
    · have eq' := inj (mem_Iic.mpr (pred_le hj')) hr eq
      exact Or.inr (congrArg A.v (by rw [← eq', succ_pred hj']))
  · rintro (rfl|rfl)
    · exact ⟨mem_image_of_mem A.v hr, Or.inl (hp r h).1⟩
    · exact ⟨mem_image_of_mem A.v hs, Or.inr
        ((hp _ succ_le).2.trans (congrArg e (pred_succ h)))⟩

/-- Every label on the open arc has the same truth value as its start. -/
private theorem propagate (A : Arc P f x y) (V : Finset I)
    (outside : ∀ c ∈ P, c.1 ∉ V) (port : I → Fin 2 → Box I)
    (step : ∀ r < A.n, port (A.v r) 0 = A.e r ∧ port (A.v (r+1)) 1 = A.e r)
    (C : I → Prop)
    (pass : ∀ i ∈ (Iic A.n).image A.v, ∀ j ∈ (Iic A.n).image A.v, ∀ a a',
      port i a = port j a' → (port i a).1 ∉ V → C i → C j) :
    ∀ i ∈ (Iic A.n).image A.v, C i ↔ C (A.v 0) := by
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
  clear hi
  replace hr := mem_Iic.mp hr
  induction r with
  | zero => exact Iff.rfl
  | succ r ih =>
    have lt : r < A.n := hr
    have h₀ := mem_image_of_mem A.v (mem_Iic.mpr lt.le)
    have h₁ := mem_image_of_mem A.v (mem_Iic.mpr hr)
    obtain ⟨p₀,p₁⟩ := step r lt
    have eq := p₀.trans p₁.symm
    have out := outside _ (A.step r lt).1
    refine Iff.trans ?_ (ih lt.le)
    exact ⟨pass _ h₁ _ h₀ 1 0 eq.symm (by rwa [p₁]),
           pass _ h₀ _ h₁ 0 1 eq (by rwa [p₀])⟩

end Arc

open Arc in
/-- Close the simple arc by the single exposed box. -/
theorem makePack : MakePack := by
  intro I _ _ P f x y V outside b inside hx hy ne A
  have hn : 0 < A.n := by
    by_contra! h
    have h' := A.last
    rw [Nat.eq_zero_of_le_zero h, A.first] at h'
    exact ne h'
  let e (r : ℕ) := if r < A.n then A.e r else b
  have edge (r : ℕ) (hr : r < A.n) : e r = A.e r := by simp [e, hr]
  have close : e A.n = b := by simp [e]
  have fresh (r : ℕ) (hr : r < A.n) : e r ≠ b := by
    rw [edge r hr]
    exact fun eq => outside b (eq ▸ (A.step r hr).1) inside
  have inj : Set.InjOn e (↑(Iic A.n) : Set ℕ) := by
    intro r hr j hj eq
    rcases (mem_Iic.mp hr).eq_or_lt with rfl'|hr'
    · subst r
      rcases (mem_Iic.mp hj).eq_or_lt with rfl'|hj'
      · exact rfl'.symm
      · exact (fresh j hj' (eq.symm.trans close)).elim
    rcases (mem_Iic.mp hj).eq_or_lt with rfl'|hj'
    · subst j
      exact (fresh r hr' (eq.trans close)).elim
    rw [edge r hr',edge j hj'] at eq
    exact A.boxes_inj (mem_Iio.mpr hr') (mem_Iio.mpr hj') eq
  have meet (r : ℕ) (hr : r ≤ A.n) :
      A.v r ∈ f (e r) ∧ A.v (succAt A.n r) ∈ f (e r) := by
    rcases hr.eq_or_lt with eq|lt
    · subst r
      simpa [close, succAt, A.last, A.first] using And.intro hy hx
    · simpa [edge r lt, succAt, lt] using (A.step r lt).2
  obtain ⟨port,hp⟩ := A.ports e
  have step (r : ℕ) (hr : r < A.n) :
      port (A.v r) 0 = A.e r ∧ port (A.v (r+1)) 1 = A.e r := by
    rw [(hp r hr.le).1, (hp (r+1) hr).2]
    simp [predAt,edge r hr]
  have start : A.v 0 ∈ (Iic A.n).image A.v :=
    mem_image_of_mem _ (mem_Iic.mpr (Nat.zero_le _))
  refine ⟨{
    tags := (Iic A.n).image A.v
    boxes := (Iic A.n).image e
    port := port
    size := (card_image_of_injOn inj).trans (card_image_of_injOn A.labels_inj).symm
    incident := ?_
    inj := ?_
    two := A.two_ports hn e inj port hp
    flat := ?_
    reaches := ?_
  }, ⟨_, start⟩, ?_⟩
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    have h := mem_Iic.mp hr
    rw [Fin.forall_fin_two, (hp r h).1, (hp r h).2]
    refine ⟨⟨mem_image_of_mem e hr, (meet r h).1⟩, mem_image_of_mem e
      (mem_Iic.mpr (pred_le h)), ?_⟩
    simpa only [succ_pred h] using (meet _ (pred_le h)).2
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    have h := mem_Iic.mp hr
    have diff : port (A.v r) 0 ≠ port (A.v r) 1 := by
      rw [(hp r h).1, (hp r h).2]
      intro eq
      have er := inj hr (mem_Iic.mpr (pred_le h)) eq
      exact succ_ne hn (congrArg (succAt A.n) er |>.trans (succ_pred h))
    intro a a' eq
    fin_cases a <;> fin_cases a' <;> first | rfl | exact (diff eq).elim | exact (diff eq.symm).elim
  · intro C pass i hi j hj _ _ _ h
    have const := A.propagate V outside port step C pass
    exact (const j hj).mpr ((const i hi).mp h)
  · intro C seed pass i hi
    apply (A.propagate V outside port step C pass i hi).mpr
    apply seed _ start 1
    rw [(hp 0 (Nat.zero_le _)).2]
    simpa [predAt, close] using inside
  · intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    rcases (mem_Iic.mp hr).eq_or_lt with eq|lt
    · subst r
      exact mem_insert.mpr (Or.inl close)
    · rw [edge _ lt]
      exact mem_insert_of_mem (A.step _ lt).1

end PolyRail

end

end

section

noncomputable section

namespace PolyRail
open Finset

variable {I : Type} {d : ℕ}

namespace Painting

/-- Averaging over the color of a *single* jump. Each label has at
most `d` forbidden colors, even if it occurs in several other jumps. -/
private theorem choose_color (hd : 0 < d) (P : Finset (Box I))
    (bad : I → Finset (Fin (4*d)))
    (few : ∀ b ∈ P, ∀ i ∈ b.2, (bad i).card ≤ d) :
    ∃ c : Fin (4*d), (∑ b ∈ P, b.2.card) ≤
      ∑ b ∈ P, 2 * (b.2.filter fun i => c ∉ bad i).card := by
  have bound : (∑ _ : Fin (4*d), ∑ b ∈ P, b.2.card) ≤
      ∑ c : Fin (4*d), ∑ b ∈ P, 2 * (b.2.filter fun i => c ∉ bad i).card := by
    calc
      _ = ∑ b ∈ P, ∑ _ : Fin (4*d), b.2.card := sum_comm
      _ ≤ ∑ b ∈ P, ∑ c : Fin (4*d), 2 * (b.2.filter fun i => c ∉ bad i).card := by
        apply sum_le_sum
        intro b hb
        calc
          _ = ∑ i ∈ b.2, ∑ _ : Fin (4*d), (1 : ℕ) := by
            rw [sum_comm]
            simp
          _ ≤ ∑ i ∈ b.2, ∑ c : Fin (4*d), 2 * (if c ∉ bad i then 1 else 0) := by
            apply sum_le_sum
            intro i hi
            rw [← mul_sum, ← card_filter]
            have hcard := card_filter_add_card_filter_not (s := univ) (fun c => c ∈ bad i)
            simp only [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_fin] at hcard
            have := few b hb i hi
            simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin]
            omega
          _ = _ := by
            rw [sum_comm]
            simp only [← mul_sum, ← card_filter]
      _ = _ := sum_comm
  have nonempty : (univ : Finset (Fin (4*d))).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le nonempty bound
  exact ⟨c, hc⟩

variable [Fintype I] [DecidableEq I] {h L : ℕ} {z : I × Fin h → ℕ}

/-- Maintain the lower bound separately at each processed jump.
A new box never displaces an incidence already retained. -/
private theorem greedy (hd : 0 < d) (T : Table z L d) (S : Finset I) :
    ∃ (color : I → Fin (4*d)) (f : Box I → Finset I),
      (∀ b ∈ T.boxes, f b ⊆ b.2) ∧
      (∀ b ∈ T.boxes, b.1 ∈ S → ∀ b' ∈ T.boxes, b'.1 ∈ S →
        color b.1 = color b'.1 → b ≠ b' → Disjoint (f b) (f b')) ∧
      ∀ j ∈ S, (∑ b ∈ T.boxes with b.1 = j, b.2.card) ≤
        ∑ b ∈ T.boxes with b.1 = j, 2 * (f b).card := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, by omega⟩, fun _ => ∅, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨color, f, sub, split, mass⟩ := ih
    let bad (i : I) := (T.boxes.filter fun b => i ∈ b.2).image (fun b => color b.1)
    obtain ⟨c, hc⟩ := choose_color hd (T.boxes.filter fun b => b.1 = j) bad
      (fun b hb i hi => card_image_le.trans
        (T.degree i (T.sub b (mem_filter.mp hb).1 hi)))
    let color' (x : I) := if x = j then c else color x
    let f' (b : Box I) := if b.1 = j then (b.2.filter fun i => c ∉ bad i) else f b
    have sub' : ∀ b ∈ T.boxes, f' b ⊆ b.2 := by
      intro b hb
      unfold f'
      split_ifs
      · exact filter_subset _ _
      · exact sub b hb
    have mixed (b : Box I) (hbj : b.1 = j) (b' : Box I) (hb' : b' ∈ T.boxes)
        (h' : b'.1 ≠ j) (eq : color' b.1 = color' b'.1) :
        Disjoint (f' b) (f' b') := by
      simp only [color', ite_eq_left hbj, ite_eq_right h'] at eq
      apply disjoint_left.mpr
      intro i hi hi'
      simp only [f', ite_eq_left hbj, mem_filter] at hi
      apply hi.2
      rw [eq]
      exact mem_image_of_mem (fun x : Box I => color x.1)
        (mem_filter.mpr ⟨hb', sub' b' hb' hi'⟩)
    refine ⟨color', f', sub', ?_, ?_⟩
    · intro b hb sb b' hb' sb' eq ne
      by_cases hbj : b.1 = j
      · by_cases hbj' : b'.1 = j
        · exact (T.split b hb b' hb' (hbj.trans hbj'.symm) ne).mono
            (sub' b hb) (sub' b' hb')
        · exact mixed b hbj b' hb' hbj' eq
      · by_cases hbj' : b'.1 = j
        · exact (mixed b' hbj' b hb hbj eq.symm).symm
        · simp only [color', ite_eq_right hbj, ite_eq_right hbj'] at eq
          simp only [f', ite_eq_right hbj, ite_eq_right hbj']
          exact split b hb ((mem_insert.mp sb).resolve_left hbj)
            b' hb' ((mem_insert.mp sb').resolve_left hbj') eq ne
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine hc.trans_eq (sum_congr rfl ?_)
        intro b hb
        simp only [f', ite_eq_left (mem_filter.mp hb).2]
      · refine (mass x hx).trans_eq (sum_congr rfl ?_)
        intro b hb
        have hbj : b.1 ≠ j := by
          intro he
          exact hj (((mem_filter.mp hb).2.symm.trans he) ▸ hx)
        simp only [f', ite_eq_right hbj]

end Painting

/-- Color the jumps greedily and retain at least half of the incidences. -/
theorem paint : Paint := by
  intro I _ _ h L d z hd T
  obtain ⟨color, f, sub, split, mass⟩ := Painting.greedy hd T T.jumps
  refine ⟨⟨color, f, sub, fun b hb b' hb' =>
    split b hb (T.jump b hb) b' hb' (T.jump b' hb'), ?_⟩⟩
  have total := sum_le_sum mass
  rw [sum_fiberwise_of_maps_to T.jump, sum_fiberwise_of_maps_to T.jump,
    sum_const_nat T.size, ← mul_sum, Nat.mul_comm T.boxes.card] at total
  exact total

end PolyRail

end

end

section

noncomputable section

namespace PolyRail
open Finset

namespace Thin

variable {A B : Type}

/-- The labels reachable from x using only the surviving boxes Q. -/
private def part (D : Finset A) (Q : Finset B) (f : B → Finset A) (x : A) : Finset A := by
  classical exact D.filter (Linked Q f x)

private lemma mem_part {D : Finset A} {Q : Finset B} {f : B → Finset A} {x y : A} :
    y ∈ part D Q f x ↔ y ∈ D ∧ Linked Q f x y := by
  classical exact mem_filter

private lemma part_sub (D : Finset A) (Q : Finset B) (f : B → Finset A) (x : A) :
    part D Q f x ⊆ D :=
  fun _ hy => (mem_part.mp hy).1

private lemma part_link {D : Finset A} {Q : Finset B} {f : B → Finset A} {x y z : A}
    (hy : y ∈ part D Q f x) (hz : z ∈ part D Q f x) : Linked Q f y z := by
  intro C hC cy
  apply (mem_part.mp hz).2 C hC
  by_contra nx
  exact (mem_part.mp hy).2 (fun i => ¬C i)
    (fun b hb i hi j hj ni cj => ni (hC b hb j hj i hi cj)) nx cy

variable [DecidableEq A]

/-- Every surviving box belongs on one side of a component cut.
Consequently one can add bounds proved separately on the two sides. -/
private lemma split {D : Finset A} {Q U : Finset B} {f : B → Finset A}
    (x : A) (hU : U ⊆ Q) (inside : ∀ b ∈ U, f b ⊆ D) (u v : ℕ)
    (left : ∀ W ⊆ U, (∀ b ∈ W, f b ⊆ part D Q f x) →
      ∑ b ∈ W, (f b).card ≤ W.card + u)
    (right : ∀ W ⊆ U, (∀ b ∈ W, f b ⊆ D \ part D Q f x) →
      ∑ b ∈ W, (f b).card ≤ W.card + v) :
    ∑ b ∈ U, (f b).card ≤ U.card + u + v := by
  let p := fun b => f b ⊆ part D Q f x
  have h₁ := left (U.filter p) (filter_subset _ _) fun _ hb => (mem_filter.mp hb).2
  have h₂ := right (U.filter fun b => ¬p b) (filter_subset _ _) (by
    intro b hb i hi
    obtain ⟨bu, hn⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨inside b bu hi, fun hc => hn ?_⟩
    intro j hj
    refine mem_part.mpr ⟨inside b bu hj, ?_⟩
    exact fun C hC cx => hC b (hU bu) i hi j hj ((mem_part.mp hc).2 C hC cx))
  have h₃ := card_filter_add_card_filter_not (s := U) p
  rw [← sum_filter_add_sum_filter_not U p (fun b => (f b).card)]
  exact (Nat.add_le_add h₁ h₂).trans (by omega)

/-- If every surviving component fits in the smaller budget, apply
the induction hypothesis to each component and add. -/
private lemma small (Q : Finset B) (f : B → Finset A) (l : ℕ)
    (ih : ∀ W ⊆ Q, ∀ E : Finset A, E.card ≤ 2^l →
      (∀ b ∈ W, f b ⊆ E) → ∑ b ∈ W, (f b).card ≤ W.card + l * E.card)
    (D : Finset A) (U : Finset B) (hU : U ⊆ Q) (inside : ∀ b ∈ U, f b ⊆ D)
    (bound : ∀ x ∈ D, (part D Q f x).card ≤ 2^l) :
    ∑ b ∈ U, (f b).card ≤ U.card + l * D.card := by
  induction D using Finset.strongInductionOn generalizing U with
  | _ D rec =>
    obtain he | ⟨x, hx⟩ := eq_empty_or_nonempty D
    · exact ih U hU D (by simp [he]) inside
    let C := part D Q f x
    have subC : C ⊆ D := part_sub D Q f x
    have hC : C.Nonempty := ⟨x, mem_part.mpr ⟨hx, fun _ _ cx => cx⟩⟩
    have rest : ∀ y ∈ D \ C, (part (D \ C) Q f y).card ≤ 2^l := by
      intro y hy
      apply le_trans _ (bound y (mem_sdiff.mp hy).1)
      apply card_le_card
      intro z hz
      obtain ⟨hz', hzy⟩ := mem_part.mp hz
      exact mem_part.mpr ⟨(mem_sdiff.mp hz').1, hzy⟩
    have total := split x hU inside (l*C.card) (l*(D \ C).card)
      (fun W hW => ih W (hW.trans hU) C (bound x hx))
      (fun W hW hw => rec (D \ C) (sdiff_ssubset subC hC) W (hW.trans hU) hw rest)
    rw [← card_sdiff_add_card_eq_card subC, Nat.mul_add]
    omega

/-- At most one deleted incidence per box goes into C. The remaining
incidences can be charged injectively to labels outside C. -/
private lemma charge {D C : Finset A} {Z : Finset B} {f : B → Finset A}
    (inside : ∀ b ∈ Z, f b ⊆ D)
    (sep : ∀ b ∈ Z, ∀ b' ∈ Z, b ≠ b' → Disjoint (f b) (f b'))
    (one : ∀ b ∈ Z, (f b ∩ C).card ≤ 1) :
    ∑ b ∈ Z, (f b).card ≤ Z.card + (D \ C).card := by
  have hpair : (↑Z : Set B).PairwiseDisjoint (fun b => f b \ C) := by
    intro b hb b' hb' ne
    exact (sep b hb b' hb' ne).mono sdiff_subset sdiff_subset
  have other : ∑ b ∈ Z, (f b \ C).card ≤ (D \ C).card := by
    rw [← card_biUnion hpair]
    apply card_le_card
    intro i hi
    obtain ⟨b, hb, hbi⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨inside b hb (mem_sdiff.mp hbi).1, (mem_sdiff.mp hbi).2⟩
  have inner : ∑ b ∈ Z, (f b ∩ C).card ≤ Z.card := by
    simpa using sum_le_card_nsmul Z (fun b => (f b ∩ C).card) 1 one
  calc
    _ = ∑ b ∈ Z, ((f b ∩ C).card + (f b \ C).card) :=
        sum_congr rfl (fun b _ => (card_inter_add_card_sdiff (f b) C).symm)
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add inner other

/-- Q survives, Z is the deleted color. At most one surviving component
can be too large for exponent l. All charges avoid this component. -/
private lemma step {D : Finset A} {Q Z : Finset B} {f : B → Finset A} {l : ℕ}
    (size : D.card ≤ 2^(l+1)) (iq : ∀ b ∈ Q, f b ⊆ D) (iz : ∀ b ∈ Z, f b ⊆ D)
    (sep : ∀ b ∈ Z, ∀ b' ∈ Z, b ≠ b' → Disjoint (f b) (f b'))
    (cut : ∀ b ∈ Z, ∀ i ∈ f b, ∀ j ∈ f b, i ≠ j → ¬Linked Q f i j)
    (ih : ∀ W ⊆ Q, ∀ (E : Finset A) (t : ℕ), E.card ≤ 2^t →
      (∀ b ∈ W, f b ⊆ E) → ∑ b ∈ W, (f b).card ≤ W.card + t * E.card) :
    ∑ b ∈ Q, (f b).card + ∑ b ∈ Z, (f b).card ≤ Q.card + Z.card + (l+1)*D.card := by
  by_cases bound : ∀ x ∈ D, (part D Q f x).card ≤ 2^l
  · have hq := small Q f l (fun W hW E => ih W hW E l) D Q Subset.rfl iq bound
    have hz := charge (C := ∅) iz sep (by simp)
    rw [sdiff_empty] at hz
    rw [Nat.succ_mul]
    omega
  push Not at bound
  obtain ⟨x, _, hx⟩ := bound
  let C := part D Q f x
  have subC : C ⊆ D := part_sub D Q f x
  have total := card_sdiff_add_card_eq_card subC
  have rest : (D \ C).card ≤ 2^l := by
    rw [pow_succ] at size
    change 2^l < C.card at hx
    omega
  have hq := split x (Subset.rfl : Q ⊆ Q) iq ((l+1)*C.card) (l*(D \ C).card)
    (fun W hW => ih W hW C (l+1) ((card_le_card subC).trans size))
    (fun W hW => ih W hW (D \ C) l rest)
  have hz := charge (C := C) iz sep (by
    intro b hb
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ib, ic⟩ := mem_inter.mp hi
    obtain ⟨jb, jc⟩ := mem_inter.mp hj
    by_contra ne
    exact cut b hb i ib j jb ne (part_link ic jc))
  rw [← total, Nat.mul_add, Nat.succ_mul (m := (D \ C).card)]
  omega

end Thin

/-- Colored incidence bound. After deleting one color, only a component
of size at most half the previous capacity is asked to pay for its labels. -/
theorem thinBound : ThinBound := by
  intro A B R _ _ _ D P f c L size inside sep cut
  induction P using Finset.strongInductionOn generalizing D L with
  | _ P ih =>
    obtain he | ⟨b₀, hb₀⟩ := eq_empty_or_nonempty P
    · simp [he]
    cases L with
    | zero =>
      have h : ∀ b ∈ P, (f b).card ≤ 1 := by
        intro b hb
        simpa using (card_le_card (inside b hb)).trans size
      simpa using sum_le_card_nsmul P (fun b => (f b).card) 1 h
    | succ l =>
      let p := fun b => c b ≠ c b₀
      let Q := P.filter p
      let Z := P.filter fun b => ¬p b
      have smaller : Q ⊂ P := filter_ssubset.mpr ⟨b₀, hb₀, fun h => h rfl⟩
      have hz : ∀ b ∈ Z, b ∈ P ∧ c b = c b₀ := by
        intro b hb
        obtain ⟨h, hn⟩ := mem_filter.mp hb
        exact ⟨h, not_not.mp hn⟩
      have hs := Thin.step (Q := Q) (Z := Z) (f := f) size
        (fun b hb => inside b (smaller.1 hb))
        (fun b hb => inside b (hz b hb).1)
        (fun b hb b' hb' => sep b (hz b hb).1 b' (hz b' hb').1
          ((hz b hb).2.trans (hz b' hb').2.symm))
        (by
          intro b hb i hi j hj ne
          have h := cut b (hz b hb).1 i hi j hj ne
          rw [(hz b hb).2] at h
          exact h)
        (by
          intro W hW E t he hw
          have lt : W ⊂ P := lt_of_le_of_lt hW smaller
          apply ih W lt E t he hw
          · exact fun b hb b' hb' => sep b (lt.1 hb) b' (lt.1 hb')
          intro b hb i hi j hj ne link
          apply cut b (lt.1 hb) i hi j hj ne
          intro C hC
          apply link C
          intro b' hb'
          obtain ⟨bw, other⟩ := mem_filter.mp hb'
          exact hC b' (mem_filter.mpr ⟨lt.1 bw, other⟩))
      rw [← sum_filter_add_sum_filter_not P p (fun b => (f b).card),
        ← card_filter_add_card_filter_not (s := P) p]
      exact hs

end PolyRail

end

end

section

noncomputable section

/-!
# A single exposure containing many disjoint routes

We may choose an unrelated packing for every color. Removing all the
labels and boxes used by these packings leaves no cycle with just one
box of its color. The recursive bound on the remaining graph then
pays for the vertices used by the packings.
-/
namespace PolyRail
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {h L d : ℕ} {z : I × Fin h → ℕ}
    {T : Table z L d}

namespace Painting

variable (a : Painting T)

def visible (c : Fin (4*d)) := univ.filter fun i => a.color i = c

structure Selections where
  atColor : ∀ c, Pack (a.visible c) a.f
  sub : ∀ c, (atColor c).boxes ⊆ T.boxes
  maximal : ∀ c (q : Pack (a.visible c) a.f), q.boxes ⊆ T.boxes →
    Disjoint (atColor c).tags q.tags → Disjoint (atColor c).boxes q.boxes → ¬ q.tags.Nonempty

theorem select : Nonempty a.Selections := by
  choose p hp max using fun c => Pack.maximum (a.visible c) a.f T.boxes
  exact ⟨p,hp,max⟩

end Painting

namespace Painting.Selections

variable {a : Painting T} (P : a.Selections)

def labels := univ.biUnion fun c => (P.atColor c).tags

def boxes := univ.biUnion fun c => (P.atColor c).boxes

def left := T.boxes \ P.boxes

def remain (b : Box I) := a.f b \ P.labels

theorem disallows (b : Box I) (hb : b ∈ P.left)
    (x : I) (hx : x ∈ P.remain b) (y : I) (hy : y ∈ P.remain b) (ne : x ≠ y) :
    ¬ Linked (P.left.filter fun q => a.color q.1 ≠ a.color b.1) P.remain x y := by
  intro hxy
  let c := a.color b.1
  let B := P.left.filter fun q => a.color q.1 ≠ c
  have out : ∀ q ∈ B, q.1 ∉ a.visible c := by
    intro q h hv
    exact (mem_filter.mp h).2 (mem_filter.mp hv).2
  have accept : b.1 ∈ a.visible c := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨r⟩ := findArc B P.remain x y hxy
  obtain ⟨q,live,inside⟩ := makePack (a.visible c) out b accept hx hy ne r
  have sub : q.boxes ⊆ P.left := inside.trans (insert_subset hb (filter_subset _ _))
  let q' : Pack (a.visible c) a.f := q.enlarge fun _ _ => sdiff_subset
  refine P.maximal c q' (sub.trans sdiff_subset) (disjoint_left.mpr ?_)
    (disjoint_left.mpr ?_) live
  · intro i hi active
    have h1 : i ∈ P.labels :=
      mem_biUnion.mpr ⟨c,mem_univ _,hi⟩
    exact (mem_sdiff.mp (q.incident i active 0).2).2 h1
  · intro q₀ u v
    exact (mem_sdiff.mp (sub v)).2 (mem_biUnion.mpr ⟨c,mem_univ _,u⟩)

theorem leftover (upper : T.labels.card ≤ 2^L) :
    ∑ b ∈ P.left, (P.remain b).card ≤ T.boxes.card + L*T.r := by
  have up := thinBound T.labels P.left P.remain (fun b => a.color b.1) L upper
    (fun b hb => sdiff_subset.trans ((a.sub b (mem_sdiff.mp hb).1).trans
      (T.sub b (mem_sdiff.mp hb).1)))
    (fun b hb q hq e ne =>
      (a.split _ (mem_sdiff.mp hb).1 _ (mem_sdiff.mp hq).1 e ne).mono
        sdiff_subset sdiff_subset)
    P.disallows
  exact up.trans (Nat.add_le_add (card_le_card sdiff_subset) (Nat.mul_le_mul_left _ T.num))

theorem incident_loss (U : Finset I) :
    ∑ b ∈ T.boxes, (a.f b ∩ U).card ≤ d*U.card := by
  have h (i : I) : (T.boxes.filter (fun b => i ∈ a.f b)).card ≤ d := by
    by_cases hi : i ∈ T.labels
    · apply le_trans _ (T.degree _ hi)
      refine card_le_card ?_
      intro b hb
      obtain ⟨hb,x⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hb,a.sub b hb x⟩
    · have emp : T.boxes.filter (fun b => i ∈ a.f b) = ∅ := by
        ext b
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ⟨hb,x⟩ => hi (T.sub b hb (a.sub b hb x))
      rw [emp,card_empty]
      exact Nat.zero_le _
  calc
    _ = ∑ b ∈ T.boxes, ∑ i ∈ U, if i ∈ a.f b then 1 else 0 := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_boole,inter_comm]
      congr 1
    _ = ∑ i ∈ U, (T.boxes.filter (fun b => i ∈ a.f b)).card := by
      rw [sum_comm]
      simp [sum_boole]
    _ ≤ ∑ _ ∈ U, d := sum_le_sum fun i _ => h i
    _ = _ := by simp [Nat.mul_comm]

theorem account (upper : T.labels.card ≤ 2^L) :
    d*T.r ≤ 8*(T.r + L*T.r + d*P.labels.card + d*P.boxes.card) := by
  have gone : (∑ b ∈ T.boxes ∩ P.boxes, (a.f b).card) ≤ d * P.boxes.card := by
    calc
      _ ≤ ∑ _ ∈ T.boxes ∩ P.boxes, d := by
        refine sum_le_sum fun b hb => ?_
        exact (card_le_card (a.sub b (mem_inter.mp hb).1)).trans_eq
          (T.size b (mem_inter.mp hb).1)
      _ = d*(T.boxes ∩ P.boxes).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
  have loss : (∑ b ∈ P.left, (a.f b ∩ P.labels).card) ≤ d*P.labels.card :=
    (sum_le_sum_of_subset (show P.left ⊆ T.boxes from sdiff_subset)).trans
      (incident_loss P.labels (a:=a))
  have live : (∑ b ∈ P.left, (a.f b).card) ≤ (T.r + L*T.r) + d*P.labels.card := by
    refine le_trans ?_ (Nat.add_le_add ((P.leftover upper).trans
      (Nat.add_le_add_right T.few _)) loss)
    rw [←sum_add_distrib]
    exact sum_le_sum fun b _ => (card_sdiff_add_card_inter (a.f b) P.labels).ge
  have sum : (∑ b ∈ T.boxes, (a.f b).card) ≤
      (T.r + L*T.r) + d*P.labels.card + d*P.boxes.card := by
    refine le_trans ?_ (Nat.add_le_add live gone)
    rw [left,←sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  calc
    _ ≤ d*(4*T.boxes.card) := Nat.mul_le_mul_left _ T.mass
    _ = 4*(d*T.boxes.card) := by ring
    _ ≤ _ := by have := a.mass; omega

end Painting.Selections
end PolyRail

end

end
