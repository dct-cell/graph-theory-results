module

public import LPTLCT.Upper.Search.Inherit
public import LPTLCT.Upper.Sectors.ArrangePart1
public import LPTLCT.Upper.Sectors.ReplayPart1

@[expose] public section

section

noncomputable section

/-!
# The shared history of all groups

Coordinates are on the original track. Layer zero supplies the present
gates, layer one supplies its parents, and the final layer uses the
original links. The alternative choices of a whole group have one common
predecessor group. No common group is required across the two roles.
-/

namespace LargeTransversals.Upper.Cube

open Finset Search Inherit

def slotCount (M : ℕ) := 1000 * (M+1) + Inherit.width M

def copies (M : ℕ) := 120 + Inherit.choices M

theorem slotCount_pos (M : ℕ) : 0 < slotCount M := by unfold slotCount; omega

theorem copies_many (M : ℕ) : 120 < copies M := by
  unfold copies Inherit.choices
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}

/-- A common reservation and a family of grouped parent choices.
At the bottom the parent cuts point right, and elsewhere they point left.
The rank order in distinct slots can be reversed. -/
structure Layer (t : Track G P 0) (D : Finset V) (M d cap : ℕ) (forward : Bool)
    (A B : Frame t) (ga gb : ℕ → ℕ) where
  pool : Finset ℕ
  band : ℕ → Band
  area : ℕ → Finset V
  option : ℕ → Fin (slotCount M) → Fin (copies M) → ℕ
  prior : ℕ → ℕ
  up : Bool
  sampled : pool ⊆ A.roots
  supplies : ∀ y ∈ B.roots, ∀ i a, option y i a ∈ pool
  same : ∀ y ∈ B.roots, ∀ i a, ga (option y i a) = prior (gb y)
  inside : ∀ y ∈ B.roots, ∀ i, StrictMono (option y i)
  ordered : ∀ y ∈ B.roots, ∀ z ∈ B.roots, gb y = gb z →
    ∀ i i', i < i' → ∀ a a', option y i a < option z i' a'
  oriented : ∀ y ∈ B.roots, ∀ z ∈ B.roots, gb y = gb z →
    ∀ i i', i < i' → ∀ a a',
      if up then A.rank (option y i a) < A.rank (option z i' a')
      else A.rank (option z i' a') < A.rank (option y i a)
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
  history : ∀ y ∈ B.roots, ∀ i a, let p := option y i a
    ∃ W, Registered t (band p) (area p \ A.tail p) y cap W

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}

/-- The top frame has the current labels. At height j sit the original
roots with their order on the marked cycle. -/
structure Ladder (z : Arms G F X 0 a) (M cap j : ℕ) (fr : Frame z.t) (group : ℕ → ℕ) where
  frame : ℕ → Frame z.t
  grp : ℕ → ℕ → ℕ
  top : frame 0 = fr
  groups : grp 0 = group
  bottomFrame : Ground z (frame j)
  layer : ∀ l : Fin j, Layer z.t z.d.support.toFinset M z.d.length cap
    (decide (l.val+1 = j)) (frame (l.val+1)) (frame l.val) (grp (l.val+1)) (grp l.val)

namespace Ladder

variable {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

def fiber (l g : ℕ) := (L.frame l).roots.filter fun p => L.grp l p = g

def ancestor : ℕ → ℕ → ℕ
  | 0,g => g
  | l+1,g => if h : l < j then (L.layer ⟨l,h⟩).prior (ancestor l g) else g

def poolAt (l : Fin j) (Y : Finset ℕ) (i : Fin (slotCount M)) : Finset ℕ :=
  Y.biUnion fun y => univ.image ((L.layer l).option y i)

def options (l : Fin j) (g : ℕ) (i : Fin (slotCount M)) : Finset ℕ :=
  L.poolAt l (L.fiber l.val (L.ancestor l.val g)) i

/-- The projection of a set of labels to all their ancestors in a layer. -/
def family (Y : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Y
  | l+1 => if h : l < j then univ.biUnion (L.poolAt ⟨l,h⟩ (family Y l)) else ∅

def localOptions (l : Fin j) (Y : Finset ℕ) (i : Fin (slotCount M)) : Finset ℕ :=
  L.poolAt l (L.family Y l.val) i

end Ladder

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Projections of a class to the common older slots

A restricted group of gates need only reserve the positions in its own
projection. At every depth its projection stays in one ancestor group,
so restricting to these smaller hulls preserves both orders.
-/

namespace LargeTransversals.Upper.Cube

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {M d cap j : ℕ} {fw : Bool} {t : Track G P 0} {A B : Frame t} {ga gb : ℕ → ℕ}

theorem Layer.gap (S : Layer t D M d cap fw A B ga gb) {p q : ℕ}
    (hp : p ∈ S.pool) (hq : q ∈ S.pool) (lt : p < q) :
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

namespace Ladder

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

theorem mem_fiber {l g p : ℕ} :
    p ∈ L.fiber l g ↔ p ∈ (L.frame l).roots ∧ L.grp l p = g := mem_filter

theorem fiber_top (g : ℕ) : L.fiber 0 g = fr.roots.filter (fun p => group p = g) := by
  rw [fiber,L.top,L.groups]

theorem ancestor_succ (l : Fin j) (g : ℕ) :
    L.ancestor (l.val+1) g = (L.layer l).prior (L.ancestor l.val g) := by
  rw [ancestor,dite_eq_left l.isLt]

theorem mem_poolAt {l : Fin j} {Y : Finset ℕ} {i : Fin (slotCount M)} {p : ℕ} :
    p ∈ L.poolAt l Y i ↔ ∃ y ∈ Y, ∃ h, (L.layer l).option y i h = p := by
  simp only [poolAt,mem_biUnion,mem_image,mem_univ,true_and]

theorem family_succ (Y : Finset ℕ) (l : Fin j) :
    L.family Y (l.val+1) = univ.biUnion (L.poolAt l (L.family Y l.val)) := by
  rw [family,dite_eq_left l.isLt]

theorem pool_sub {l : Fin j} {g : ℕ} {Y : Finset ℕ} {i : Fin (slotCount M)}
    (sub : Y ⊆ L.fiber l.val (L.ancestor l.val g)) :
    L.poolAt l Y i ⊆ L.fiber (l.val+1) (L.ancestor (l.val+1) g) := by
  intro p hp
  obtain ⟨y,hy,h,rfl⟩ := L.mem_poolAt.mp hp
  obtain ⟨old,gr⟩ := L.mem_fiber.mp (sub hy)
  rw [L.ancestor_succ,L.mem_fiber]
  exact ⟨(L.layer l).sampled ((L.layer l).supplies y old i h),
    ((L.layer l).same y old i h).trans (congrArg _ gr)⟩

theorem family_sub {g : ℕ} {Y : Finset ℕ}
    (sub : Y ⊆ L.fiber 0 g) {n : ℕ} (hn : n ≤ j) :
    L.family Y n ⊆ L.fiber n (L.ancestor n g) := by
  induction n with
  | zero => exact sub
  | succ n ih =>
    let l : Fin j := ⟨n,hn⟩
    rw [L.family_succ Y l]
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact L.pool_sub (ih (Nat.le_of_succ_le hn)) hi

theorem pool_nonempty (l : Fin j) {Y : Finset ℕ} (hy : Y.Nonempty) (i : Fin (slotCount M)) :
    (L.poolAt l Y i).Nonempty := by
  obtain ⟨p,hp⟩ := hy
  let c : Fin (copies M) := ⟨0,lt_trans (by decide) (copies_many M)⟩
  exact ⟨_,L.mem_poolAt.mpr ⟨p,hp,c,rfl⟩⟩

theorem family_nonempty {Y : Finset ℕ} (hy : Y.Nonempty) {n : ℕ} (hn : n ≤ j) :
    (L.family Y n).Nonempty := by
  induction n with
  | zero => exact hy
  | succ n ih =>
    let l : Fin j := ⟨n,hn⟩
    let i : Fin (slotCount M) := ⟨0,slotCount_pos M⟩
    rw [L.family_succ Y l]
    obtain ⟨p,hp⟩ := L.pool_nonempty l (ih (Nat.le_of_succ_le hn)) i
    exact ⟨_,mem_biUnion.mpr ⟨i,mem_univ _,hp⟩⟩

theorem local_sub (l : Fin j) {Y : Finset ℕ} {g : ℕ} (sub : Y ⊆ L.fiber 0 g)
    (i : Fin (slotCount M)) : L.localOptions l Y i ⊆ L.options l g i := by
  intro p hp
  obtain ⟨y,hy,h,rfl⟩ := L.mem_poolAt.mp hp
  exact L.mem_poolAt.mpr ⟨y,L.family_sub sub l.isLt.le hy,h,rfl⟩

theorem local_nonempty (l : Fin j) {Y : Finset ℕ} (hy : Y.Nonempty)
    (i : Fin (slotCount M)) : (L.localOptions l Y i).Nonempty :=
  L.pool_nonempty l (L.family_nonempty hy l.isLt.le) i

theorem nonempty (l : Fin j) {g : ℕ} (h : (L.fiber 0 g).Nonempty)
    (i : Fin (slotCount M)) : (L.options l g i).Nonempty :=
  (L.local_nonempty l h i).mono (L.local_sub l (Subset.refl _) i)

theorem eligible {l : Fin j} {g : ℕ} {i : Fin (slotCount M)} {p : ℕ}
    (hp : p ∈ L.options l g i) : p ∈ (L.layer l).pool := by
  obtain ⟨y,hy,h,rfl⟩ := L.mem_poolAt.mp hp
  exact (L.layer l).supplies y (L.mem_fiber.mp hy).1 i h

theorem before (l : Fin j) (g : ℕ) {i i' : Fin (slotCount M)} (lt : i < i') {p q : ℕ}
    (hp : p ∈ L.options l g i) (hq : q ∈ L.options l g i') :
    ((L.layer l).band p).hi < ((L.layer l).band q).lo := by
  apply (L.layer l).gap (L.eligible hp) (L.eligible hq)
  obtain ⟨x,hx,b,rfl⟩ := L.mem_poolAt.mp hp
  obtain ⟨y,hy,c,rfl⟩ := L.mem_poolAt.mp hq
  obtain ⟨mx,ex⟩ := L.mem_fiber.mp hx
  obtain ⟨my,ey⟩ := L.mem_fiber.mp hy
  exact (L.layer l).ordered _ mx _ my (ex.trans ey.symm) _ _ lt b c

theorem bottom (l : Fin j) (hl : l.val+1 = j) (g : ℕ)
    {i i' : Fin (slotCount M)} (lt : i < i') :
    (∀ p ∈ L.options l g i, ∀ q ∈ L.options l g i',
      (L.frame j).rank p < (L.frame j).rank q) ∨
    (∀ p ∈ L.options l g i, ∀ q ∈ L.options l g i',
      (L.frame j).rank q < (L.frame j).rank p) := by
  have ord (p : ℕ) (hp : p ∈ L.options l g i) (q : ℕ) (hq : q ∈ L.options l g i') :
      if (L.layer l).up then (L.frame j).rank p < (L.frame j).rank q
      else (L.frame j).rank q < (L.frame j).rank p := by
    obtain ⟨x,hx,b,rfl⟩ := L.mem_poolAt.mp hp
    obtain ⟨y,hy,c,rfl⟩ := L.mem_poolAt.mp hq
    obtain ⟨mx,ex⟩ := L.mem_fiber.mp hx
    obtain ⟨my,ey⟩ := L.mem_fiber.mp hy
    have e := (L.layer l).oriented _ mx _ my (ex.trans ey.symm) _ _ lt b c
    rw [show (L.frame (l.val+1)).rank = (L.frame j).rank from congrArg (fun n => (L.frame n).rank) hl] at e
    exact e
  cases ef : (L.layer l).up with
  | true => left; simpa only [ef,ite_true] using ord
  | false => right; simpa only [ef,Bool.false_eq_true,ite_false] using ord

end Ladder
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Restriction to a single group

At every older level take the single predecessor class that contains
all the relevant options. Keeping its entire shared reservation makes
a direct application of the earlier one-class order theorem possible.
-/

namespace LargeTransversals.Upper.Cube

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
    {M d cap j : ℕ} {fw : Bool} {t : Track G P 0} {A B : Frame t} {ga gb : ℕ → ℕ}

def groupFrame (fr : Frame t) (group : ℕ → ℕ) (g : ℕ) :=
  fr.restrict (fr.roots.filter (fun p => group p = g)) (filter_subset _ _)

theorem mem_groupFrame {g y : ℕ} :
    y ∈ (groupFrame A ga g).roots ↔ y ∈ A.roots ∧ ga y = g := mem_filter

theorem oldWidth (M : ℕ) : Inherit.width M ≤ slotCount M := Nat.le_add_left _ _
theorem oldChoices (M : ℕ) : Inherit.choices M ≤ copies M := Nat.le_add_left _ _

namespace Layer

variable (S : Layer t D M d cap fw A B ga gb)

def singleAt (i : Fin (Inherit.width M)) (y : ℕ) (u : Fin (Inherit.choices M)) :=
  S.option y (i.castLE (oldWidth M)) (u.castLE (oldChoices M))

theorem singleStrict {y : ℕ} (hy : y ∈ B.roots) (i : Fin (Inherit.width M)) :
    StrictMono (S.singleAt i y) :=
  fun _ _ hab => S.inside y hy _ hab

def single (g : ℕ) : Inherit.Step t D M d cap
    (groupFrame A ga (S.prior g)) (groupFrame B gb g) where
  forward := fw
  pool := S.pool.filter (fun p => ga p = S.prior g)
  band := S.band
  area := S.area
  options i y := univ.image (S.singleAt i y)
  sampled := by
    intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact mem_groupFrame.mpr ⟨S.sampled h,e⟩
  supplies := by
    intro i y hy p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨h,e⟩ := mem_groupFrame.mp hy
    exact mem_filter.mpr ⟨S.supplies _ h _ _,(S.same _ h _ _).trans (congrArg _ e)⟩
  number := by
    intro i y hy
    rw [card_image_of_injective _ (S.singleStrict (mem_groupFrame.mp hy).1 i).injective,
      card_univ,Fintype.card_fin]
  ordered := by
    intro i k lt y hy v hv p hp q hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp hq
    obtain ⟨yn,ye⟩ := mem_groupFrame.mp hy
    obtain ⟨vn,ve⟩ := mem_groupFrame.mp hv
    exact S.ordered y yn v vn (ye.trans ve.symm) (i.castLE (oldWidth M))
      (k.castLE (oldWidth M)) lt (u.castLE (oldChoices M)) (w.castLE (oldChoices M))
  apart p hp q hq := S.apart p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  root p hp := S.root p (mem_filter.mp hp).1
  aligned p hp := S.aligned p (mem_filter.mp hp).1
  length p hp := S.length p (mem_filter.mp hp).1
  narrow p hp := S.narrow p (mem_filter.mp hp).1
  short p hp := S.short p (mem_filter.mp hp).1
  held p hp := S.held p (mem_filter.mp hp).1
  links p hp := S.links p (mem_filter.mp hp).1
  away p hp := S.away p (mem_filter.mp hp).1
  separate p hp q hq := S.separate p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  inheritReserve := S.inheritReserve
  inheritAnchors := S.inheritAnchors
  enlarge p hp := S.enlarge p (mem_filter.mp hp).1
  fixed p hp := S.fixed p (mem_filter.mp hp).1
  terminal y hy := S.terminal y (mem_groupFrame.mp hy).1
  history := by
    intro i y hy p hp
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact S.history y (mem_groupFrame.mp hy).1 (i.castLE (oldWidth M)) (u.castLE (oldChoices M))

end Layer

namespace Ladder

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

def initial (z : Arms G F X 0 a) (M cap : ℕ) (group : ℕ → ℕ) :
    Ladder z M cap 0 (Frame.initial z) group where
  frame _ := Frame.initial z
  grp _ := group
  top := rfl
  groups := rfl
  bottomFrame := Frame.initial_ground z
  layer := fun i => Fin.elim0 i

def extend {next : Frame z.t} {newGroup : ℕ → ℕ}
    (S : Layer z.t z.d.support.toFinset M z.d.length cap (decide (j = 0))
      fr next group newGroup) : Ladder z M cap (j+1) next newGroup where
  frame := fun n => Nat.casesOn n next L.frame
  grp := fun n => Nat.casesOn n newGroup L.grp
  top := rfl
  groups := rfl
  bottomFrame := L.bottomFrame
  layer := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change Layer _ _ _ _ _ (decide (1 = j+1)) (L.frame 0) next (L.grp 0) newGroup
      rw [L.top,L.groups,show decide (1 = j+1) = decide (j=0) by simp]
      exact S
    | succ i =>
      change Layer _ _ _ _ _ (decide (i.val+1+1 = j+1)) (L.frame (i.val+1)) (L.frame i.val)
        (L.grp (i.val+1)) (L.grp i.val)
      rw [show decide (i.val+1+1 = j+1) = decide (i.val+1 = j) by simp]
      exact L.layer i

theorem subTower {n : ℕ} (hn : n ≤ j) (g : ℕ) :
    Tower z M cap (j-n) (groupFrame (L.frame n) (L.grp n) g) := by
  induction hn using Nat.decreasingInduction generalizing g with
  | self =>
    rw [Nat.sub_self]
    exact (Tower.ground L.bottomFrame).restrict _ _
  | of_succ n h ih =>
    let l : Fin j := ⟨n,h⟩
    rw [show j-n = (j-(n+1))+1 by omega]
    exact .step (ih ((L.layer l).prior g)) ((L.layer l).single g)

include L in
theorem tower (g : ℕ) : Tower z M cap j (groupFrame fr group g) := by
  have h := L.subTower (Nat.zero_le j) g
  rw [L.top,L.groups,Nat.sub_zero] at h
  exact h

include L in
theorem realization (hj : j ≤ M) (g : ℕ) : Realization z M cap j (groupFrame fr group g) :=
  (L.tower g).realization hj

end Ladder
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Actual earlier cuts for an assigned wiring

A child of index i is assigned to slot π(i). The contact at each slot
is chosen only after this permutation and the current contacts are known.
-/

namespace LargeTransversals.Upper.Cube.Ladder

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

/-- The older names p are indexed by the slot in the fixed order,
independently of which child is attached. -/
def child (top : Bool → Fin t → ℕ) (p : Fin j → Bool → Fin t → ℕ)
    (l : Fin j) (b : Bool) (i : Fin t) :=
  if h : 0 < l.val then p ⟨l.val-1,by omega⟩ b i else top b i

structure Chains (L : Ladder z M cap j fr group) (Y : Bool → Finset ℕ)
    (ix : Fin j → Bool → Fin t → Fin (slotCount M))
    (top : Bool → Fin t → ℕ) (π : Wiring.Step j t) (E : Finset V) where
  p : Fin j → Bool → Fin t → ℕ
  roots : ∀ b i, top b i ∈ fr.roots
  valid : ∀ l b i, child top p l b i ∈ (L.frame l.val).roots
  mem : ∀ l b i, p l b i ∈ L.localOptions l (Y b) (ix l b i)
  hits : ∀ l b i, ∃ h, (L.layer l).option (child top p l b i) (ix l b (π l b i)) h =
    p l b (π l b i)
  eligible : ∀ l b i, p l b i ∈ (L.layer l).pool
  distinct : ∀ l, Function.Injective (fun v : Bool × Fin t => p l v.1 v.2)
  clear : ∀ l b i, Disjoint ((L.layer l).area (p l b i)) E

namespace Chains

variable {L : Ladder z M cap j fr group} {Y : Bool → Finset ℕ}
    {ix : Fin j → Bool → Fin t → Fin (slotCount M)}
    {top : Bool → Fin t → ℕ} {π : Wiring.Step j t} {E : Finset V}
    (c : L.Chains Y ix top π E)

def band (l : Fin j) (b : Bool) (i : Fin t) := (L.layer l).band (c.p l b i)

def area (l : Fin j) (b : Bool) (i : Fin t) := (L.layer l).area (c.p l b i)

def lo (l : Fin j) (b : Bool) (i : Fin t) :=
  if l.val+1 < j then (c.band l b i).port else (c.band l b i).root

def hi (l : Fin j) (b : Bool) (i : Fin t) :=
  if l.val+1 < j then (c.band l b i).root else (c.band l b i).port

theorem root (l : Fin j) (b : Bool) (i : Fin t) :
    (c.band l b i).root = c.p l b i :=
  (L.layer l).root _ (c.eligible l b i)

theorem range (l : Fin j) (b : Bool) (i : Fin t) :
    (c.band l b i).lo ≤ c.lo l b i ∧ c.lo l b i < c.hi l b i ∧
    c.hi l b i ≤ (c.band l b i).hi ∧ (c.band l b i).hi ≤ z.t.p.length := by
  have align : (c.band l b i).Directed (decide (l.val+1 = j)) :=
    (L.layer l).aligned _ (c.eligible l b i)
  have size : (c.band l b i).hi ≤ z.t.p.length := (L.layer l).length _ (c.eligible l b i)
  unfold lo hi Band.lo Band.hi
  by_cases h : l.val+1 < j
  · have e : l.val+1 ≠ j := by omega
    simp [Band.Directed,e] at align
    rw [ite_eq_left h,ite_eq_left h]
    unfold Band.hi at size
    omega
  · have e : l.val+1 = j := by omega
    simp [Band.Directed,e] at align
    rw [ite_eq_right h,ite_eq_right h]
    unfold Band.hi at size
    omega

theorem bottom_lo (l : Fin j) (hl : l.val+1 = j) (b : Bool) (i : Fin t) :
    c.lo l b i = c.p l b i := by rw [lo,ite_eq_right (by omega),c.root]

end Chains
end LargeTransversals.Upper.Cube.Ladder

end

end

section

noncomputable section

/-!
# Selecting many alternatives in an assigned slot

Each exceptional vertex rules out at most one parent area at any
fixed layer. The options in each slot therefore suffice even if the
two roles share all their candidate lists.
-/

namespace LargeTransversals.Upper.Cube

open Finset Search Inherit

namespace Layer

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D E : Finset V}
    {M d cap n : ℕ} {fw : Bool} {t : Track G P 0} {A B : Frame t} {ga gb : ℕ → ℕ}

private theorem representatives {ι : Type*} [DecidableEq ι] (opts : ι → Finset ℕ)
    (avoid : Finset ℕ) (J : Finset ι)
    (large : ∀ i ∈ J, avoid.card + J.card ≤ (opts i).card) :
    ∃ f : ι → ℕ, Set.InjOn f (J : Set ι) ∧ ∀ i ∈ J, f i ∈ opts i ∧ f i ∉ avoid := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp,by simp⟩
  | @insert x s notin ih =>
    rw [card_insert_of_notMem notin] at large
    obtain ⟨f,inj,old⟩ := ih (by
      intro i hi
      exact (by omega : avoid.card + s.card ≤ avoid.card + (s.card+1)).trans
        (large _ (mem_insert_of_mem hi)))
    have missing : ¬ opts x ⊆ avoid ∪ s.image f := by
      intro h
      have b := (card_le_card h).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
      have a := large x (mem_insert_self _ _)
      omega
    obtain ⟨v,hv,fresh⟩ := not_subset.mp missing
    rw [mem_union,not_or] at fresh
    let g : ι → ℕ := fun i => if i = x then v else f i
    have atx : g x = v := ite_eq_left rfl
    have ats (i : ι) (hi : i ∈ s) : g i = f i :=
      ite_eq_right (ne_of_mem_of_not_mem hi notin)
    refine ⟨g,?_,?_⟩
    · intro i hi' k hk' he
      rcases mem_insert.mp hi' with rfl | hi <;> rcases mem_insert.mp hk' with rfl | hk
      · rfl
      · rw [atx,ats k hk] at he
        exact (fresh.2 (he.symm ▸ mem_image_of_mem f hk)).elim
      · rw [ats i hi,atx] at he
        exact (fresh.2 (he ▸ mem_image_of_mem f hi)).elim
      · exact inj hi hk ((ats i hi).symm.trans (he.trans (ats k hk)))
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · rw [atx]; exact ⟨hv,fresh.1⟩
      · rw [ats _ hi]; exact old i hi

variable (S : Layer t D M d cap fw A B ga gb)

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

/-- Read the assignment in slot order, taking the child with index
π⁻¹(i) at slot i. -/
theorem chooseSlots {current : Bool → Fin n → ℕ}
    (valid : ∀ b i, current b i ∈ B.roots)
    (ix : Bool → Fin n → Fin (slotCount M)) (π : Bool → Equiv.Perm (Fin n))
    (few : E.card ≤ 100) (small : n ≤ 3) :
    ∃ p : Bool → Fin n → ℕ,
      Function.Injective (fun v : Bool × Fin n => p v.1 v.2) ∧
      (∀ b i, Disjoint (S.area (p b i)) E) ∧
      ∀ b i, ∃ h, S.option (current b ((π b).symm i)) (ix b i) h = p b i := by
  let opts (u : Bool × Fin n) := univ.image
    (S.option (current u.1 ((π u.1).symm u.2)) (ix u.1 u.2))
  have large (v : Bool × Fin n) (_ : v ∈ univ) :
      (S.forbidden E).card + (univ : Finset (Bool × Fin n)).card ≤ (opts v).card := by
    have sz := S.forbidden_bound E
    have many := copies_many M
    unfold opts
    rw [card_image_of_injective _ (S.inside _ (valid _ _) _).injective,card_univ,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,card_univ,Fintype.card_fin]
    omega
  obtain ⟨f,inj,g⟩ := representatives opts (S.forbidden E) univ large
  refine ⟨fun b i => f (b,i),fun _ _ e => inj (mem_univ _) (mem_univ _) e,?_,?_⟩
  · intro b i
    obtain ⟨m,free⟩ := g (b,i) (mem_univ _)
    obtain ⟨h,_,e⟩ := mem_image.mp m
    have hp : f (b,i) ∈ S.pool := e ▸ S.supplies _ (valid _ _) _ _
    exact by_contra fun bad => free (mem_filter.mpr ⟨hp,bad⟩)
  · intro b i
    obtain ⟨h,_,e⟩ := mem_image.mp (g (b,i) (mem_univ _)).1
    exact ⟨h,e⟩

end Layer
end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

/-!
# Realizing any given permutation in each strip

Choose slots from newest to oldest. The state at a fixed layer lists
the current root in each role and position. A new row of choices is
independent of the older rows still to be chosen.
-/

namespace LargeTransversals.Upper.Cube.Ladder

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}

private structure Prefix (L : Ladder z M cap j fr group) (Y : Bool → Finset ℕ)
    (ix : Fin j → Bool → Fin t → Fin (slotCount M))
    (top : Bool → Fin t → ℕ) (π : Wiring.Step j t) (E : Finset V)
    (n : ℕ) (f : ℕ → Bool → Fin t → ℕ) : Prop where
  head : f 0 = top
  valid : ∀ l ≤ n, ∀ b i, f l b i ∈ (L.frame l).roots
  seen : ∀ l ≤ n, ∀ b i, f l b i ∈ L.family (Y b) l
  born : ∀ l : Fin j, l.val < n → ∀ b i, ∃ h,
    (L.layer l).option (f l.val b ((π l b).symm i)) (ix l b i) h = f (l.val+1) b i
  distinct : ∀ l < n, Function.Injective (fun v : Bool × Fin t => f (l+1) v.1 v.2)
  clear : ∀ l : Fin j, l.val < n → ∀ b i, Disjoint ((L.layer l).area (f (l.val+1) b i)) E

private theorem havePrefix (L : Ladder z M cap j fr group) (Y : Bool → Finset ℕ)
    (ix : Fin j → Bool → Fin t → Fin (slotCount M))
    (top : Bool → Fin t → ℕ) (π : Wiring.Step j t) {E : Finset V}
    (roots : ∀ b i, top b i ∈ fr.roots)
    (valid : ∀ b i, top b i ∈ Y b) (few : E.card ≤ 100) (small : t ≤ 3)
    (n : ℕ) (hn : n ≤ j) : ∃ f, Prefix L Y ix top π E n f := by
  induction n with
  | zero =>
    refine ⟨fun _ => top,rfl,?_,?_,?_,?_,?_⟩
    · intro l le b i
      obtain rfl := Nat.eq_zero_of_le_zero le
      rw [L.top]
      exact roots b i
    · intro l le b i
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact valid b i
    all_goals intro l lt; omega
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih (Nat.le_of_succ_le hn)
    let l : Fin j := ⟨n,hn⟩
    obtain ⟨p,inj,clear,choice⟩ := (L.layer l).chooseSlots (hf.valid n le_rfl)
      (ix l) (π l) few small
    let g : ℕ → Bool → Fin t → ℕ := fun m => if m ≤ n then f m else p
    have old (m : ℕ) (le : m ≤ n) : g m = f m := ite_eq_left le
    have last : g (n+1) = p := ite_eq_right (by omega)
    refine ⟨g,(old 0 (Nat.zero_le _)).trans hf.head,?_,?_,?_,?_,?_⟩
    · intro m le b i
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [last]
        obtain ⟨h,e⟩ := choice b i
        rw [← e]
        exact (L.layer l).sampled ((L.layer l).supplies _ (hf.valid n le_rfl _ _) _ _)
      rw [old m (Nat.le_of_lt_succ lt)]
      exact hf.valid m (Nat.le_of_lt_succ lt) _ _
    · intro m le b i
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [last,L.family_succ (Y b) l]
        obtain ⟨h,e⟩ := choice b i
        exact mem_biUnion.mpr ⟨ix l b i,mem_univ _,
          L.mem_poolAt.mpr ⟨_,hf.seen n le_rfl b _,h,e⟩⟩
      rw [old m (Nat.le_of_lt_succ lt)]
      exact hf.seen m (Nat.le_of_lt_succ lt) _ _
    · intro k lt b i
      rw [old _ (Nat.le_of_lt_succ lt)]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e | less
      · obtain rfl : k = l := Fin.ext e
        rw [show g (l.val+1) = p from last]
        exact choice b i
      rw [old _ less]
      exact hf.born k less b i
    · intro k lt
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | less
      · rw [last]
        exact inj
      rw [old _ less]
      exact hf.distinct k less
    · intro k lt b i
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e | less
      · obtain rfl : k = l := Fin.ext e
        rw [show g (l.val+1) = p from last]
        exact clear b i
      rw [old _ less]
      exact hf.clear k less b i

theorem chains (L : Ladder z M cap j fr group) (Y : Bool → Finset ℕ)
    (ix : Fin j → Bool → Fin t → Fin (slotCount M))
    (top : Bool → Fin t → ℕ) (π : Wiring.Step j t) {E : Finset V}
    (roots : ∀ b i, top b i ∈ fr.roots)
    (valid : ∀ b i, top b i ∈ Y b) (few : E.card ≤ 100) (small : t ≤ 3) :
    Nonempty (L.Chains Y ix top π E) := by
  obtain ⟨f,hf⟩ := havePrefix L Y ix top π roots valid few small j le_rfl
  let p (l : Fin j) := f (l.val+1)
  have eq (l : Fin j) (b : Bool) (i : Fin t) : child top p l b i = f l.val b i := by
    unfold child
    split
    · rename_i lt
      dsimp only [p]
      rw [Nat.sub_add_cancel lt]
    · rename_i zero
      rw [Nat.eq_zero_of_not_pos zero,hf.head]
  refine ⟨p,roots,?_,?_,?_,?_,fun l => hf.distinct l.val l.isLt,
    fun l => hf.clear l l.isLt⟩
  · intro l b i
    rw [eq]
    exact hf.valid _ l.isLt.le _ _
  · intro l b i
    obtain ⟨h,e⟩ := hf.born l l.isLt b i
    exact L.mem_poolAt.mpr ⟨_,hf.seen _ l.isLt.le b _,h,e⟩
  · intro l b i
    rw [eq]
    simpa only [Equiv.symm_apply_apply] using hf.born l l.isLt b (π l b i)
  · intro l b i
    obtain ⟨h,e⟩ := hf.born l l.isLt b i
    change f (l.val+1) b i ∈ _
    rw [← e]
    exact (L.layer l).supplies _ (hf.valid _ l.isLt.le _ _) _ _

end LargeTransversals.Upper.Cube.Ladder

end

end

section

noncomputable section

/-!
# Disjoint ancestral supports

An older support is contained in every subsequent reservation. The
current stop is outside its own reservation, though it can of course
be the root of a more recent support. Within one layer we use
distinct sampled parents even for gates of the same group.
-/

namespace LargeTransversals.Upper.Cube.Ladder

open Finset Search Inherit Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    (L : Ladder z M cap j fr group)

theorem reserve_sub {n m : ℕ} (le : n ≤ m) (bound : m ≤ j) :
    (L.frame m).reserve ⊆ (L.frame n).reserve := by
  induction m, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ m _ ih =>
    exact ((L.layer ⟨m,bound⟩).inheritReserve).trans (ih (Nat.le_of_succ_le bound))

theorem fixed_sub {n m : ℕ} (le : n ≤ m) (bound : m ≤ j) :
    (L.frame m).anchors ⊆ (L.frame n).anchors := by
  induction m, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ m _ ih =>
    exact ((L.layer ⟨m,bound⟩).inheritAnchors).trans (ih (Nat.le_of_succ_le bound))

include L in
theorem empty_tail (pos : 0 < j) {y : ℕ} (hy : y ∈ fr.roots) : fr.tail y = ∅ := by
  rw [← L.top] at hy ⊢
  exact (L.layer ⟨0,pos⟩).terminal y hy

namespace Chains

variable {L} {Y : Bool → Finset ℕ} {ix : Fin j → Bool → Fin t → Fin (slotCount M)}
    {top : Bool → Fin t → ℕ} {π : Wiring.Step j t} {E : Finset V}
    (c : L.Chains Y ix top π E)

theorem aligned (l : Fin j) (b : Bool) (i : Fin t) :
    (c.band l b i).Directed (decide (j ≤ l.val+1)) := by
  have e : decide (j ≤ l.val+1) = decide (l.val+1 = j) := by
    simp only [decide_eq_decide]
    omega
  rw [e]
  exact (L.layer l).aligned _ (c.eligible l b i)

theorem active (l : Fin j) (b : Bool) (i : Fin t) :
    c.p l b i ∈ (L.frame (l.val+1)).roots :=
  (L.layer l).sampled (c.eligible l b i)

theorem held (l : Fin j) (b : Bool) (i : Fin t) :
    (c.band l b i).span z.t ⊆ c.area l b i :=
  (L.layer l).held _ (c.eligible l b i)

theorem fixed (l : Fin j) (b : Bool) (i : Fin t) :
    c.band l b i ∈ fr.anchors := by
  have incl := L.fixed_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at incl
  exact incl ((L.layer l).fixed _ (c.eligible l b i))

theorem reserved (l : Fin j) (b : Bool) (i : Fin t) :
    c.area l b i ⊆ (L.frame l.val).reserve :=
  (L.layer l).enlarge _ (c.eligible l b i)

theorem clean (l : Fin j) (b : Bool) (i : Fin t) :
    c.area l b i ⊆ region fr E := by
  have incl := L.reserve_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at incl
  intro v hv
  exact mem_sdiff.mpr ⟨incl (c.reserved l b i hv),disjoint_left.mp (c.clear l b i) hv⟩

theorem away (l : Fin j) (b : Bool) (i : Fin t) :
    Disjoint (c.area l b i) z.d.support.toFinset :=
  ((L.layer l).away _ (c.eligible l b i)).mono_right subset_union_right

theorem younger {l k : Fin j} (lt : l < k) (b e : Bool) (i n : Fin t) :
    Disjoint (c.area l b i) (c.area k e n) := by
  have dis := (L.layer l).away _ (c.eligible l b i)
  exact dis.mono_right (((c.reserved k e n).trans
    (L.reserve_sub (n:=l.val+1) lt k.isLt.le)).trans subset_union_left)

theorem separate (l : Fin j) (b : Bool) (i : Fin t) (k : Fin j) (e : Bool) (n : Fin t)
    (ne : (l,b,i) ≠ (k,e,n)) :
    Disjoint (c.area l b i) (c.area k e n) := by
  rcases lt_trichotomy l k with lt | rfl | gt
  · exact c.younger lt b e i n
  · apply (L.layer l).separate _ (c.eligible l b i) _ (c.eligible l e n)
    exact fun h => ne (congrArg (Prod.mk l)
      (c.distinct l (a₁:=(b,i)) (a₂:=(e,n)) h))
  · exact (c.younger gt e b n i).symm

theorem child_hi (h : Fin t → ℕ) (l : Fin j) (b : Bool) (i : Fin t) :
    Arrange.high top h c.hi (childIndex l b i) = child top c.p l b i := by
  unfold childIndex child
  split
  · rename_i pos
    rw [Arrange.high_slot,hi,ite_eq_left (by dsimp; omega),c.root]
  · rw [Arrange.high_gate (by omega)]

theorem stop (h : Fin t → ℕ) (l : Fin j) (b : Bool) (i : Fin t)
    (k : Fin j) (e : Bool) (n : Fin t) (le : l ≤ k) :
    z.t.p.getVert (Arrange.high top h c.hi (childIndex l b i)) ∉ c.area k e n := by
  rw [c.child_hi]
  intro he
  exact (L.frame l.val).free _ (c.valid l b i)
    (L.reserve_sub le k.isLt.le (c.reserved k e n he))

theorem slot (g h : Fin t → ℕ) (l : Fin j) (b : Bool) (i : Fin t) :
    (Arrange.low top g c.lo (.slot l b i), Arrange.high top h c.hi (.slot l b i)) =
    if l.val+1 < j then ((c.band l b i).port,(c.band l b i).root)
    else ((c.band l b i).root,(c.band l b i).port) := by
  rw [Arrange.low_slot,Arrange.high_slot,lo,hi]
  split <;> rfl

theorem charge (l : Fin j) (b : Bool) (i : Fin t) :
    c.hi l b i - c.lo l b i ≤ cap := by
  have h : (c.band l b i).hi - (c.band l b i).lo ≤ cap :=
    (L.layer l).short _ (c.eligible l b i)
  have range := c.range l b i
  omega

end Chains

end LargeTransversals.Upper.Cube.Ladder

end

end

section

noncomputable section

/-!
# Supplying the real detours and all required histories

For a bottom parent the original link is allowed to be part of the
reserved area. Its own registered work specifically avoids that link.
For every other parent, disjointness of the areas gives the same
conclusion without a separate exclusion.
-/

namespace LargeTransversals.Upper.Cube.Ladder.Chains

open Finset Search Inherit Wiring

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    {L : Ladder z M cap j fr group} {Y : Bool → Finset ℕ}
    {ix : Fin j → Bool → Fin t → Fin (slotCount M)}
    {top : Bool → Fin t → ℕ} {π : Wiring.Step j t} {E : Finset V}
    (c : L.Chains Y ix top π E)

theorem bottom_position (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t)) (hj : 0 < j) :
    Wiring.pos (Arrange.low top g c.lo) r k =
      c.p ⟨j-1,by omega⟩ (r.symm k).1 (r.symm k).2 := by
  rw [Wiring.pos,originalIndex,dite_eq_left hj,Arrange.low_slot,c.bottom_lo _ (by dsimp; omega)]

theorem member (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t)) :
    Wiring.pos (Arrange.low top g c.lo) r k ∈ (L.frame j).roots := by
  by_cases hj : 0 < j
  · rw [c.bottom_position _ _ _ hj]
    have mem := c.active ⟨j-1,by omega⟩ (r.symm k).1 (r.symm k).2
    dsimp only at mem
    rw [Nat.sub_add_cancel hj] at mem
    exact mem
  · have zero : j = 0 := by omega
    rw [Wiring.pos,originalIndex,dite_eq_right hj,Arrange.low,ite_eq_left zero,
      show L.frame j = fr from (congrArg L.frame zero).trans L.top]
    exact c.roots _ _

theorem arm_exists (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t)) :
    ∃ i : Fin a.q, z.rootPos i = Wiring.pos (Arrange.low top g c.lo) r k ∧
      (L.frame j).rank (Wiring.pos (Arrange.low top g c.lo) r k) =
        z.d.tail.support.idxOf (z.links.link i).x ∧
      (z.links.link i).verts ⊆ z.P ∪ z.d.support.toFinset ∪
        (L.frame j).tail (Wiring.pos (Arrange.low top g c.lo) r k) :=
  L.bottomFrame.roots _ (c.member _ _ _)

def arm (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t)) :=
  (c.arm_exists r g k).choose

theorem arm_tail (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t))
    {x : V} (hx : x ∈ (z.links.link (c.arm r g k)).verts)
    (off : x ∉ z.P) (avoid : x ∉ z.d.support.toFinset) :
    x ∈ (L.frame j).tail (Wiring.pos (Arrange.low top g c.lo) r k) := by
  have mem := (c.arm_exists r g k).choose_spec.2.2 hx
  exact (mem_union.mp mem).resolve_left fun h => (mem_union.mp h).elim off avoid

theorem arm_in_area (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t))
    {x : V} (hx : x ∈ (z.links.link (c.arm r g k)).verts)
    (off : x ∉ z.P) (avoid : x ∉ z.d.support.toFinset) (hj : 0 < j) :
    x ∈ c.area ⟨j-1,by omega⟩ (r.symm k).1 (r.symm k).2 := by
  have tail := c.arm_tail r g k hx off avoid
  rw [c.bottom_position _ _ _ hj] at tail
  let l : Fin j := ⟨j-1,by omega⟩
  apply (L.layer l).links _ (c.eligible l _ _)
  rw [show L.frame (l.val+1) = L.frame j from congrArg _ (by dsimp [l]; omega)]
  exact tail

theorem arm_cover (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t))
    (x : V) (hx : x ∈ (z.links.link (c.arm r g k)).verts)
    (off : x ∉ z.P) (avoid : x ∉ z.d.support.toFinset) :
    x ∈ region fr E ∨ (j = 0 ∧ x ∈ fr.tail (Wiring.pos (Arrange.low top g c.lo) r k)) := by
  by_cases hj : 0 < j
  · exact Or.inl (c.clean _ _ _ (c.arm_in_area r g k hx off avoid hj))
  · have hz : j = 0 := by omega
    have hx' := c.arm_tail r g k hx off avoid
    rw [show L.frame j = fr from (congrArg L.frame hz).trans L.top] at hx'
    exact Or.inr ⟨hz,hx'⟩

theorem arm_off (r : Wiring.Rank t) (g : Fin t → ℕ) (k : Fin (2*t))
    {l : Fin j} {b : Bool} {i : Fin t} {x : V} (hx : x ∈ (z.links.link (c.arm r g k)).verts)
    (off : x ∉ z.P) (mem : x ∈ c.area l b i)
    (unused : x ∉ (L.frame (l.val+1)).tail (c.p l b i)) : False := by
  have hj : 0 < j := (Nat.zero_le l.val).trans_lt l.isLt
  have avoid := disjoint_left.mp (c.away l b i) mem
  let last : Fin j := ⟨j-1,by omega⟩
  by_cases eq : (l,b,i) = (last,(r.symm k).1,(r.symm k).2)
  · obtain ⟨rfl,e⟩ := Prod.mk.inj eq
    obtain ⟨eb,ei⟩ := Prod.mk.inj e
    have tail := c.arm_tail r g k hx off avoid
    rw [c.bottom_position _ _ _ hj] at tail
    apply unused
    rw [eb,ei,show L.frame (last.val+1) = L.frame j from congrArg _ (by dsimp [last]; omega)]
    exact tail
  · exact disjoint_left.mp (c.separate _ _ _ _ _ _ eq) mem (c.arm_in_area r g k hx off avoid hj)

theorem history (r : Wiring.Rank t) (g h : Fin t → ℕ) (l : Fin j) (b : Bool) (i : Fin t) :
    ∃ W, Registered z.t (c.band l b (π l b i)) (c.area l b (π l b i))
      (Arrange.high top h c.hi (childIndex l b i)) cap W ∧
      ∀ k, ∀ x ∈ (z.links.link (c.arm r g k)).verts, Sum.inl x ∉ W.exterior := by
  obtain ⟨u,e⟩ := c.hits l b i
  have hist := (L.layer l).history _ (c.valid l b i) (ix l b (π l b i)) u
  dsimp only at hist
  rw [e] at hist
  obtain ⟨W,hw⟩ := hist
  rw [c.child_hi]
  refine ⟨W,hw.mono sdiff_subset,?_⟩
  intro k x hx hW
  obtain ⟨v,hv,off,eq⟩ := hw.exterior _ hW
  obtain rfl := Sum.inl.inj eq
  obtain ⟨mem,unused⟩ := mem_sdiff.mp hv
  exact c.arm_off r g k (l:=l) (b:=b) (i:=π l b i) hx off mem unused

/-- Given the order of the actual original roots, all hypotheses for
physical replay hold. The hypothesis follows from the preselected
interval ranks and is independent of the particular representatives. -/
def replay (r : Wiring.Rank t) (g h : Fin t → ℕ)
    (order : StrictMono (fun n => (L.frame j).rank (Wiring.pos (Arrange.low top g c.lo) r n))) :
    Replay.Data z (Arrange.low top g c.lo) (Arrange.high top h c.hi) π r fr E cap where
  arm := c.arm r g
  arm_pos := funext fun k => (c.arm_exists r g k).choose_spec.1
  order := by
    intro m n lt
    exact lt_of_eq_of_lt ((c.arm_exists r g m).choose_spec.2.1.symm)
      (lt_of_lt_of_eq (order lt) (c.arm_exists r g n).choose_spec.2.1)
  arm_cover := c.arm_cover r g
  band := c.band
  area := c.area
  aligned := c.aligned
  slot := c.slot g h
  bound l b i := (c.range l b i).2.2.2
  fixed := c.fixed
  held := c.held
  clean := c.clean
  away := c.away
  separate := c.separate
  stop := c.stop h
  history := c.history r g h

end LargeTransversals.Upper.Cube.Ladder.Chains

end

end
