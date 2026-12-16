module

public import LPTLCT.Upper.Search.GrowLayer
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Find

@[expose] public section

section

/-!
# A reversal-invariant grid on the rail

Use the common refinement of length-g intervals placed from either
end of the track. The two endpoints have coordinates 0 and N. Reversal
changes every coarse block index b to 2*(N/g)-b.
-/

namespace LargeTransversals.Upper.Search.Grid
open Finset

variable {N g x y z u : ℕ}

def basic (N g x : ℕ) : ℕ := x/g + (N/g - (N-x)/g)

theorem basic_mono (N g : ℕ) : Monotone (basic N g) := by
  intro x y h
  exact Nat.add_le_add (Nat.div_le_div_right h)
    (Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.sub_le_sub_left h _)) _)

theorem basic_bound (g : ℕ) (hx : x ≤ N) : basic N g x ≤ 2*(N/g) := by
  have h := Nat.div_le_div_right (c := g) hx
  rw [basic,two_mul]
  exact Nat.add_le_add h (Nat.sub_le _ _)

theorem basic_sum (g : ℕ) (hx : x ≤ N) :
    basic N g x + basic N g (N-x) = 2*(N/g) := by
  have a := Nat.div_le_div_right (c := g) hx
  have b := Nat.div_le_div_right (c := g) (Nat.sub_le N x)
  unfold basic
  rw [Nat.sub_sub_self hx]
  have eq : ∀ A B C : ℕ, B ≤ A → C ≤ A → B + (A-C) + (C+(A-B)) = 2*A := by
    intros
    omega
  exact eq _ _ _ a b

theorem basic_reverse (g : ℕ) (hx : x ≤ N) :
    basic N g (N-x) = 2*(N/g) - basic N g x := by
  have := basic_sum g hx
  omega

theorem basic_reverse_eq (g : ℕ) (hx : x ≤ N) (hy : y ≤ N) :
    basic N g (N-x) = basic N g (N-y) ↔ basic N g x = basic N g y := by
  have a := basic_sum g hx
  have b := basic_sum g hy
  omega

theorem div_eq (h : basic N g x = basic N g y) : x/g = y/g := by
  have d : Monotone (fun a => N/g - (N-a)/g) := fun _ _ le =>
    Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.sub_le_sub_left le _)) _
  unfold basic at h
  rcases le_total x y with le | le
  · have a := Nat.div_le_div_right (c := g) le
    have b : N/g - (N-x)/g ≤ N/g - (N-y)/g := d le
    omega
  · have a := Nat.div_le_div_right (c := g) le
    have b : N/g - (N-y)/g ≤ N/g - (N-x)/g := d le
    omega

theorem basic_width (hg : 0 < g) (h : basic N g x = basic N g y) : y-x < g := by
  have a := Nat.mod_add_div x g
  have b := Nat.mod_add_div y g
  have c := Nat.mod_lt y hg
  rw [div_eq h] at a
  omega

theorem basic_dist (hg : 0 < g) (h : basic N g x = basic N g y) :
    Nat.dist x y < g := by
  have a := basic_width hg h
  have b := basic_width hg h.symm
  unfold Nat.dist
  omega

theorem basic_total (N g : ℕ) :
    ((Iic N).image (basic N g)).card ≤ 2*(N/g) + 1 := by
  have sub : (Iic N).image (basic N g) ⊆ Iic (2*(N/g)) := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_Iic.mpr (basic_bound g (mem_Iic.mp hx))
  simpa only [Nat.card_Iic] using card_le_card sub

private theorem div_jump (g : ℕ) (h : y ≤ x + u) : y/g ≤ x/g + u/g + 1 :=
  (Nat.div_le_div_right h).trans (Nat.add_div_le_div_add_div_add_one _ _ _)

theorem basic_jump (N g : ℕ) (h : y ≤ x + u) :
    basic N g y ≤ basic N g x + 2*(u/g) + 2 := by
  have a := div_jump g h
  have b := div_jump (x := N-y) (y := N-x) (u := u) g (by omega)
  have c := Nat.div_le_div_right (c := g) (Nat.sub_le N y)
  have d := Nat.div_le_div_right (c := g) (Nat.sub_le N x)
  unfold basic
  omega

/-- Every subinterval of span u meets at most 2*floor(u/g)+3 coarse blocks. -/
theorem basic_local (N g : ℕ) {X : Finset ℕ} (span : ∀ y ∈ X, x ≤ y ∧ y ≤ x+u) :
    (X.image (basic N g)).card ≤ 2*(u/g) + 3 := by
  have sub : X.image (basic N g) ⊆ Icc (basic N g x) (basic N g x + 2*(u/g) + 2) := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr ⟨basic_mono N g (span y hy).1,basic_jump N g (span y hy).2⟩
  refine (card_le_card sub).trans ?_
  rw [Nat.card_Icc]
  omega

theorem basic_interval (N g x z : ℕ) :
    ((Icc x z).image (basic N g)).card ≤ 2*((z-x)/g) + 3 := by
  refine basic_local N g (x := x) ?_
  intro y hy
  obtain ⟨a,b⟩ := mem_Icc.mp hy
  omega

/-- Each reserved coarse block costs at most g actual vertices. -/
theorem basic_load (N : ℕ) (hg : 0 < g) (b : ℕ) :
    ((Iic N).filter (fun x => basic N g x = b)).card ≤ g := by
  let R := (Iic N).filter (fun x => basic N g x = b)
  by_cases h : R.Nonempty
  · let z := R.min' h
    have sub : R ⊆ Ico z (z+g) := by
      intro x hx
      have e : basic N g z = basic N g x :=
        (mem_filter.mp (R.min'_mem h)).2.trans (mem_filter.mp hx).2.symm
      have lt := basic_width hg e
      exact mem_Ico.mpr ⟨min'_le _ x hx,by omega⟩
    refine (card_le_card sub).trans ?_
    rw [Nat.card_Ico]
    omega
  · change R.card ≤ g
    simp [not_nonempty_iff_eq_empty.mp h]

end LargeTransversals.Upper.Search.Grid

end

section

/-!
# Refining the coarse grid at stationary sites

The receiver name is its first coordinate. This makes the name ordered
and pins every stationary site. The last, private refinement is used
only at ordinary points, so it needs only the cut following a wall.
-/

namespace LargeTransversals.Upper.Search.Grid
open Finset
variable {f : ℕ → ℕ} {N g x y z c : ℕ} {K : Finset ℕ}

def first (f : ℕ → ℕ) (x : ℕ) : ℕ := Nat.find (show ∃ y, f y = f x from ⟨x,rfl⟩)

theorem first_spec (f : ℕ → ℕ) (x : ℕ) : f (first f x) = f x :=
  Nat.find_spec (show ∃ y, f y = f x from ⟨x,rfl⟩)

theorem first_le (f : ℕ → ℕ) (x : ℕ) : first f x ≤ x :=
  Nat.find_min' (show ∃ y, f y = f x from ⟨x,rfl⟩) rfl

theorem first_congr (h : f x = f y) : first f x = first f y :=
  le_antisymm (Nat.find_min' _ ((first_spec f y).trans h.symm))
    (Nat.find_min' _ ((first_spec f x).trans h))

theorem first_eq_iff : first f x = first f y ↔ f x = f y := by
  refine ⟨fun eq => ?_,first_congr⟩
  exact (first_spec f x).symm.trans ((congrArg f eq).trans (first_spec f y))

theorem first_mono (mono : Monotone f) : Monotone (first f) := by
  intro a b ab
  by_contra! lt
  have h := mono lt.le
  rw [first_spec f b,first_spec f a] at h
  exact lt.ne (first_congr (le_antisymm h (mono ab)))

def below (K : Finset ℕ) (x : ℕ) : ℕ := (K.filter (fun a => a < x)).card
def upto (K : Finset ℕ) (x : ℕ) : ℕ := (K.filter (fun a => a ≤ x)).card

theorem below_mono (K : Finset ℕ) : Monotone (below K) := by
  intro x y le
  apply card_le_card
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem,lt.trans_le le⟩

theorem upto_mono (K : Finset ℕ) : Monotone (upto K) := by
  intro x y le
  apply card_le_card
  intro a ha
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨mem,lt.trans le⟩

theorem below_lt (hc : c ∈ K) (xc : x ≤ c) (cy : c < y) : below K x < below K y := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨mem,lt⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem,lt.trans (xc.trans_lt cy)⟩
  · intro h
    exact xc.not_gt (mem_filter.mp (h (mem_filter.mpr ⟨hc,cy⟩))).2

theorem upto_lt (hc : c ∈ K) (xc : x < c) (cy : c ≤ y) : upto K x < upto K y := by
  apply card_lt_card
  constructor
  · intro a ha
    obtain ⟨mem,le⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem,le.trans (xc.le.trans cy)⟩
  · intro h
    exact xc.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨hc,cy⟩))).2

theorem upto_same (xy : x ≤ y) (clear : ∀ c ∈ K, x < c → c ≤ y → False) :
    upto K x = upto K y := by
  unfold upto
  congr 1
  apply filter_congr
  intro c hc
  exact ⟨fun le => le.trans xy, fun le => le_of_not_gt (fun lt => clear _ hc lt le)⟩

theorem below_same (xy : x ≤ y) (clear : ∀ c ∈ K, x ≤ c → c < y → False) :
    below K x = below K y := by
  unfold below
  congr 1
  apply filter_congr
  intro c hc
  exact ⟨fun lt => lt.trans_le xy, fun lt => lt_of_not_ge (fun le => clear _ hc le lt)⟩

def rank (N g : ℕ) (K : Finset ℕ) (x : ℕ) := basic N g x + below K x + upto K x

def refined (N g : ℕ) (K : Finset ℕ) : ℕ → ℕ := first (rank N g K)

theorem rank_mono (N g : ℕ) (K : Finset ℕ) : Monotone (rank N g K) :=
  fun _ _ xy => Nat.add_le_add (Nat.add_le_add (basic_mono N g xy) (below_mono K xy))
    (upto_mono K xy)

theorem refined_mono (N g : ℕ) (K : Finset ℕ) : Monotone (refined N g K) :=
  first_mono (rank_mono N g K)

theorem refined_le (N g : ℕ) (K : Finset ℕ) (x : ℕ) : refined N g K x ≤ x :=
  first_le _ _

theorem refined_convex (N g : ℕ) (K : Finset ℕ) : Clear.Convex (refined N g K) N := by
  intro a b c ab bc _ eq
  exact le_antisymm (refined_mono N g K ab) ((refined_mono N g K bc).trans_eq eq.symm)

theorem refined_parts (same : refined N g K x = refined N g K y) :
    basic N g x = basic N g y ∧ below K x = below K y ∧ upto K x = upto K y := by
  have eq : rank N g K x = rank N g K y := first_eq_iff.mp same
  unfold rank at eq
  rcases le_total x y with le | le
  · have a := basic_mono N g le
    have b := below_mono K le
    have c := upto_mono K le
    omega
  · have a := basic_mono N g le
    have b := below_mono K le
    have c := upto_mono K le
    omega

theorem refined_clear (same : refined N g K x = refined N g K z)
    (xz : x < z) (xy : x ≤ y) (yz : y ≤ z) : y ∉ K := by
  intro hy
  obtain ⟨_,lo,hi⟩ := refined_parts same
  rcases yz.eq_or_lt with rfl | lt
  · exact (upto_lt hy xz le_rfl).ne hi
  · exact (below_lt hy xy lt).ne lo

theorem refined_same (xz : x ≤ z) (coarse : basic N g x = basic N g z)
    (clear : ∀ y ∈ K, x ≤ y → y ≤ z → False) : refined N g K x = refined N g K z := by
  apply first_congr
  unfold rank
  rw [coarse, below_same xz (fun y hy a b => clear y hy a b.le),
    upto_same xz (fun y hy a b => clear y hy a.le b)]

theorem refined_single (hx : x ∈ K) (same : refined N g K x = refined N g K y) : x = y := by
  rcases lt_trichotomy x y with lt | eq | gt
  · exact False.elim (refined_clear same lt le_rfl lt.le hx)
  · exact eq
  · exact False.elim (refined_clear same.symm gt gt.le le_rfl hx)

theorem refined_fixed (N g : ℕ) (hx : x ∈ K) : refined N g K x = x := by
  apply Eq.symm
  exact refined_single hx (first_congr (first_spec (rank N g K) x).symm)

theorem refined_side (hc : c ∈ K) (same : refined N g K x = refined N g K y) :
    (c ≤ x ↔ c ≤ y) ∧ (x ≤ c ↔ y ≤ c) := by
  have a : x < y → x ≤ c → c ≤ y → False := fun lt l r => refined_clear same lt l r hc
  have b : y < x → y ≤ c → c ≤ x → False := fun lt l r => refined_clear same.symm lt l r hc
  rcases lt_trichotomy x y with lt | eq | gt
  · have h : ¬ (x ≤ c ∧ c ≤ y) := fun h => a lt h.1 h.2
    omega
  · rw [eq]
    simp
  · have h : ¬ (y ≤ c ∧ c ≤ x) := fun h => b gt h.1 h.2
    omega

theorem refined_width (hg : 0 < g) (eq : refined N g K x = refined N g K y) :
    y-x ≤ g := (basic_width hg (refined_parts eq).1).le

def slot (f : ℕ → ℕ) (walls : Finset ℕ) (x : ℕ) := f x + upto walls x

theorem slot_mono (K : Finset ℕ) (mono : Monotone f) : Monotone (slot f K) :=
  fun _ _ le => Nat.add_le_add (mono le) (upto_mono K le)

theorem slot_parts (mono : Monotone f) (same : slot f K x = slot f K z) :
    f x = f z ∧ upto K x = upto K z := by
  unfold slot at same
  rcases le_total x z with le | le
  · have a := mono le
    have b := upto_mono K le
    omega
  · have a := mono le
    have b := upto_mono K le
    omega

theorem slot_split (xz : x ≤ z) (eq : f x = f z) (diff : slot f K x ≠ slot f K z) :
    ∃ c ∈ K, x < c ∧ c ≤ z := by
  by_contra! bad
  apply diff
  unfold slot
  rw [eq,upto_same xz (fun _ h a b => (bad _ h a).not_ge b)]

theorem slot_between (mono : Monotone f) (same : slot f K x = slot f K z)
    (hx : x ∉ K) (xy : x ≤ y) (yz : y ≤ z) :
    y ∉ K ∧ slot f K x = slot f K y ∧ f x = f y := by
  have eq := le_antisymm (slot_mono K mono xy) ((slot_mono K mono yz).trans_eq same.symm)
  refine ⟨?_,eq,(slot_parts mono eq).1⟩
  intro hy
  exact (upto_lt hy (lt_of_le_of_ne xy (fun e => hx (e ▸ hy))) yz).ne
    (slot_parts mono same).2

end LargeTransversals.Upper.Search.Grid

end

section

/-!
# Global and local counts for refined receivers

Every stationary position gives at most two extra receivers. The same
estimate applies to an arbitrary sparse subset, and on an interval only
the stationary positions belonging to that interval need be charged.
-/

namespace LargeTransversals.Upper.Search.Grid
open Finset

private theorem basic_between {N g x y z : ℕ} (xy : x ≤ y) (yz : y ≤ z)
    (same : basic N g x = basic N g z) : basic N g x = basic N g y :=
  le_antisymm (basic_mono _ _ xy) ((basic_mono _ _ yz).trans_eq same.symm)

theorem refined_card_with (N g : ℕ) (K X L : Finset ℕ)
    (cover : ∀ x ∈ X, ∀ y ∈ X, ∀ c ∈ K, x ≤ c → c ≤ y → c ∈ L) :
    (X.image (refined N g K)).card ≤ (X.image (basic N g)).card + 2*L.card := by
  let R := X.image (fun x => (0,x))
  have pair (f : ℕ → ℕ) : (Clear.pairs R f).card = (X.image f).card := by
    have e : Clear.pairs R f = (X.image f).image (fun x => (0,x)) := by
      simp only [R,Clear.pairs,image_image,Function.comp_def]
    rw [e]
    exact card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  obtain ⟨U,sub,num,rep⟩ := Clear.representatives R (refined N g K)
  have tags : ∀ i x, (i,x) ∈ U → i = 0 ∧ x ∈ X := by
    intro i x hx
    obtain ⟨w,hw,eq⟩ := mem_image.mp (sub hx)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rfl,hw⟩
  have uniq : ∀ i j x, (i,x) ∈ U → (j,x) ∈ U → i = j :=
    fun _ _ _ h k => (tags _ _ h).1.trans (tags _ _ k).1.symm
  let cuts := L ∪ L.image Nat.succ
  have sep : ∀ i x j y, (i,x) ∈ U → (j,y) ∈ U → x < y → basic N g x = basic N g y →
      ∃ c ∈ cuts, basic N g x = basic N g c ∧ x < c ∧ c ≤ y := by
    intro i x j y hx hy xy same
    obtain ⟨rfl,tx⟩ := tags i x hx
    obtain ⟨rfl,ty⟩ := tags j y hy
    have pin : ∃ c ∈ K, x ≤ c ∧ c ≤ y := by
      by_contra! bad
      exact xy.ne (rep 0 x y hx hy (refined_same xy.le same
        (fun _ h a b => (bad _ h a).not_ge b)))
    obtain ⟨c,hc,xc,cy⟩ := pin
    have mem := cover x tx y ty c hc xc cy
    rcases xc.eq_or_lt with rfl | lt
    · have le : x.succ ≤ y := xy
      exact ⟨x.succ,mem_union_right _ (mem_image_of_mem Nat.succ mem),
        basic_between (Nat.le_succ _) le same, Nat.lt_succ_self _, le⟩
    · exact ⟨c,mem_union_left _ mem,basic_between xc cy same,lt,cy⟩
  rw [← pair, ← num, ← pair (basic N g)]
  refine (Clear.separated_le uniq sep).trans (Nat.add_le_add
    (card_le_card (Clear.pairs_mono sub _)) ?_)
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem refined_card (N g : ℕ) (fixed X : Finset ℕ) :
    (X.image (refined N g fixed)).card ≤ (X.image (basic N g)).card + 2*fixed.card :=
  refined_card_with _ _ _ _ _ (fun _ _ _ _ _ h _ _ => h)

theorem refined_total (N g : ℕ) (K : Finset ℕ) :
    ((Iic N).image (refined N g K)).card ≤ 2 * (N/g) + 1 + 2*K.card :=
  (refined_card N g K _).trans (Nat.add_le_add_right (basic_total N g) _)

theorem refined_prefix (N g : ℕ) (K : Finset ℕ) {x z u : ℕ} (width : z ≤ x+u) :
    ((Ico x z).image (refined N g K)).card ≤ 2 * (u/g) + 3 + 2*(K ∩ Ico x z).card := by
  have cover : ∀ a ∈ Ico x z, ∀ b ∈ Ico x z, ∀ c ∈ K, a ≤ c → c ≤ b → c ∈ K ∩ Ico x z := by
    intro a ha b hb c hc ac cb
    exact mem_inter.mpr ⟨hc,mem_Ico.mpr ⟨(mem_Ico.mp ha).1.trans ac,
      cb.trans_lt (mem_Ico.mp hb).2⟩⟩
  exact (refined_card_with N g _ _ _ cover).trans (Nat.add_le_add_right
    (basic_local N g (x := x) (fun _ h => ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2.le.trans width⟩)) _)

end LargeTransversals.Upper.Search.Grid

end

section

noncomputable section

/-!
# Geometric data of a full search

All positions increase towards the far ends of issuing windows. The
rail and the coarse grid stay fixed up to reversal. A search can fix
all candidate windows at all levels before it chooses any one level.
-/

namespace LargeTransversals.Upper.Search.Grid
open Finset SimpleGraph Grow Forbid

def pins (Y : Finset ℕ) (W : ℕ → Window) : Finset ℕ :=
  Y.biUnion (fun i => {i,(W i).lo,(W i).hi})

def allPins (Y J : Finset ℕ) (win : ℕ → ℕ → Window) : Finset ℕ :=
  J.biUnion (fun j => pins Y (win j))

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}

/-- For the first search, R comprises the original links, the pool is
empty and extraBan i contains the link of i and all roots. In subsequent
searches R is the previous reservation, the pool contains all labels,
and extraBan can be empty. -/
structure Data (t : Track G P σ) where
  labels : Finset ℕ
  pool : Finset ℕ
  W : ℕ → Window
  D : Finset V
  R : Finset V
  key : ℕ → Finset V
  extraBan : ℕ → Finset V
  fixed : Finset ℕ
  T : ℕ
  Z : ℕ
  g : ℕ

variable {t : Track G P σ}

namespace Data

variable (A : Data t)

def bases : Finset ℕ := A.labels ∪ A.pool

def stations : Finset ℕ := A.fixed ∪ pins A.bases A.W

def block : ℕ → ℕ := refined t.p.length A.g A.stations

def pre (i : ℕ) : Finset ℕ := Ico i (A.W i).lo
def prefixes : Finset ℕ := A.pool.biUnion A.pre

def walls (i : ℕ) : Finset ℕ := (A.key i ∩ P).image t.idx
def allWalls : Finset ℕ := A.labels.biUnion A.walls
def allKeys : Finset V := A.labels.biUnion A.key

def barriers : Count.Barriers where
  single := A.stations ∩ Iic t.p.length
  pref := A.prefixes.image A.block
  walls := A.walls

def stop : Finset V :=
  A.R ∪ A.allKeys ∪ (A.barriers.single ∪ A.prefixes).image t.p.getVert

def ban (i : ℕ) : Finset V :=
  A.extraBan i ∪ A.key i ∪ (A.pre i).image t.p.getVert

def cfg : Config t where
  labels := A.labels
  T := A.T
  Z := A.Z
  D := A.D
  I i := t.span (A.W i).lo (A.W i).hi
  ban := A.ban
  stop := A.stop
  block := A.block
  slot := Grid.slot A.block A.allWalls

/-- A previously reserved point is either a stationary site or it comes
with its entire coarse block. -/
def Closed : Prop :=
  ∀ x y, x ≤ t.p.length → y ≤ t.p.length →
    basic t.p.length A.g x = basic t.p.length A.g y →
    t.p.getVert x ∈ A.R → x ∈ A.stations ∨ t.p.getVert y ∈ A.R

structure Valid : Prop where
  positive : 0 < A.g
  miss : Disjoint P A.D
  bounds : ∀ i ∈ A.bases, i < (A.W i).lo ∧ (A.W i).lo ≤ (A.W i).hi ∧
    (A.W i).hi ≤ t.p.length
  disjoint : ∀ i ∈ A.bases, ∀ j ∈ A.bases, ∀ x, i ≤ x → x ≤ (A.W i).hi →
    j ≤ x → x ≤ (A.W j).hi → i = j
  old : A.Closed
  extra : ∀ i ∈ A.labels, A.extraBan i ⊆ A.D ∪ A.R

/-- The estimates needed for the numerical fields of Count.Budget.
The local pin count is restricted to each prefix, independently of the
number of cut points elsewhere on the track. -/
structure Fits [Fintype V] (F : Set (Finset V)) (r : Count.Rates) (u h₀ : ℕ) : Prop where
  size : Fintype.card V ≤ r.n
  labels : A.labels.card = r.m
  horizon : A.T = r.T
  limit : A.Z = r.Z
  blocks : 2 * (t.p.length / A.g) + 1 + 2*A.stations.card ≤ r.blocks
  singles : A.stations.card ≤ r.singles
  width : ∀ i ∈ A.pool, (A.W i).lo ≤ i + u
  localPins : ∀ i ∈ A.pool, (A.stations ∩ A.pre i).card ≤ h₀
  prefixes : A.pool.card * (2 * (u / A.g) + 3 + 2 * h₀) ≤ r.prefixBlocks
  preCost : ∀ i ∈ A.bases, h F A.D ((A.pre i).image t.p.getVert) ≤ r.prefixCost
  obstacles : (∑ i ∈ A.labels, (A.key i).card) ≤ r.obstacles
  wall : (A.R ∩ P).card + (∑ i ∈ A.labels, (A.key i).card) + A.stations.card ≤ r.wall
  exclusions : (∑ i ∈ A.labels, h F A.D (A.extraBan i)) +
    (∑ i ∈ A.labels, (A.key i).card) + A.labels.card * r.prefixCost ≤ r.banCost

end Data
end LargeTransversals.Upper.Search.Grid

end

end

section

noncomputable section

/-!
# Fixing all issuing endpoints before choosing a level

The price of keeping every level is linear in the number of levels.
On any one protected prefix only the levels at its own gate contribute.
-/

namespace LargeTransversals.Upper.Search.Grid
open Finset SimpleGraph Grow Forbid

variable {X Y J : Finset ℕ} {W : ℕ → Window} {win : ℕ → ℕ → Window} {x i j u : ℕ}

theorem mem_pins : x ∈ pins Y W ↔ ∃ b ∈ Y, x = b ∨ x = (W b).lo ∨ x = (W b).hi := by
  simp only [pins, mem_biUnion, mem_insert, mem_singleton]

theorem pins_mono (sub : X ⊆ Y) (W : ℕ → Window) : pins X W ⊆ pins Y W := by
  intro x hx
  obtain ⟨b,hb,h⟩ := mem_pins.mp hx
  exact mem_pins.mpr ⟨b,sub hb,h⟩

theorem pins_card (Y : Finset ℕ) (W : ℕ → Window) :
    (pins Y W).card ≤ 3 * Y.card := by
  unfold pins
  refine card_biUnion_le.trans ?_
  rw [Nat.mul_comm, ← sum_const_nat (f := fun _ : ℕ => 3) (fun _ _ => rfl)]
  exact sum_le_sum (fun _ _ => card_le_three)

theorem pins_subset_allPins (sub : X ⊆ Y) (hj : j ∈ J) (win : ℕ → ℕ → Window) :
    pins X (win j) ⊆ allPins Y J win := by
  intro x hx
  exact mem_biUnion.mpr ⟨j,hj,pins_mono sub _ hx⟩

theorem allPins_card (Y J : Finset ℕ) (win : ℕ → ℕ → Window) :
    (allPins Y J win).card ≤ 3 * J.card * Y.card := by
  unfold allPins
  refine card_biUnion_le.trans ((sum_le_sum (fun j _ => pins_card Y (win j))).trans ?_)
  rw [sum_const_nat (f := fun _ : ℕ => 3 * Y.card) (fun _ _ => rfl)]
  exact le_of_eq (by ring)

theorem allPins_local (hi : i ∈ Y) (hj : j ∈ J)
    (width : ∀ l ∈ J, ∀ b ∈ Y, b ≤ (win l b).lo ∧
      (win l b).lo ≤ (win l b).hi ∧ (win l b).hi ≤ b+u)
    (sep : ∀ b ∈ Y, b ≠ i → u < Nat.dist i b) :
    (allPins Y J win ∩ Ico i (win j i).lo).card ≤ 3*J.card := by
  have sub : allPins Y J win ∩ Ico i (win j i).lo ⊆ allPins {i} J win := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_inter.mp hx
    obtain ⟨ix,xi⟩ := mem_Ico.mp hp
    obtain ⟨l,hl,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,e⟩ := mem_pins.mp hx
    have eq : b = i := by
      by_contra ne
      have far := sep b hb ne
      obtain ⟨_,_,_⟩ := width j hj i hi
      obtain ⟨_,_,_⟩ := width l hl b hb
      unfold Nat.dist at far
      rcases e with le | le | le <;> omega
    subst b
    exact mem_biUnion.mpr ⟨l,hl,mem_pins.mpr ⟨i,mem_singleton_self _,e⟩⟩
  simpa only [card_singleton, Nat.mul_one] using
    (card_le_card sub).trans (allPins_card {i} J win)

namespace Data

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {A : Data t}

theorem stations_eq (h : pins A.bases A.W ⊆ A.fixed) : A.stations = A.fixed :=
  union_eq_left.mpr h

theorem block_eq (h : pins A.bases A.W ⊆ A.fixed) :
    A.block = refined t.p.length A.g A.fixed := by
  rw [block,stations_eq h]

theorem stations_card (A : Data t) : A.stations.card ≤ A.fixed.card + 3*A.bases.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left (pins_card _ _) _)

theorem label_base (hi : i ∈ A.labels) : i ∈ A.bases := mem_union_left _ hi
theorem pool_base (hi : i ∈ A.pool) : i ∈ A.bases := mem_union_right _ hi

theorem station_base (hi : i ∈ A.bases) : i ∈ A.stations :=
  mem_union_right _ (mem_pins.mpr ⟨i,hi,Or.inl rfl⟩)

theorem station_lo (hi : i ∈ A.bases) : (A.W i).lo ∈ A.stations :=
  mem_union_right _ (mem_pins.mpr ⟨i,hi,Or.inr (Or.inl rfl)⟩)

theorem station_hi (hi : i ∈ A.bases) : (A.W i).hi ∈ A.stations :=
  mem_union_right _ (mem_pins.mpr ⟨i,hi,Or.inr (Or.inr rfl)⟩)

theorem block_label (hi : i ∈ A.labels) : A.block i = i :=
  refined_fixed _ _ (station_base (label_base hi))

theorem block_station (hx : x ∈ A.stations) : A.block x = x := refined_fixed _ _ hx

theorem block_le (A : Data t) (x : ℕ) : A.block x ≤ x := refined_le _ _ _ _

theorem block_mono (A : Data t) : Monotone A.block := refined_mono _ _ _

theorem block_curve {y : ℕ} (eq : A.block x = A.block y) :
    basic t.p.length A.g x = basic t.p.length A.g y := (refined_parts eq).1

theorem block_clear {y z : ℕ} (eq : A.block x = A.block z) (xz : x < z)
    (xy : x ≤ y) (yz : y ≤ z) : y ∉ A.stations := refined_clear eq xz xy yz

theorem block_single {y : ℕ} (hx : x ∈ A.stations) (eq : A.block x = A.block y) : x = y :=
  refined_single hx eq

theorem block_pre {y : ℕ} (hi : i ∈ A.bases) (eq : A.block x = A.block y) :
    x ∈ A.pre i ↔ y ∈ A.pre i := by
  rw [pre,mem_Ico,mem_Ico]
  have a := (refined_side (station_base hi) eq).1
  have b := (refined_side (station_lo hi) eq).1
  omega

theorem block_window {y : ℕ} (hi : i ∈ A.bases) (eq : A.block x = A.block y) :
    (A.W i).contains x ↔ (A.W i).contains y :=
  and_congr (refined_side (station_lo hi) eq).1 (refined_side (station_hi hi) eq).2

theorem block_extended {y : ℕ} (hi : i ∈ A.bases) (eq : A.block x = A.block y) :
    x ∈ Icc i (A.W i).hi ↔ y ∈ Icc i (A.W i).hi := by
  rw [mem_Icc,mem_Icc]
  exact and_congr (refined_side (station_base hi) eq).1 (refined_side (station_hi hi) eq).2

end Data
end LargeTransversals.Upper.Search.Grid

end

end

section

noncomputable section

/-!
# Windows and stops on a marked track

All the positional tests are made on the original finite rail. A position
is outside its label's prefix even when it is an endpoint of the issuing
window. The prefixes of the entire pool are protected.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {A : Data t} {i j x y z : ℕ} {v : V}

theorem mem_walls : x ∈ A.walls i ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ A.key i := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨k,p⟩ := mem_inter.mp hw
    rw [t.getVert_idx p]
    exact ⟨t.idx_le p,k⟩
  · rintro ⟨hx,key⟩
    exact mem_image.mpr ⟨_,mem_inter.mpr ⟨key,t.mem x⟩,t.idx_getVert hx⟩

theorem mem_allWalls : x ∈ A.allWalls ↔ x ≤ t.p.length ∧ t.p.getVert x ∈ A.allKeys := by
  constructor
  · intro h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    have w := mem_walls.mp hx
    exact ⟨w.1,mem_biUnion.mpr ⟨i,hi,w.2⟩⟩
  · rintro ⟨hx,h⟩
    obtain ⟨i,hi,key⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,mem_walls.mpr ⟨hx,key⟩⟩

theorem mem_stop : v ∈ A.stop ↔ v ∈ A.R ∨ v ∈ A.allKeys ∨
    v ∈ A.barriers.single.image t.p.getVert ∨ v ∈ A.prefixes.image t.p.getVert := by
  rw [stop, image_union, mem_union, mem_union, mem_union, or_assoc]

theorem old_stop (hv : v ∈ A.R) : v ∈ A.stop := mem_stop.mpr (Or.inl hv)

theorem key_stop (hi : i ∈ A.labels) (hv : v ∈ A.key i) : v ∈ A.stop :=
  mem_stop.mpr (Or.inr (Or.inl (mem_biUnion.mpr ⟨i,hi,hv⟩)))

theorem key_ban (i : ℕ) (hv : v ∈ A.key i) : v ∈ A.ban i :=
  mem_union_left _ (mem_union_right _ hv)

theorem extra_ban (i : ℕ) (hv : v ∈ A.extraBan i) : v ∈ A.ban i :=
  mem_union_left _ (mem_union_left _ hv)

theorem station_stop (hs : x ∈ A.stations) (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ A.stop :=
  mem_stop.mpr (Or.inr (Or.inr (Or.inl (mem_image_of_mem t.p.getVert
    (mem_inter.mpr ⟨hs,mem_Iic.mpr hx⟩)))))

theorem pre_stop (hi : i ∈ A.pool) (hx : x ∈ A.pre i) : t.p.getVert x ∈ A.stop :=
  mem_stop.mpr (Or.inr (Or.inr (Or.inr (mem_image_of_mem t.p.getVert
    (mem_biUnion.mpr ⟨i,hi,hx⟩)))))

theorem pre_ban (h : x ∈ A.pre i) : t.p.getVert x ∈ A.ban i :=
  mem_union_right _ (mem_image_of_mem _ h)

theorem start_subset (A : Data t) : A.cfg.starts ⊆ P := by
  intro v hv
  obtain ⟨i,_,h⟩ := Config.mem_starts.mp hv
  exact t.span_subset (A.W i).lo (A.W i).hi h

theorem of_station_projection (proj : ∀ x ≤ t.p.length, t.p.getVert x ∈ A.R → x ∈ A.stations) :
    A.Closed :=
  fun x _ hx _ _ mem => Or.inl (proj x hx mem)

theorem old_block (old : A.Closed) (hx : x ≤ t.p.length) (hy : y ≤ t.p.length)
    (eq : A.block x = A.block y) (hit : t.p.getVert x ∈ A.R) : t.p.getVert y ∈ A.R := by
  rcases old x y hx hy (block_curve eq) hit with station | h
  · rwa [← block_single station eq]
  · exact h

theorem prefix_iff (A : Data t) :
    A.block x ∈ A.barriers.pref ↔ x ∈ A.prefixes := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    obtain ⟨j,hj,pre⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨j,hj,(block_pre (pool_base hj) eq).mp pre⟩
  · exact fun h => mem_image_of_mem _ h

namespace Valid

variable (q : A.Valid)
include q

theorem in_pre (hi : i ∈ A.bases) (h : x ∈ A.pre i) :
    i ≤ x ∧ x < (A.W i).lo ∧ x ≤ (A.W i).hi ∧ x ≤ t.p.length := by
  obtain ⟨ix,xl⟩ := mem_Ico.mp h
  obtain ⟨_,a,b⟩ := q.bounds _ hi
  exact ⟨ix,xl,xl.le.trans a,xl.le.trans (a.trans b)⟩

theorem pre_bound (hx : x ∈ A.prefixes) : x ≤ t.p.length := by
  obtain ⟨b,hb,h⟩ := mem_biUnion.mp hx
  exact (q.in_pre (pool_base hb) h).2.2.2

theorem pre_uniq (hi : i ∈ A.bases) (hj : j ∈ A.bases)
    (hx : x ∈ A.pre i) (hy : x ∈ A.pre j) : i = j :=
  q.disjoint i hi j hj x (q.in_pre hi hx).1 (q.in_pre hi hx).2.2.1
    (q.in_pre hj hy).1 (q.in_pre hj hy).2.2.1

theorem issued (hi : i ∈ A.labels) (h : v ∈ A.cfg.I i) :
    v ∈ P ∧ (A.W i).contains (t.idx v) :=
  (t.mem_span_iff (q.bounds _ (label_base hi)).2.2).mp h

theorem at_start (hi : i ∈ A.labels) (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ A.cfg.I i ↔ (A.W i).contains x := by
  change t.p.getVert x ∈ t.span (A.W i).lo (A.W i).hi ↔ _
  rw [t.mem_span_iff (q.bounds _ (label_base hi)).2.2,t.idx_getVert hx]
  exact and_iff_right (t.mem x)

theorem no_prefix (hi : i ∈ A.labels) (hv : v ∈ A.cfg.I i) (hj : j ∈ A.bases) :
    v ∉ (A.pre j).image t.p.getVert := by
  intro h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨jx,lo,hi',bound⟩ := q.in_pre hj hx
  obtain ⟨ll,rr⟩ := (q.at_start hi bound).mp hv
  have eq := q.disjoint i (label_base hi) j hj x
    ((q.bounds _ (label_base hi)).1.le.trans ll) rr jx hi'
  exact lo.not_ge (eq ▸ ll)

theorem no_protected (hv : v ∈ A.cfg.starts) : v ∉ A.prefixes.image t.p.getVert := by
  intro hit
  obtain ⟨i,hi,hv⟩ := Config.mem_starts.mp hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hit
  obtain ⟨j,hj,pre⟩ := mem_biUnion.mp hx
  exact q.no_prefix hi hv (pool_base hj) (mem_image_of_mem _ pre)

theorem stop_at (hx : x ≤ t.p.length) :
    t.p.getVert x ∈ A.stop ↔ t.p.getVert x ∈ A.R ∨ t.p.getVert x ∈ A.allKeys ∨
      x ∈ A.stations ∨ x ∈ A.prefixes := by
  constructor
  · intro h
    rcases mem_stop.mp h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      obtain ⟨s,a⟩ := mem_inter.mp hy
      exact Or.inr (Or.inr (Or.inl (t.hp.getVert_injOn (mem_Iic.mp a) hx e ▸ s)))
    · obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact Or.inr (Or.inr (Or.inr (t.hp.getVert_injOn (q.pre_bound hy) hx e ▸ hy)))
  · rintro (h | h | h | h)
    · exact old_stop h
    · exact mem_stop.mpr (Or.inr (Or.inl h))
    · exact station_stop h hx
    · exact mem_stop.mpr (Or.inr (Or.inr (Or.inr (mem_image_of_mem _ h))))

theorem setup : Setup A.cfg where
  inside i _ := t.span_subset (A.W i).lo (A.W i).hi
  unique i hi j hj _ hv hw :=
    q.disjoint i (label_base hi) j (label_base hj) _
      ((q.bounds _ (label_base hi)).1.le.trans (q.issued hi hv).2.1)
      (q.issued hi hv).2.2 ((q.bounds _ (label_base hj)).1.le.trans (q.issued hj hw).2.1)
      (q.issued hj hw).2.2
  free i hi v hv hn := by
    have off : v ∉ A.D := disjoint_left.mp q.miss (q.issued hi hv).1
    refine ⟨off,?_⟩
    intro h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact hn (old_stop ((mem_union.mp (q.extra i hi h)).resolve_left off))
      · exact hn (key_stop hi h)
    · exact q.no_prefix hi hv (label_base hi) h

end Valid
end LargeTransversals.Upper.Search.Grid.Data

end

end

section

noncomputable section

/-!
# The actual terrain and reservations for a forward search

An entire receiver is either in an old reservation or outside it.
Protected prefixes and issuing windows are unions of receivers too.
Inside an ordinary receiver only private obstacles can split a slot.
-/

namespace LargeTransversals.Upper.Search.Grid.Data
open Finset SimpleGraph Grow Forbid

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {A : Data t} {i j x y z : ℕ} {v : V}

theorem clear_of_regular (cx : A.cfg.Regular x) : x ∉ A.allWalls := by
  intro hit
  exact cx.2.1 (mem_stop.mpr (Or.inr (Or.inl (mem_allWalls.mp hit).2)))

theorem regular_outside (cx : A.cfg.Regular x) : A.block x ∉ A.barriers.pref := by
  intro hit
  exact cx.2.1 (mem_stop.mpr (Or.inr (Or.inr
    (Or.inr (mem_image_of_mem t.p.getVert ((A.prefix_iff).mp hit))))))

namespace Valid

variable (q : A.Valid)
include q

theorem regular_of_block (cx : A.cfg.Regular x) (hy : y ≤ t.p.length)
    (eq : A.block x = A.block y) (clear : y ∉ A.allWalls) : A.cfg.Regular y := by
  refine ⟨hy,?_,?_⟩
  · intro h
    apply cx.2.1
    rcases (q.stop_at hy).mp h with old | obstacle | station | pre
    · exact old_stop (old_block q.old hy cx.1 eq.symm old)
    · exact False.elim (clear (mem_allWalls.mpr ⟨hy,obstacle⟩))
    · exact station_stop (block_single station eq.symm ▸ station) cx.1
    · have hit := (A.prefix_iff).mpr pre
      rw [← eq] at hit
      exact False.elim (regular_outside cx hit)
  · intro h
    obtain ⟨a,ha,mem⟩ := Config.mem_starts.mp h
    have atY := (q.at_start ha hy).mp mem
    exact cx.2.2 (Config.mem_starts.mpr ⟨a,ha,(q.at_start ha cx.1).mpr
      ((block_window (label_base ha) eq).mpr atY)⟩)

theorem terrain : Terrain A.cfg A.barriers A.W A.g where
  toSetup := q.setup
  bounds _ hi := (q.bounds _ (label_base hi)).2
  start_eq _ _ := rfl
  short _ _ _ _ eq := refined_width q.positive eq
  convex := refined_convex _ _ _
  slot x y z cx cz same xy yz := by
    obtain ⟨clear,e,b⟩ := slot_between A.block_mono same (clear_of_regular cx) xy yz
    exact ⟨q.regular_of_block cx (yz.trans cz.1) b clear,e,b⟩
  own i hi _ _ _ _ e := (block_window (label_base hi) e).mp
  ban _ _ _ mem := key_ban _ (mem_walls.mp mem).2
  stop _ hi _ mem := key_stop hi (mem_walls.mp mem).2
  outside _ cx := regular_outside cx
  split _ _ _ _ lt same diff := slot_split lt.le same diff

theorem reservationsOf {fixed : Finset ℕ} (sub : fixed ⊆ A.stations) :
    Reservations A.cfg A.barriers A.W A.pool A.key A.R fixed where
  miss := q.miss
  old _ h _ := old_stop h
  obstacle _ hi _ h _ := key_stop hi h
  forbidden _ _ _ h _ := key_ban _ h
  wall _ _ _ hx h := mem_walls.mpr ⟨hx,h⟩
  fixed_stop _ h hx := station_stop (sub h) hx
  single _ h _ _ _ e := block_single (sub h) e
  prefix_stop _ hi _ _ a b := pre_stop hi (mem_Ico.mpr ⟨a,b⟩)
  prefix_ban _ _ _ _ _ a b := pre_ban (mem_Ico.mpr ⟨a,b⟩)
  prefix_block _ hi _ _ _ _ e a b :=
    mem_Ico.mp ((block_pre (pool_base hi) e).mp (mem_Ico.mpr ⟨a,b⟩))
  prefix_unique _ hi _ hj _ _ a b c d :=
    q.pre_uniq (pool_base hi) (pool_base hj) (mem_Ico.mpr ⟨a,b⟩) (mem_Ico.mpr ⟨c,d⟩)

theorem reservations :
    Reservations A.cfg A.barriers A.W A.pool A.key A.R A.stations :=
  q.reservationsOf (Subset.refl _)

theorem fixed_reservations :
    Reservations A.cfg A.barriers A.W A.pool A.key A.R A.fixed :=
  q.reservationsOf subset_union_left

end Valid

/-- In the original search, the old set consists of link vertices. -/
theorem original {link : ℕ → Finset V} {fixed : Finset ℕ}
    (roots : A.labels ⊆ fixed) (cover : A.R ⊆ A.labels.biUnion link)
    (onRail : ∀ i ∈ A.labels, ∀ v ∈ link i, v ∈ P → t.idx v = i)
    (own : ∀ i ∈ A.labels, link i ⊆ A.extraBan i)
    (one : Single t A.labels A.W link A.D A.R fixed A.T) :
    Original A.cfg A.W A.R fixed link where
  rail x hx mem := by
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp (cover mem)
    have eq := onRail i hi _ h (t.mem x)
    rw [t.idx_getVert hx] at eq
    exact eq.symm ▸ roots hi
  links _ mem _ _ := mem_biUnion.mp (cover mem)
  ban i hi _ h _ _ := extra_ban _ (own i hi h)
  single := one

end LargeTransversals.Upper.Search.Grid.Data

end

end
