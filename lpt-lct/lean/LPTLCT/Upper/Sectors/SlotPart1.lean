module

public import LPTLCT.Upper.Search.RamseyTrim
public import LPTLCT.Upper.Search.Interface

@[expose] public section

section

noncomputable section

/-!
# Common digits for a list of positions

For two distinct positions below the height bound, record the most significant
digit at which they differ. A homogeneous list has one common prefix and its
entries lie in distinct children of that prefix. Keeping the digit of one
entry and any actual anchor therefore locates the entry's whole child.
-/

namespace LargeTransversals.Upper.Cube.Slot

variable {B H x y z : ℕ}

/-- Equality, or the index of the first difference reading from the left. -/
def SplitAt (B x y : ℕ) : Option (Fin H) → Prop
  | none => x = y
  | some d => x / B ^ (d.val+1) = y / B ^ (d.val+1) ∧ x / B ^ d.val ≠ y / B ^ d.val

theorem split_exists (hx : x < B^H) (hy : y < B^H) :
    ∃ d : Option (Fin H), SplitAt B x y d := by
  by_cases h : x = y
  · exact ⟨none, h⟩
  have step (n : ℕ) (hn : x / B^n = y / B^n) :
      ∃ d : Fin n, x / B^(d.val+1) = y / B^(d.val+1) ∧ x / B^d.val ≠ y / B^d.val := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.div_one] at hn
      exact (h hn).elim
    | succ n ih =>
      by_cases he : x / B^n = y / B^n
      · obtain ⟨d, hp⟩ := ih he
        exact ⟨d.castSucc, hp⟩
      · exact ⟨⟨n, Nat.lt_succ_self _⟩, hn, he⟩
  obtain ⟨d, hd⟩ := step H ((Nat.div_eq_of_lt hx).trans (Nat.div_eq_of_lt hy).symm)
  exact ⟨some d, hd⟩

def split (H B x y : ℕ) : Option (Fin H) :=
  if h : x < B^H ∧ y < B^H then Classical.choose (split_exists h.1 h.2) else none

theorem split_spec (hx : x < B^H) (hy : y < B^H) :
    SplitAt B x y (split H B x y) := by
  unfold split
  rw [dite_eq_left ⟨hx, hy⟩]
  exact Classical.choose_spec _

theorem SplitAt.symm {d : Option (Fin H)} (h : SplitAt B x y d) : SplitAt B y x d := by
  cases d with
  | none => exact Eq.symm h
  | some d => exact ⟨h.1.symm, h.2.symm⟩

/-- A single digit, at a prescribed depth. Its value in the equality case
has no significance. -/
def digit (hB : 0 < B) (x : ℕ) : Option (Fin H) → Fin B
  | none => ⟨0, hB⟩
  | some d => ⟨x / B^d.val % B, Nat.mod_lt _ hB⟩

/-- Two positions in the same child, or equal when the list is constant. -/
def Together (B x y : ℕ) : Option (Fin H) → Prop
  | none => x = y
  | some d => x / B^d.val = y / B^d.val

/-- Share the prefix above a digit. The anchor may itself be the position
whose prefix is being compared. -/
def Prefix (B x y : ℕ) : Option (Fin H) → Prop
  | none => x = y
  | some d => x / B^(d.val+1) = y / B^(d.val+1)

theorem SplitAt.prefix {d : Option (Fin H)} (h : SplitAt B x y d) : Prefix B x y d := by
  cases d with
  | none => exact h
  | some d => exact h.1

theorem prefix_refl (B x : ℕ) (d : Option (Fin H)) : Prefix B x x d := by
  cases d <;> rfl

theorem together_of_anchor {a : ℕ} {hB : 0 < B} {d : Option (Fin H)}
    (hx : Prefix B x a d) (hy : Prefix B y a d)
    (e : digit hB x d = digit hB y d) : Together B x y d := by
  cases d with
  | none => exact Eq.trans hx (Eq.symm hy)
  | some d =>
    have h : x / B^(d.val+1) = y / B^(d.val+1) := Eq.trans hx (Eq.symm hy)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    have hd : x / B^d.val % B = y / B^d.val % B := congrArg Fin.val e
    exact (Nat.mod_add_div _ _).symm.trans
      ((congrArg₂ (· + ·) hd (congrArg (B * ·) h)).trans (Nat.mod_add_div _ _))

/-- Both chosen entries occupy the same child, and that child misses the
other entry. Hence they compare with the other entry in exactly the same way. -/
theorem Together.lt {d : Option (Fin H)} (h : Together B x y d) (hs : SplitAt B y z d) :
    x < z ↔ y < z := by
  cases d with
  | none => exact (show x = y from h) ▸ Iff.rfl
  | some d =>
    have e : x / B^d.val = y / B^d.val := h
    have hne : y / B^d.val ≠ z / B^d.val := hs.2
    constructor
    · intro hlt
      by_contra! hge
      have h1 := Nat.div_le_div_right (c := B^d.val) hlt.le
      have h2 := Nat.div_le_div_right (c := B^d.val) hge
      exact hne (le_antisymm (e ▸ h1) h2)
    · intro hlt
      by_contra! hge
      have h1 := Nat.div_le_div_right (c := B^d.val) hlt.le
      have h2 := Nat.div_le_div_right (c := B^d.val) hge
      exact hne (le_antisymm h1 (e ▸ h2))

theorem Together.gt {d : Option (Fin H)} (h : Together B x y d) (hs : SplitAt B y z d) :
    z < x ↔ z < y := by
  cases d with
  | none => exact (show x = y from h) ▸ Iff.rfl
  | some d =>
    have e : x / B^d.val = y / B^d.val := h
    have hne : y / B^d.val ≠ z / B^d.val := hs.2
    constructor
    · intro hlt
      by_contra! hge
      have h1 := Nat.div_le_div_right (c := B^d.val) hlt.le
      have h2 := Nat.div_le_div_right (c := B^d.val) hge
      exact hne (le_antisymm h2 (e ▸ h1))
    · intro hlt
      by_contra! hge
      have h1 := Nat.div_le_div_right (c := B^d.val) hlt.le
      have h2 := Nat.div_le_div_right (c := B^d.val) hge
      exact hne (le_antisymm (e ▸ h2) h1)

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Signatures with two guards per place

The coordinate tuple of each candidate has fixed length `c`. Target
coordinates have their own length `w` and may vary between different
occurrences of a signature. In the homogeneous list we keep one guard on
each side of every retained place. This lets us compare different
coordinates without recording a first difference depth for mixed pairs.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset

abbrev Mark := Bool × Bool

def mark (x y : ℕ) : Mark := (decide (x < y), decide (y < x))

theorem mark_symm (x y : ℕ) : mark x y = (mark y x).swap := rfl

theorem mark_lt {x y u v : ℕ} (e : mark x y = mark u v) : x < y ↔ u < v := by
  simpa [mark] using congrArg Prod.fst e

theorem mark_gt {x y u v : ℕ} (e : mark x y = mark u v) : y < x ↔ v < u := by
  simpa [mark] using congrArg Prod.snd e

theorem mark_eq {x y u v : ℕ} (e : mark x y = mark u v) : x = y ↔ u = v := by
  have := mark_lt e
  have := mark_gt e
  omega

theorem mark_between {x z y t : ℕ} (h : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x))
    (e : mark x t = mark y t) : mark z t = mark x t := by
  have := mark_lt e
  have := mark_gt e
  simp only [mark, Prod.mk.injEq, decide_eq_decide]
  omega

/-- The count of unanchored signatures uses only this finite palette and
one digit per retained place and coordinate. -/
abbrev Palette (c w H : ℕ) :=
  ((Fin c → Fin c → Mark) × (Fin c → Fin w → Mark)) ×
    ((Fin c → Option (Fin H)) × (Fin c → Fin c → Mark))

abbrev Code (a c w H B : ℕ) := Palette c w H × (Fin a → Fin c → Fin B)

def demand (a c w H : ℕ) := Search.Ramsey.R (Palette c w H) (3*a+1)

theorem demand_pos (a c w H : ℕ) : 0 < demand a c w H :=
  Search.Ramsey.R_pos _ _

variable {a c w H B : ℕ}

def localColor (X : Fin c → ℕ) (T : Fin w → ℕ) :=
  ((fun i j => mark (X i) (X j)), (fun i j => mark (X i) (T j)))

def pairColor (H B : ℕ) (X Y : Fin c → ℕ) :=
  ((fun i => split H B (X i) (Y i)), (fun i j => mark (X i) (Y j)))

abbrev Rows (a : ℕ) := Fin (3*a)

def left (i : Fin a) : Rows a := ⟨3*i.val, by omega⟩
def mid (i : Fin a) : Rows a := ⟨3*i.val+1, by omega⟩
def right (i : Fin a) : Rows a := ⟨3*i.val+2, by omega⟩

theorem left_mid (i : Fin a) : left i < mid i := by
  simp only [left, mid, Fin.mk_lt_mk]
  omega

theorem mid_right (i : Fin a) : mid i < right i := by
  simp only [mid, right, Fin.mk_lt_mk]
  omega

theorem ordered {i j : Fin a} (h : i < j) : right i < left j := by
  simp only [right, left, Fin.mk_lt_mk]
  omega

theorem mid_strict : StrictMono (mid (a := a)) := by
  intro i j hij
  exact (mid_right i).trans ((ordered hij).trans (left_mid j))

/-- Data for the homogeneous list including its guards. -/
structure Smooth (X : Rows a → Fin c → ℕ) (T : Fin w → ℕ) (u : Code a c w H B) : Prop where
  base : 0 < B
  small : ∀ i p, X i p < B^H
  single : ∀ i, localColor (X i) T = u.1.1
  pairs : ∀ i j, i < j → pairColor H B (X i) (X j) = u.1.2
  digits : ∀ i p, digit base (X (mid i) p) (u.1.2.1 p) = u.2 i p

/-- The unanchored code of a list. The anchor can be any actual retained
position and is fixed when comparing two occurrences. -/
def Logged (X : Fin a → Fin c → ℕ) (T : Fin w → ℕ) (u : Code a c w H B) : Prop :=
  ∃ Y : Rows a → Fin c → ℕ, Smooth Y T u ∧ ∀ i, Y (mid i) = X i

/-- Extract ordered representatives with a common signature. The discarded
last row lets us read vertex colours from the first entries of pairs. -/
theorem extract {α : Type*} [LinearOrder α] {S : Finset α} (hB : 0 < B)
    (x : α → Fin c → ℕ) (t : Fin w → ℕ)
    (small : ∀ z ∈ S, ∀ i, x z i < B^H) (many : demand a c w H ≤ S.card) :
    ∃ (f : Fin a → α) (u : Code a c w H B), StrictMono f ∧ (∀ i, f i ∈ S) ∧
      Logged (fun i => x (f i)) t u := by
  let col (i j : α) : Palette c w H := (localColor (x i) t, pairColor H B (x i) (x j))
  obtain ⟨f, r, inc, mem, he⟩ := Search.Ramsey.homogeneous_finset (n := 3*a+1) many col
  let row (i : Rows a) := f i.castSucc
  have mono : StrictMono row := fun _ _ h => inc (Fin.castSucc_lt_castSucc_iff.mpr h)
  let Y (i : Rows a) := x (row i)
  let u : Code a c w H B := (r, fun i p => digit hB (Y (mid i) p) (r.2.1 p))
  refine ⟨row ∘ mid, u, mono.comp mid_strict, fun i => mem _, Y, ?_, fun _ => rfl⟩
  refine ⟨hB, fun _ p => small _ (mem _) p, ?_, ?_, fun _ _ => rfl⟩
  · intro i
    exact congrArg Prod.fst (he i.castSucc (Fin.last _) (Fin.castSucc_lt_last i))
  · intro i j hij
    exact congrArg Prod.snd (he i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Interchanging representatives of a signature

At a retained place, each coordinate of one occurrence is between the
two corresponding guards of any other occurrence having the same anchor.
The guards compare identically with every coordinate in another triple,
and with every target boundary, so one may choose each place independently.
-/

namespace LargeTransversals.Upper.Cube.Slot

variable {a c w H B : ℕ} {T U : Fin w → ℕ} {u v : Code a c w H B}

namespace Smooth

variable {X Y : Rows a → Fin c → ℕ}

theorem within (h : Smooth X T u) (i : Rows a) (p q : Fin c) :
    mark (X i p) (X i q) = u.1.1.1 p q :=
  congrFun (congrFun (congrArg Prod.fst (h.single i)) p) q

theorem against (h : Smooth X T u) (i : Rows a) (p : Fin c) (q : Fin w) :
    mark (X i p) (T q) = u.1.1.2 p q :=
  congrFun (congrFun (congrArg Prod.snd (h.single i)) p) q

theorem across (h : Smooth X T u) {i j : Rows a} (hij : i < j) (p q : Fin c) :
    mark (X i p) (X j q) = u.1.2.2 p q :=
  congrFun (congrFun (congrArg Prod.snd (h.pairs i j hij)) p) q

theorem separated (h : Smooth X T u) {i j : Rows a} (hne : i ≠ j) (p : Fin c) :
    SplitAt B (X i p) (X j p) (u.1.2.1 p) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e : split H B (X i p) (X j p) = u.1.2.1 p :=
      congrFun (congrArg Prod.fst (h.pairs i j hlt)) p
    rw [← e]
    exact split_spec (h.small i p) (h.small j p)
  · have e : split H B (X j p) (X i p) = u.1.2.1 p :=
      congrFun (congrArg Prod.fst (h.pairs j i hgt)) p
    rw [← e]
    exact (split_spec (h.small j p) (h.small i p)).symm

theorem common (h : Smooth X T u) (i j : Rows a) (p : Fin c) :
    Prefix B (X i p) (X j p) (u.1.2.1 p) := by
  by_cases he : i = j
  · subst j
    exact prefix_refl _ _ _
  · exact (h.separated he p).prefix

theorem together (h : Smooth X T u) (g : Smooth Y U u)
    {n : Fin a} (anchor : X (mid n) = Y (mid n)) (i : Fin a) (p : Fin c) :
    Together B (X (mid i) p) (Y (mid i) p) (u.1.2.1 p) := by
  refine together_of_anchor (h.common (mid i) (mid n) p) ?_
    ((h.digits i p).trans (g.digits i p).symm)
  rw [anchor]
  exact g.common _ _ _

theorem bracket (h : Smooth X T u) (g : Smooth Y U u)
    {n : Fin a} (anchor : X (mid n) = Y (mid n)) (i : Fin a) (p : Fin c) :
    (Y (left i) p ≤ X (mid i) p ∧ X (mid i) p ≤ Y (right i) p) ∨
    (Y (right i) p ≤ X (mid i) p ∧ X (mid i) p ≤ Y (left i) p) := by
  have t := h.together g anchor i p
  have l := g.separated (left_mid i).ne' p
  have r := g.separated (mid_right i).ne p
  have he := (g.across (left_mid i) p p).trans (g.across (mid_right i) p p).symm
  have := mark_lt he
  have := mark_gt he
  have := t.lt l
  have := t.gt l
  have := t.lt r
  have := t.gt r
  omega

theorem cross (h : Smooth X T u) (g : Smooth Y U u)
    {n : Fin a} (anchor : X (mid n) = Y (mid n)) {i j : Fin a} (hij : i < j)
    (p q : Fin c) : mark (X (mid i) p) (Y (mid j) q) = u.1.2.2 p q := by
  have e := g.across ((ordered hij).trans (left_mid j)) p q
  have f := g.across (((left_mid i).trans (mid_right i)).trans
    ((ordered hij).trans (left_mid j))) p q
  exact (mark_between (h.bracket g anchor i p) (f.trans e.symm)).trans f

theorem target (h : Smooth X T u) (g : Smooth Y U u)
    {n : Fin a} (anchor : X (mid n) = Y (mid n))
    (i : Fin a) (p : Fin c) (q : Fin w) :
    mark (X (mid i) p) (U q) = u.1.1.2 p q := by
  have l := g.against (left i) p q
  have r := g.against (right i) p q
  exact (mark_between (h.bracket g anchor i p) (l.trans r.symm)).trans l

end Smooth

namespace Logged

variable {X Y : Fin a → Fin c → ℕ}

theorem within (h : Logged X T u) (i : Fin a) (p q : Fin c) :
    mark (X i p) (X i q) = u.1.1.1 p q := by
  obtain ⟨Z, g, e⟩ := h
  rw [← e]
  exact g.within _ _ _

theorem against (h : Logged X T u) (i : Fin a) (p : Fin c) (q : Fin w) :
    mark (X i p) (T q) = u.1.1.2 p q := by
  obtain ⟨Z, g, e⟩ := h
  rw [← e]
  exact g.against _ _ _

theorem across (h : Logged X T u) {i j : Fin a} (hij : i < j) (p q : Fin c) :
    mark (X i p) (X j q) = u.1.2.2 p q := by
  obtain ⟨Z, g, e⟩ := h
  rw [← e i, ← e j]
  exact g.across (mid_strict hij) _ _

/-- A coordinate is on a fixed side of every target with that code and
anchor, even when the target varies. -/
theorem target (h : Logged X T u) (g : Logged Y U v) (key : u = v)
    {n : Fin a} (anchor : X n = Y n) (i : Fin a) (p : Fin c) (q : Fin w) :
    mark (X i p) (U q) = u.1.1.2 p q := by
  subst v
  obtain ⟨Z, h, e⟩ := h
  obtain ⟨W, g, f⟩ := g
  rw [← e i]
  exact h.target g ((e n).trans (anchor.trans (f n).symm)) _ _ _

/-- The cross-comparison depends only on the two coordinates, provided
the place housing the first precedes the one housing the second. -/
theorem cross (h : Logged X T u) (g : Logged Y U v) (key : u = v)
    {n : Fin a} (anchor : X n = Y n) {i j : Fin a} (hij : i < j)
    (p q : Fin c) : mark (X i p) (Y j q) = u.1.2.2 p q := by
  subst v
  obtain ⟨Z, h, e⟩ := h
  obtain ⟨W, g, f⟩ := g
  rw [← e i, ← f j]
  exact h.cross g ((e n).trans (anchor.trans (f n).symm)) hij p q

/-- Interchange at distinct slots in either order. -/
theorem mix (h : Logged X T u) (g : Logged Y U v) (key : u = v)
    {n : Fin a} (anchor : X n = Y n) {i j : Fin a} (hne : i ≠ j)
    (p q : Fin c) : mark (X i p) (Y j q) = mark (X i p) (X j q) := by
  subst v
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (h.cross g rfl anchor hij p q).trans (h.across hij p q).symm
  · rw [mark_symm (X i p) (Y j q), mark_symm (X i p) (X j q)]
    exact congrArg Prod.swap ((g.cross h rfl anchor.symm hji q p).trans (h.across hji q p).symm)

/-- All comparisons are unchanged when taking both coordinates of a
single place, or taking two distinct places, from another occurrence. -/
theorem preserve (h : Logged X T u) (g : Logged Y U v) (key : u = v)
    (i j : Fin a) (p q : Fin c) : mark (X i p) (X j q) = mark (Y i p) (Y j q) := by
  subst v
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (h.across hij p q).trans (g.across hij p q).symm
  · subst j
    exact (h.within i p q).trans (g.within i p q).symm
  · rw [mark_symm (X i p) (X j q), mark_symm (Y i p) (Y j q)]
    exact congrArg Prod.swap ((h.across hji q p).trans (g.across hji q p).symm)

end Logged

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Fixed thresholds for signatures

For a fixed tuple format the number of places, height and extraction
threshold are independent of the graph size. Only the digit base varies.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Filter Real Search

variable {a c w k H B : ℕ} {δ : ℝ}

theorem size_code (a c w H B : ℕ) :
    Fintype.card (Code a c w H B) = Fintype.card (Palette c w H) * B^(c*a) := by
  change Fintype.card (Palette c w H × (Fin a → Fin c → Fin B)) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, pow_mul]

theorem eventually_logK (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ logK k := by
  filter_upwards [eventually_ge_atTop (2^n)] with k hk
  refine le_of_lt ?_
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hk.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k))

/-- The numerical requirements for either single or paired lists. -/
structure Scale (a c w k H B : ℕ) (δ : ℝ) : Prop where
  base : 0 < B
  span : k^3 < B^H
  enough : demand a c w H ≤ logK k
  count : (Fintype.card (Code a c w H B) : ℝ) ≤ (k : ℝ)^δ

theorem eventually_scale (a c w : ℕ) (hδ : 0 < δ) :
    ∃ H : ℕ, ∀ᶠ k : ℕ in atTop, ∃ B : ℕ, Scale a c w k H B δ := by
  let ε := min δ (1 / 10^8)
  have hε : 0 < ε := lt_min hδ (by positivity)
  obtain ⟨H, hs⟩ := Parents.eventually_scale hε (min_le_right _ _)
    (Nat.succ_pos (c*a))
  refine ⟨H, ?_⟩
  filter_upwards [hs, eventually_logK (demand a c w H),
    Parents.eventually_power (show 0 < ε/100000 by positivity)
      (Fintype.card (Palette c w H))] with k hk ht hp
  obtain ⟨B, s⟩ := hk
  refine ⟨B, s.radix, s.width, ht, ?_⟩
  rw [size_code, Nat.cast_mul, Nat.cast_pow]
  have lo : (1 : ℝ) ≤ B := by exact_mod_cast s.radix
  calc
    _ ≤ (k:ℝ)^(ε/100000) * (k:ℝ)^(ε/100000) :=
      mul_le_mul hp ((pow_le_pow_right₀ lo (Nat.le_succ _)).trans s.list_le)
        (by positivity) (by positivity)
    _ ≤ (k:ℝ)^δ := by
      rw [← rpow_add (zero_lt_one.trans s.large)]
      apply rpow_le_rpow_of_exponent_le s.large.le
      linarith [show ε ≤ δ from min_le_left _ _]

theorem Scale.enough_sq (s : Scale a c w k H B δ) : demand a c w H ≤ (logK k)^2 := by
  rw [sq]
  exact s.enough.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end LargeTransversals.Upper.Cube.Slot

end

end
