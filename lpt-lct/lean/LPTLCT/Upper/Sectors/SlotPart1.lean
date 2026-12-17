module

public import LPTLCT.Upper.Sectors.ReturnPart1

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

section

noncomputable section

/-!
# Ordered classes of children

The pivot is an actual sampled parent. For each child the candidate list
has `r` consecutive slots with `b` choices in each one. One slot from a
child and a different slot from any child of the same pivot are strictly
separated in both orders. Additional coordinates can record earlier
positions, with fixed comparisons to all the target boundaries.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Search

variable {V ι : Type*} {m r b c w k : ℕ} {δ : ℝ}
    {G : Finset V} {P : V → Finset (Fin m)} {pos rank : Fin m → ℕ}
    {X : Fin m → Fin c → ℕ} {T : V → Fin w → ℕ}

/-- An ordered partition of the retained gates by sampled pivot. -/
structure Panel (G : Finset V) (P : V → Finset (Fin m))
    (pos rank : Fin m → ℕ) (X : Fin m → Fin c → ℕ) (T : V → Fin w → ℕ)
    (r b k : ℕ) (δ : ℝ) where
  keep : Finset V
  pivot : V → Fin m
  pick : V → Fin r → Fin b → Fin m
  forward : Bool
  signs : Fin w → Mark
  extra : Fin c → Fin w → Mark
  sub : keep ⊆ G
  large : (G.card : ℝ) ≤ (k : ℝ)^δ * keep.card
  central : ∃ (i : Fin r) (j : Fin b), ∀ y, pivot y = pick y i j
  selected : ∀ y ∈ keep, ∀ i j, pick y i j ∈ P y
  inside : ∀ y ∈ keep, ∀ i, StrictMono (fun j => pos (pick y i j))
  ordered : ∀ y ∈ keep, ∀ z ∈ keep, pivot y = pivot z →
    ∀ i i', i < i' → ∀ j j', pos (pick y i j) < pos (pick z i' j')
  oriented : ∀ y ∈ keep, ∀ z ∈ keep, pivot y = pivot z →
    ∀ i i', i < i' → ∀ j j',
      if forward then rank (pick y i j) < rank (pick z i' j')
      else rank (pick z i' j') < rank (pick y i j)
  against : ∀ y ∈ keep, ∀ z ∈ keep, pivot y = pivot z →
    ∀ i j p, mark (pos (pick y i j)) (T z p) = signs p
  side : ∀ y ∈ keep, ∀ z ∈ keep, pivot y = pivot z →
    ∀ i j p q, mark (X (pick y i j) p) (T z q) = extra p q

namespace Panel

variable (A : Panel G P pos rank X T r b k δ)

theorem parent {y : V} (hy : y ∈ A.keep) : A.pivot y ∈ P y := by
  obtain ⟨i, j, h⟩ := A.central
  rw [h]
  exact A.selected y hy i j

theorem classes {Q : Finset (Fin m)} (inPool : ∀ y ∈ G, P y ⊆ Q) :
    A.keep.image A.pivot ⊆ Q := by
  rintro u hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
  exact inPool y (A.sub hy) (A.parent hy)

theorem cap (limit : ∀ i, (G.filter (fun y => i ∈ P y)).card ≤ k) (i : Fin m) :
    (A.keep.filter (fun y => A.pivot y = i)).card ≤ k := by
  refine le_trans (card_le_card ?_) (limit i)
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨A.sub hy, he ▸ A.parent hy⟩

theorem inherited {g : Fin m → ι}
    (constant : ∀ y ∈ G, ∀ p ∈ P y, ∀ q ∈ P y, g p = g q)
    {y z : V} (hy : y ∈ A.keep) (_hz : z ∈ A.keep) (same : A.pivot y = A.pivot z)
    (i : Fin r) (j : Fin b) : g (A.pick y i j) = g (A.pivot z) := by
  rw [← same]
  exact constant y (A.sub hy) _ (A.selected y hy i j) _ (A.parent hy)

/-- The option sets used in the inherited single-group tests. -/
def options (i : Fin r) (y : V) : Finset (Fin m) := univ.image (A.pick y i)

theorem options_sub {y : V} (hy : y ∈ A.keep) (i : Fin r) : A.options i y ⊆ P y := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := mem_image.mp hp
  exact A.selected y hy i j

theorem number {y : V} (hy : y ∈ A.keep) (i : Fin r) : (A.options i y).card = b := by
  have hinj : Function.Injective (A.pick y i) := fun _ _ he =>
    (A.inside y hy i).injective (congrArg pos he)
  rw [options, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem compare_options {y z : V} (hy : y ∈ A.keep) (hz : z ∈ A.keep)
    (same : A.pivot y = A.pivot z) {i i' : Fin r} (h : i < i')
    {p q : Fin m} (hp : p ∈ A.options i y) (hq : q ∈ A.options i' z) : pos p < pos q := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hp
  obtain ⟨j', _, rfl⟩ := mem_image.mp hq
  exact A.ordered y hy z hz same i i' h j j'

end Panel

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Selection in physical order

Extract a list independently at each gate. Pigeonhole only the unanchored
part of the signature. The actual middle parents are left available to name
the classes.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Search

variable {a c w k H B m : ℕ} {δ : ℝ}

/-- Extraction in the order of a prescribed injective coordinate. -/
theorem extractBy {α : Type*} [Nonempty α] {S : Finset α} (hB : 0 < B)
    (pos : α → ℕ) (x : α → Fin c → ℕ) (t : Fin w → ℕ)
    (distinct : Set.InjOn pos (S : Set α))
    (small : ∀ z ∈ S, ∀ i, x z i < B^H) (many : demand a c w H ≤ S.card) :
    ∃ (f : Fin a → α) (u : Code a c w H B), StrictMono (pos ∘ f) ∧ (∀ i, f i ∈ S) ∧
      Logged (fun i => x (f i)) t u := by
  have get (p) (hp : p ∈ S.image pos) : ∃ z ∈ S, pos z = p := mem_image.mp hp
  choose! back accepted eq using get
  have bound (p) (hp : p ∈ S.image pos) : ∀ i, x (back p) i < B^H :=
    small _ (accepted p hp)
  have enough : demand a c w H ≤ (S.image pos).card := by
    rw [card_image_iff.mpr distinct]
    exact many
  obtain ⟨f, u, mono, sub, logged⟩ := extract hB (x ∘ back) t bound enough
  refine ⟨back ∘ f, u, ?_, fun i => accepted _ (sub i), logged⟩
  intro i j hij
  simp only [Function.comp_apply, eq _ (sub i), eq _ (sub j)]
  exact mono hij

variable {V : Type*}

structure Selection (G : Finset V) (P : V → Finset (Fin m)) (pos : Fin m → ℕ)
    (X : Fin m → Fin c → ℕ) (T : V → Fin w → ℕ)
    (a k H B : ℕ) (δ : ℝ) where
  keep : Finset V
  row : V → Fin a → Fin m
  code : Code a c w H B
  sub : keep ⊆ G
  large : (G.card : ℝ) ≤ (k : ℝ)^δ * keep.card
  accepted : ∀ y ∈ keep, ∀ i, row y i ∈ P y
  mono : ∀ y ∈ keep, StrictMono (pos ∘ row y)
  logged : ∀ y ∈ keep, Logged (X ∘ row y) (T y) code

/-- All lists have the same signature up to their anchors. -/
theorem Scale.select (s : Scale a c w k H B δ) (hm : 0 < m)
    (G : Finset V) (P : V → Finset (Fin m)) (pos : Fin m → ℕ)
    (X : Fin m → Fin c → ℕ) (T : V → Fin w → ℕ)
    (distinct : ∀ y ∈ G, Set.InjOn pos (P y : Set (Fin m)))
    (small : ∀ y ∈ G, ∀ z ∈ P y, ∀ i, X z i ≤ k^3)
    (many : ∀ y ∈ G, (logK k)^2 ≤ (P y).card) :
    Nonempty (Selection G P pos X T a k H B δ) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero B := ⟨s.base.ne'⟩
  have takeOne (y) (hy : y ∈ G) := extractBy s.base pos X (T y) (distinct y hy)
    (fun z hz i => (small y hy z hz i).trans_lt s.span) (s.enough_sq.trans (many y hy))
  choose! row code mono sub sig using takeOne
  let f (u : Code a c w H B) := (G.filter (fun y => code y = u)).card
  obtain ⟨u, _, biggest⟩ := exists_max_image univ f univ_nonempty
  let Y := G.filter (fun y => code y = u)
  have count : G.card ≤ Fintype.card (Code a c w H B) * Y.card := by
    calc
      _ = ∑ v, f v := card_eq_sum_card_fiberwise (f := code) (fun _ _ => mem_univ _)
      _ ≤ (univ : Finset (Code a c w H B)).card • f u := sum_le_card_nsmul _ _ _ biggest
      _ = _ := by rw [smul_eq_mul, card_univ]
  refine ⟨⟨Y, row, u, filter_subset _ _, ?_, fun y hy => sub y (mem_filter.mp hy).1,
    fun y hy => mono y (mem_filter.mp hy).1, ?_⟩⟩
  · exact (show (G.card:ℝ) ≤ (Fintype.card (Code a c w H B):ℝ) * Y.card by
      exact_mod_cast count).trans (mul_le_mul_of_nonneg_right s.count (Nat.cast_nonneg _))
  · intro y hy
    rw [← (mem_filter.mp hy).2]
    exact sig y (mem_filter.mp hy).1

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Common ordered slots in each pivot class

The two compulsory coordinates are physical position and the second
order (the attachment on the initial cycle at level zero). All further
coordinates compare uniformly with the boundary of the next window.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Search Filter

variable {V : Type*} {r b c w k H B m : ℕ} {δ : ℝ}

private def place (i : Fin r) (j : Fin b) : Fin (r*b) :=
  ⟨i.val*b+j.val, by
    have h := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

private theorem place_lt {i i' : Fin r} (hi : i < i') (j j' : Fin b) :
    place i j < place i' j' := by
  have h := Nat.mul_le_mul_right b hi
  rw [Nat.succ_mul] at h
  change i.val*b+j.val < i'.val*b+j'.val
  omega

private theorem place_inc (i : Fin r) : StrictMono (place (b := b) i) :=
  fun _ _ hj => Nat.add_lt_add_left hj _

private def center {n : ℕ} (hn : 0 < n) : Fin n := ⟨n/2, Nat.div_lt_self hn (by decide)⟩

private def tuple (pos rank : Fin m → ℕ) (X : Fin m → Fin c → ℕ)
    (p : Fin m) : Fin (c+2) → ℕ :=
  Fin.cons (pos p) (Fin.cons (rank p) (X p))

private theorem tuple_bound {pos rank : Fin m → ℕ} {X : Fin m → Fin c → ℕ} {p : Fin m}
    (hp : pos p ≤ k^3) (hr : rank p ≤ k^3) (hx : ∀ i, X p i ≤ k^3) :
    ∀ i, tuple pos rank X p i ≤ k^3 := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [tuple] using hp
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [tuple] using hr
    · simpa [tuple] using hx j

private theorem oriented {x y x' y' : ℕ} {z : Mark}
    (hne : x ≠ y) (e : mark x y = z) (e' : mark x' y' = z) :
    if z.1 then x' < y' else y' < x' := by
  subst z
  have := mark_lt e'
  have := mark_gt e'
  simp only [mark, decide_eq_true_eq]
  split <;> omega

/-- Form classes by the middle representative of the middle slot. -/
theorem Scale.panel (s : Scale (r*b) (c+2) w k H B δ)
    (hr : 0 < r) (hb : 0 < b) (hm : 0 < m)
    (G : Finset V) (P : V → Finset (Fin m)) (pos rank : Fin m → ℕ)
    (X : Fin m → Fin c → ℕ) (T : V → Fin w → ℕ)
    (distinct : ∀ y ∈ G, Set.InjOn pos (P y : Set (Fin m)))
    (second : ∀ y ∈ G, Set.InjOn rank (P y : Set (Fin m)))
    (small : ∀ y ∈ G, ∀ z ∈ P y, pos z ≤ k^3 ∧ rank z ≤ k^3 ∧ ∀ i, X z i ≤ k^3)
    (many : ∀ y ∈ G, (logK k)^2 ≤ (P y).card) :
    Nonempty (Panel G P pos rank X T r b k δ) := by
  have ht (y) (hy : y ∈ G) (p) (hp : p ∈ P y) :=
    tuple_bound (small y hy p hp).1 (small y hy p hp).2.1 (small y hy p hp).2.2
  obtain ⟨L⟩ := s.select hm G P pos (tuple pos rank X) T distinct ht many
  let n := place (center hr) (center hb)
  let rankId : Fin (c+2) := (0 : Fin (c+1)).succ
  let f (y : V) (i : Fin r) (j : Fin b) := L.row y (place i j)
  let p (y : V) := L.row y n
  have same {y z} (he : p y = p z) :
      (tuple pos rank X ∘ L.row y) n = (tuple pos rank X ∘ L.row z) n :=
    congrArg (tuple pos rank X) he
  refine ⟨⟨L.keep, p, f, (L.code.1.2.2 rankId rankId).1, L.code.1.1.2 0,
    fun i => L.code.1.1.2 i.succ.succ, L.sub, L.large, ⟨center hr, center hb, fun _ => rfl⟩,
    fun y hy _ _ => L.accepted y hy _, fun y hy i => (L.mono y hy).comp (place_inc i),
    ?_, ?_, ?_, ?_⟩⟩
  · intro y hy z hz he i i' hii j j'
    have h := place_lt hii j j'
    have e := (L.logged y hy).mix (L.logged z hz) rfl (same he) h.ne 0 0
    have hmixed := (mark_lt e).mpr (by simpa [tuple] using L.mono y hy h)
    simpa [f, tuple] using hmixed
  · intro y hy z hz he i i' hii j j'
    have h := place_lt hii j j'
    have e := (L.logged y hy).across h rankId rankId
    have e' := (L.logged y hy).cross (L.logged z hz) rfl (same he) h rankId rankId
    have hne : rank (L.row y (place i j)) ≠ rank (L.row y (place i' j')) := by
      intro er
      have ep := second y (L.sub hy) (L.accepted y hy _) (L.accepted y hy _) er
      exact (L.mono y hy h).ne (congrArg pos ep)
    simp only [Function.comp_apply, rankId, tuple, Fin.cons_succ, Fin.cons_zero] at e e'
    exact oriented hne e e'
  · intro y hy z hz he i j q
    have h := (L.logged y hy).target (L.logged z hz) rfl (same he) (place i j) 0 q
    simpa [tuple, f] using h
  · intro y hy z hz he i j a q
    have h := (L.logged y hy).target (L.logged z hz) rfl (same he) (place i j) a.succ.succ q
    simpa [tuple, f] using h

/-- One asymptotic threshold suffices for every gate set and position
assignment of this format, at every stage with this fixed arity. -/
theorem eventually_panel (hr : 0 < r) (hb : 0 < b) (c w : ℕ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (m : ℕ), 0 < m →
      ∀ (G : Finset V) (P : V → Finset (Fin m)) (pos rank : Fin m → ℕ)
        (X : Fin m → Fin c → ℕ) (T : V → Fin w → ℕ),
        (∀ y ∈ G, Set.InjOn pos (P y : Set (Fin m))) →
        (∀ y ∈ G, Set.InjOn rank (P y : Set (Fin m))) →
        (∀ y ∈ G, ∀ z ∈ P y, pos z ≤ k^3 ∧ rank z ≤ k^3 ∧ ∀ i, X z i ≤ k^3) →
        (∀ y ∈ G, (logK k)^2 ≤ (P y).card) →
        Nonempty (Panel G P pos rank X T r b k δ) := by
  obtain ⟨H, hH⟩ := eventually_scale (r*b) (c+2) w hδ
  filter_upwards [hH] with k hk m hm
  obtain ⟨B, s⟩ := hk
  exact s.panel hr hb hm

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# The next grouped gate pool in actual coordinates

Each new group is named by the physical position of its pivot. Applying
the previous group map to this name gives the predecessor group directly.
The row selector is also kept, so that the arrival in the old search can
be recovered without choosing any inverse.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Search

variable {ξ : ℝ} {m r b k H : ℕ} {good : Finset ℕ}
    {parents : ℕ → Finset (Fin m)} {sample : Finset (Fin m)}
    {pos : Fin m ↪ ℕ} {rank ga : ℕ → ℕ}

/-- The selection and all its uniform estimates. H is the original number
of gates before any thinning at the current stage. -/
structure Pool (ξ : ℝ) (k H r b : ℕ) (good : Finset ℕ)
    (parents : ℕ → Finset (Fin m)) (sample : Finset (Fin m))
    (pos : Fin m ↪ ℕ) (rank ga : ℕ → ℕ) where
  keep : Finset ℕ
  group : ℕ → ℕ
  pick : ℕ → Fin r → Fin b → Fin m
  up : Bool
  sub : keep ⊆ good
  lower : (H : ℝ) ≤ (keep.card : ℝ) * (k : ℝ)^(η ξ/4)
  upper : keep.card ≤ H
  growth : (m : ℝ) * (k : ℝ)^(gain ξ/2) ≤ keep.card
  mlo : (k : ℝ)^(1 - η ξ) ≤ keep.card
  mhi : (keep.card : ℝ) ≤ (k : ℝ)^(2 - ξ + η ξ)
  groups : (keep.image group).card ≤ sample.card
  few : ((keep.image group).card : ℝ) * (k : ℝ)^(1 - 100 * η ξ) ≤ keep.card
  cap : ∀ p, (keep.filter (fun y => group y = p)).card ≤ k
  pivot : ∀ y ∈ keep, ∃ i ∈ sample, i ∈ parents y ∧ group y = pos i
  chosen : ∀ y ∈ keep, ∀ i a, pick y i a ∈ sample
  eligible : ∀ y ∈ keep, ∀ i a, pick y i a ∈ parents y
  same : ∀ y ∈ keep, ∀ i a, ga (pos (pick y i a)) = ga (group y)
  inside : ∀ y ∈ keep, ∀ i, StrictMono (fun a => pos (pick y i a))
  ordered : ∀ y ∈ keep, ∀ z ∈ keep, group y = group z →
    ∀ i i', i < i' → ∀ a a', pos (pick y i a) < pos (pick z i' a')
  oriented : ∀ y ∈ keep, ∀ z ∈ keep, group y = group z →
    ∀ i i', i < i' → ∀ a a',
      if up then rank (pos (pick y i a)) < rank (pos (pick z i' a'))
      else rank (pos (pick z i' a')) < rank (pos (pick y i a))

namespace Pool

variable (A : Pool ξ k H r b good parents sample pos rank ga)

/-- All protected parent positions, not only the ones used by some row. -/
def pool (_A : Pool ξ k H r b good parents sample pos rank ga) := sample.image pos

def option (y : ℕ) (i : Fin r) (a : Fin b) := pos (A.pick y i a)

theorem supplies (y : ℕ) (hy : y ∈ A.keep) (i : Fin r) (a : Fin b) :
    A.option y i a ∈ A.pool :=
  mem_image_of_mem _ (A.chosen y hy i a)

theorem group_in_pool (y : ℕ) (hy : y ∈ A.keep) : A.group y ∈ A.pool := by
  obtain ⟨p,hp,_,e⟩ := A.pivot y hy
  exact mem_image.mpr ⟨p,hp,e.symm⟩

theorem name_inherited (y : ℕ) (hy : y ∈ A.keep) (i : Fin r) (a : Fin b) :
    ga (A.option y i a) = ga (A.group y) :=
  A.same y hy i a

/-- Further restrictions of the gate set do not raise the group cap. -/
theorem cap_of_subset {Y : Finset ℕ} (h : Y ⊆ A.keep) (p : ℕ) :
    (Y.filter (fun y => A.group y = p)).card ≤ k :=
  (card_le_card (filter_subset_filter _ h)).trans (A.cap p)

theorem groups_of_subset {Y : Finset ℕ} (h : Y ⊆ A.keep) :
    (Y.image A.group).card ≤ sample.card :=
  (card_le_card (image_mono _ h)).trans A.groups

end Pool

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Order compression for the physical row indices

Only the order of the two positions enters the new classes. Compress both
positions to initial segments before applying the signature theorem. This
avoids any separate bound on the old frame's provisional rank function.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Search

variable {r b m k H B : ℕ} {δ : ℝ}

private def trim (f : Fin m → ℕ) (i : Fin m) : ℕ :=
  (univ.filter fun j => f j < f i).card

private theorem trim_le (f : Fin m → ℕ) (i : Fin m) : trim f i ≤ m :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem trim_lt_of_lt {f : Fin m → ℕ} {i j : Fin m} (h : f i < f j) :
    trim f i < trim f j := by
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hl, e⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl, e.trans h⟩
  · intro sub
    have hi := sub (show i ∈ univ.filter (fun l => f l < f j) from
      mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (lt_irrefl _) (mem_filter.mp hi).2

private theorem trim_lt {f : Fin m → ℕ} {i j : Fin m} : trim f i < trim f j ↔ f i < f j := by
  refine ⟨?_,trim_lt_of_lt⟩
  intro h
  by_contra! he
  have hsub : univ.filter (fun l => f l < f j) ⊆ univ.filter (fun l => f l < f i) := by
    intro l hl
    obtain ⟨hl, e⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl,e.trans_le he⟩
  exact h.not_ge (card_le_card hsub)

private theorem trim_inj {f : Fin m → ℕ} (hf : Function.Injective f) :
    Function.Injective (trim f) := by
  intro i j eq
  apply hf
  rcases lt_trichotomy (f i) (f j) with h | h | h
  · exact ((trim_lt_of_lt h).ne eq).elim
  · exact h
  · exact ((trim_lt_of_lt h).ne' eq).elim

def blank {α : Type*} (_ : α) : Fin 0 → ℕ := Fin.elim0

/-- No restriction on the magnitude of physical coordinates is required. -/
theorem Scale.empty_panel (s : Scale (r*b) 2 0 k H B δ)
    (hr : 0 < r) (hb : 0 < b) (hm : 0 < m) (hi : m ≤ k^3)
    (Y : Finset ℕ) (P : ℕ → Finset (Fin m)) (pos : Fin m ↪ ℕ) (rank : ℕ → ℕ)
    (second : Function.Injective (rank ∘ pos))
    (many : ∀ y ∈ Y, (logK k)^2 ≤ (P y).card) :
    Nonempty (Panel Y P pos (rank ∘ pos) blank blank r b k δ) := by
  let f := rank ∘ pos
  have small (y) (_ : y ∈ Y) (i) (_ : i ∈ P y) :
      trim pos i ≤ k^3 ∧ trim f i ≤ k^3 ∧ ∀ q, blank i q ≤ k^3 :=
    ⟨(trim_le _ _).trans hi,(trim_le _ _).trans hi,fun q => Fin.elim0 q⟩
  obtain ⟨A⟩ := s.panel (c := 0) hr hb hm Y P (trim pos) (trim f) blank blank
    (fun _ _ => (trim_inj pos.injective).injOn)
    (fun _ _ => (trim_inj second).injOn) small many
  refine ⟨⟨A.keep,A.pivot,A.pick,A.forward,A.signs,A.extra,A.sub,A.large,A.central,A.selected,
    ?_, ?_, ?_, fun _ _ _ _ _ _ _ p => Fin.elim0 p, fun _ _ _ _ _ _ _ p => Fin.elim0 p⟩⟩
  · exact fun y hy i _ _ h => trim_lt.mp (A.inside y hy i h)
  · exact fun y hy z hz e i j h p q => trim_lt.mp (A.ordered y hy z hz e i j h p q)
  · intro y hy z hz e i j h p q
    simpa only [trim_lt] using A.oriented y hy z hz e i j h p q

end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Budget for all ordered classes together

The raw gate count pays for thinning and return. The common signature
costs at most another eighth of η. The number of new groups is charged
to the actual sampled positions even when many gates have one pivot.
-/

namespace LargeTransversals.Upper.Cube.Slot

open Finset Filter Real Search

variable {ξ : ℝ} {k M H m r b : ℕ}

structure PoolScale (ξ : ℝ) (k M r b : ℕ) : Prop where
  returns : ReturnScale ξ k M
  sample : Sampling.Scale ξ k
  slots : 0 < r
  choices : 0 < b
  digit : ∃ n B, Scale (r*b) 2 0 k n B (η ξ/8)

theorem eventually_poolScale (hξ : 0 < ξ) (small : ξ ≤ 1/1000)
    (M : ℕ) (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop, PoolScale ξ k M r b := by
  have hp : 0 < η ξ / 8 := by unfold η; positivity
  obtain ⟨n,hn⟩ := eventually_scale (r*b) 2 0 hp
  filter_upwards [hn, eventually_returnScale hξ small M,
    Sampling.eventually_scale hξ small] with k hk ret sm
  exact ⟨ret, sm, hr, hb, n, hk⟩

namespace PoolScale

variable (s : PoolScale ξ k M r b)
include s

theorem raise {y : ℕ} (h : (H : ℝ) ≤ (y : ℝ) * (k : ℝ)^(η ξ/4)) :
    (H : ℝ) ≤ (y : ℝ) * (k : ℝ)^(99 * η ξ) :=
  h.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.returns.base
    (by linarith [s.sample.eta_pos])) (Nat.cast_nonneg _))

private theorem retained {y u : ℕ}
    (many : (H : ℝ) ≤ (k : ℝ)^(η ξ/16) * y)
    (large : (y : ℝ) ≤ (k : ℝ)^(η ξ/8) * u) :
    (H : ℝ) ≤ (u : ℝ) * (k : ℝ)^(η ξ/4) := by
  refine (many.trans (mul_le_mul_of_nonneg_left large (by positivity))).trans ?_
  rw [← mul_assoc, ← rpow_add s.returns.positive, mul_comm]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.returns.base
    (by linarith [s.sample.eta_pos])) (Nat.cast_nonneg _)

private theorem rows_le (hi : (m : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ)) : m ≤ k^3 := by
  have h : (m : ℝ) ≤ (k : ℝ)^(3 : ℝ) := hi.trans
    (rpow_le_rpow_of_exponent_le s.returns.base (by unfold η; linarith [s.sample.pos]))
  norm_num at h
  exact_mod_cast h

/-- The graph-independent part of the class transition. -/
theorem thin {raw good : Finset ℕ} {parents : ℕ → Finset (Fin m)}
    {weight : Fin m → ℝ} (pos : Fin m ↪ ℕ) (rank ga : ℕ → ℕ)
    (ranked : Function.Injective (rank ∘ pos))
    (U : Sampling.Reserved ξ k raw parents (ga ∘ pos) weight)
    (sub : good ⊆ U.keep)
    (mlo : (k : ℝ)^(1-η ξ) ≤ m) (mhi : (m : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ))
    (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ H)
    (upper : raw.card ≤ H) (cap : (H : ℝ) ≤ (k : ℝ)^(2-ξ+η ξ))
    (many : (H : ℝ) ≤ (k : ℝ)^(η ξ/16) * good.card)
    (limit : ∀ i, (raw.filter fun y => i ∈ parents y).card ≤ k) :
    Nonempty (Pool ξ k H r b good parents U.sample pos rank ga) := by
  have hp : 0 < m := Nat.cast_pos.mp ((rpow_pos_of_pos s.returns.positive _).trans_le mlo)
  obtain ⟨n,B,code⟩ := s.digit
  obtain ⟨A⟩ := code.empty_panel s.slots s.choices hp (s.rows_le mhi)
    good U.options pos rank ranked (fun y hy => U.supply y (sub hy))
  let name (y : ℕ) := pos (A.pivot y)
  have live {y : ℕ} (hy : y ∈ A.keep) : y ∈ U.keep := sub (A.sub hy)
  have pv (y : ℕ) (hy : y ∈ A.keep) : ∃ i ∈ U.sample, i ∈ parents y ∧ name y = pos i :=
    ⟨_, U.chosen y (live hy) (A.parent hy), U.source y (live hy) (A.parent hy), rfl⟩
  have grouped : (A.keep.image name).card ≤ U.sample.card := by
    have inside : A.keep.image name ⊆ U.sample.image pos := by
      intro p hp
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      obtain ⟨i,hi,_,e⟩ := pv y hy
      exact mem_image.mpr ⟨i,hi,e.symm⟩
    exact (card_le_card inside).trans card_image_le
  have limit' (p : ℕ) : (A.keep.filter (fun y => name y = p)).card ≤ k := by
    by_cases h : ∃ y ∈ A.keep, name y = p
    · obtain ⟨y,_,rfl⟩ := h
      refine le_trans (card_le_card ?_) (limit (A.pivot y))
      intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      have eq := pos.injective (show pos (A.pivot x) = pos (A.pivot y) from e)
      exact mem_filter.mpr ⟨U.sub (live hx), eq ▸ U.source x (live hx) (A.parent hx)⟩
    · have e : A.keep.filter (fun y => name y = p) = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        intro y hy
        exact h ⟨y,mem_filter.mp hy⟩
      rw [e,card_empty]
      exact Nat.zero_le _
  have lower := s.retained many A.large
  have enough := s.raise lower
  have gain' := s.sample.next_growth growth (s.sample.retained_for_wall enough)
  have ge : (m : ℝ) ≤ A.keep.card :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow s.returns.base
      (by unfold gain; linarith [s.sample.pos] : 0 ≤ gain ξ/2))).trans gain'
  have upper' := (card_le_card (A.sub.trans (sub.trans U.sub))).trans upper
  refine ⟨⟨A.keep,name,A.pick,A.forward,A.sub,lower,upper',gain',mlo.trans ge,
    (Nat.cast_le.mpr upper').trans cap,grouped,
    s.sample.next_groups U upper enough grouped,limit',pv,?_,?_,?_,A.inside,?_,?_⟩⟩
  · exact fun y hy i a => U.chosen y (live hy) (A.selected y hy i a)
  · exact fun y hy i a => U.source y (live hy) (A.selected y hy i a)
  · exact fun y hy i a => U.same y (live hy) _ (A.selected y hy i a) _ (A.parent hy)
  · exact fun y hy z hz e => A.ordered y hy z hz (pos.injective e)
  · exact fun y hy z hz e => A.oriented y hy z hz (pos.injective e)

end PoolScale
end LargeTransversals.Upper.Cube.Slot

end

end

section

noncomputable section

/-!
# Complete class transition from a returned sample

The common sample and its reservation are kept intact. On the good gates
the only further loss is from choosing a common unanchored signature.
The new groups are indexed by coordinates on the original track.
-/

namespace LargeTransversals.Upper.Cube.Slot

open SimpleGraph Finset Filter Search Search.Schedule

universe u

variable {ξ : ℝ} {k M m j s Δ r b g : ℕ}
    {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
    {R : Field G F z.d.support.toFinset m s (logK k)}
    {B : Bucket R Δ (Cube.width ξ k)} {weight : Fin m → ℝ}
    {old wall : Finset V} {area : Fin m → Finset V}

namespace PoolScale

variable (q : PoolScale ξ k M r b)
include q

/-- For a wall already priced, use its dirty block estimate directly. -/
theorem from_returned (lv : Cube.Level ξ k m s R)
    (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ B.gates.card)
    (limit : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    (raw : Raw z B) (pos : Fin m ↪ ℕ) (rank ga : ℕ → ℕ)
    (ranked : Function.Injective (rank ∘ pos))
    (U : Sampling.Reserved ξ k raw.raw raw.parents (ga ∘ pos) weight)
    (E : Returned z wall k j U.keep)
    (dirty : ((Reserve.blocks z.t (z.d.length/(100*a.scale)) wall).card : ℝ) *
      (k : ℝ)^(η ξ) ≤ B.gates.card) (bad : a.bad ≤ k) :
    Nonempty (Pool ξ k B.gates.card r b E.good raw.parents U.sample pos rank ga) :=
  q.thin pos rank ga ranked U E.sub lv.mlo lv.mhi growth raw.upper
    ((Nat.cast_le.mpr (card_le_card B.sub)).trans lv.terminals)
    (raw.many U q.returns q.sample.pos lv growth dirty bad E) (raw.row_degree limit)

/-- Use the sample charge to pay for all new walls and the return losses.
The wall budget can be renewed for any later thinning still satisfying
the stated retention bound. -/
theorem prepare (std : Standard k (scale M) a)
    (mesh : g = z.d.length/(100*a.scale)) (lv : Cube.Level ξ k m s R)
    (growth : (m : ℝ) * (k : ℝ)^(gain ξ) ≤ B.gates.card)
    (limit : ∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k)
    (raw : Raw z B) (pos : Fin m ↪ ℕ) (rank ga : ℕ → ℕ)
    (ranked : Function.Injective (rank ∘ pos))
    (hwall : Sampling.WallBudget ξ k m z.t g old)
    (charge : (∑ i, Sampling.areaCharge z.t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2-ξ/3))
    (U : Sampling.Reserved ξ k raw.raw raw.parents (ga ∘ pos)
      (Sampling.areaCharge z.t g k area))
    (E : Returned z (Sampling.nextWall z.t g old area U.sample) k j U.keep) :
    ∃ A : Pool ξ k B.gates.card r b E.good raw.parents U.sample pos rank ga,
      Sampling.WallBudget ξ k A.keep.card z.t g (Sampling.nextWall z.t g old area U.sample) ∧
      ∀ m' : ℕ, (B.gates.card : ℝ) ≤ (m' : ℝ) * (k : ℝ)^(99*η ξ) →
        Sampling.WallBudget ξ k m' z.t g (Sampling.nextWall z.t g old area U.sample) := by
  have hm := Nat.cast_pos.mp ((Real.rpow_pos_of_pos q.returns.positive _).trans_le lv.mlo)
  have hg : 0 < g := mesh.symm ▸ q.returns.mesh_pos z std
  obtain ⟨dirty,renew⟩ := q.sample.pay hwall hg hm growth raw.upper charge U
  have bad : a.bad ≤ k := std.bad.le.trans (Nat.div_le_self _ _)
  obtain ⟨A⟩ := q.from_returned lv growth limit raw pos rank ga ranked U E
    (by rw [← mesh]; exact dirty) bad
  exact ⟨A,renew _ (q.sample.retained_for_wall (q.raise A.lower)),
    fun m' h => renew m' (q.sample.retained_for_wall h)⟩

end PoolScale

/-- The eventual statement is uniform in all physical graphs, input sizes,
depths and row systems. Only the two fixed arities and depth budget enter
the threshold. -/
theorem eventually_pool (hξ : 0 < ξ) (small : ξ ≤ 1/1000)
    (M : ℕ) (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ k : ℕ in atTop,
      ∀ {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
        {F : Set (Finset V)} {X : Finset V} {a : ArmParams} {z : Arms G F X 0 a}
        {m s j g Δ : ℕ} {R : Field G F z.d.support.toFinset m s (logK k)}
        {B : Bucket R Δ (Cube.width ξ k)} {old : Finset V} {area : Fin m → Finset V},
        Standard k (scale M) a → g = z.d.length/(100*a.scale) → Cube.Level ξ k m s R →
        (m : ℝ) * (k : ℝ)^(gain ξ) ≤ B.gates.card →
        (∀ i, (B.gates.filter (fun y => i ∈ B.parents y)).card ≤ k) →
        ∀ (raw : Raw z B) (pos : Fin m ↪ ℕ) (rank ga : ℕ → ℕ),
          Function.Injective (rank ∘ pos) →
          Sampling.WallBudget ξ k m z.t g old →
          (∑ i, Sampling.areaCharge z.t g k area i) ≤ (m : ℝ) * (k : ℝ)^(2-ξ/3) →
          ∀ (U : Sampling.Reserved ξ k raw.raw raw.parents (ga ∘ pos)
              (Sampling.areaCharge z.t g k area))
            (E : Returned z (Sampling.nextWall z.t g old area U.sample) k j U.keep),
            ∃ A : Pool ξ k B.gates.card r b E.good raw.parents U.sample pos rank ga,
              Sampling.WallBudget ξ k A.keep.card z.t g
                (Sampling.nextWall z.t g old area U.sample) := by
  filter_upwards [eventually_poolScale hξ small M hr hb] with k q
  intro V _ _ G F X a z m s j g Δ R B old area std mesh lv growth limit raw pos rank ga
    ranked hwall charge U E
  obtain ⟨A,hA,_⟩ := q.prepare std mesh lv growth limit raw pos rank ga ranked hwall charge U E
  exact ⟨A,hA⟩

end LargeTransversals.Upper.Cube.Slot

end

end
