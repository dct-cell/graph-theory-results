module

public import LPTLCT.Upper.Search.Initial

@[expose] public section

section

noncomputable section

/-!
# Finite budget of the initial search

Each root incurs the cost of its own link, all root positions and
a single extra unit for the prefix. There are no protected prefix
blocks or private obstacle sets in this generation.
-/

namespace LargeTransversals.Upper.Search.Initial
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}

variable {ξ : ℝ} {k c scale : ℕ}

private theorem div_log (k : ℕ) {i j : ℕ} (h : i ≤ j) : k / logK k ^ j ≤ k / logK k ^ i := by
  have lp : 0 < logK k := Nat.succ_pos _
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp h)).trans (Nat.mul_div_le _ _)

theorem prefix_cost (st : Standard k scale b) (sched : ClockBill.Scale ξ k c) :
    logK k ^ (3*c+3) ≤ b.s := by
  have lp : 0 < logK k := Nat.succ_pos _
  rw [st.s]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
  rw [← pow_add]
  exact sched.prefix

theorem one_budget (st : Standard k scale b) (sched : ClockBill.Scale ξ k c) :
    (b.f + b.q + 1) * 1000 ≤ b.s := by
  let u := k / logK k ^ 11
  have lp : 0 < logK k := Nat.succ_pos _
  have pos : 1 ≤ u := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
    rw [one_mul]
    exact (Nat.pow_le_pow_right lp (by omega : 11 ≤ 3*c+11)).trans sched.prefix
  have hq : b.q ≤ u := by rw [st.q]; exact div_log _ (by decide)
  have hf : b.f ≤ u := st.f.trans (div_log _ (by decide))
  have large : 3000 ≤ logK k ^ 3 :=
    (by decide : 3000 ≤ (2000:ℕ)^3).trans (Nat.pow_le_pow_left sched.wide 3)
  calc
    _ ≤ 3000 * u := by omega
    _ ≤ logK k ^ 3 * u := Nat.mul_le_mul_right _ large
    _ ≤ b.s := by
      rw [st.s]
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos lp)).mpr
      rw [mul_right_comm,← pow_add]
      exact Nat.mul_div_le _ _

theorem exclusions (st : Standard k scale b) (sched : ClockBill.Scale ξ k c) :
    b.q * (b.f + b.q) + b.q ≤ b.q * b.s / 1000 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
  rw [← Nat.mul_succ, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (one_budget st sched)

end LargeTransversals.Upper.Search.Initial

end

end

section

/-!
# Direct one-connection and two-connection tests

The new intervals are directed to the right in the coordinates here.
Their parent intervals point left. In a two-connection test, zero is
the older connection and one is the newer one.
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct

abbrev Gap := ℕ × ℕ

def Valid (n : ℕ) (x : Gap) : Prop := x.1 < x.2 ∧ x.2 ≤ n

def Pos (pos : Fin 2 → ℕ) (s t : ℕ) : Prop :=
  (pos 0 = s ∧ pos 1 = t) ∨ (pos 0 = t ∧ pos 1 = s)

def tag (x : Gap) (a b : ℕ) : Splice.Cut := ⟨x.1,x.2,a,b⟩

def initial (x y : Gap) : List Splice.Cut := [tag x 12 0,tag y 12 0]

def two (gatesFirst : Bool) (x y u v : Gap) : List Splice.Cut :=
  if gatesFirst then [tag x 6 0,tag u 6 12,tag y 7 0,tag v 7 12]
  else [tag u 6 12,tag x 6 0,tag v 7 12,tag y 7 0]

def three (gatesFirst oldFirst : Bool) (y a b u v : Gap) : List Splice.Cut :=
  let gates := [tag y 0 1,tag a 7 1,tag b 6 0]
  let parents := if oldFirst then [tag u 6 12,tag v 7 12] else [tag v 7 12,tag u 6 12]
  if gatesFirst then gates ++ parents else parents ++ gates

variable {x y a b u v : Gap} {c : Splice.Cut} {gatesFirst oldFirst : Bool}

theorem initial_mem : c ∈ initial x y ↔ c = tag x 12 0 ∨ c = tag y 12 0 := by
  simp [initial]

theorem two_mem : c ∈ two gatesFirst x y u v ↔
    c = tag x 6 0 ∨ c = tag y 7 0 ∨ c = tag u 6 12 ∨ c = tag v 7 12 := by
  cases gatesFirst <;> simp [two, or_comm, or_left_comm]

theorem three_mem : c ∈ three gatesFirst oldFirst y a b u v ↔
    c = tag y 0 1 ∨ c = tag a 7 1 ∨ c = tag b 6 0 ∨ c = tag u 6 12 ∨ c = tag v 7 12 := by
  cases gatesFirst <;> cases oldFirst <;> simp [three, or_comm, or_left_comm, or_assoc]

theorem initial_mem_gap (h : c ∈ initial x y) : (c.lo,c.hi) = x ∨ (c.lo,c.hi) = y := by
  rcases initial_mem.mp h with rfl | rfl <;> simp [tag]

theorem two_mem_gap (h : c ∈ two gatesFirst x y u v) :
    (c.lo,c.hi) = x ∨ (c.lo,c.hi) = y ∨ (c.lo,c.hi) = u ∨ (c.lo,c.hi) = v := by
  rcases two_mem.mp h with rfl | rfl | rfl | rfl <;> simp [tag]

theorem three_mem_gap (h : c ∈ three gatesFirst oldFirst y a b u v) :
    (c.lo,c.hi) = y ∨ (c.lo,c.hi) = a ∨ (c.lo,c.hi) = b ∨ (c.lo,c.hi) = u ∨ (c.lo,c.hi) = v := by
  rcases three_mem.mp h with rfl | rfl | rfl | rfl | rfl <;> simp [tag]

@[simp] theorem initial_length : (initial x y).length = 2 := rfl

@[simp] theorem two_length : (two gatesFirst x y u v).length = 4 := by
  cases gatesFirst <;> rfl

@[simp] theorem three_length : (three gatesFirst oldFirst y a b u v).length = 5 := by
  cases gatesFirst <;> cases oldFirst <;> rfl

end LargeTransversals.Upper.Search.Pattern.Direct

end

section

/-!
# Reading the actual circuit of an earlier generation in either direction

The marks, the exception set, and all off-track vertices are unchanged.
Only coordinates of current cuts and rail positions have to be reflected.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Splice Restore

namespace Pattern

variable {n x : ℕ} {cs : List Splice.Cut}

theorem flip_clear (rev : Bool) (h : Splice.Layout n cs) (hx : x ≤ n)
    (off : ∀ c ∈ cs, x ≠ c.lo ∧ x ≠ c.hi) :
    ∀ c ∈ flipSites rev n cs, flip rev n x ≠ c.lo ∧ flip rev n x ≠ c.hi := by
  cases rev
  · exact off
  · intro c hc
    obtain ⟨q,hq,rfl⟩ := mem_mirror.mp hc
    have bounds := h.valid q hq
    have clear := off q hq
    simp only [flip, ↓reduceIte, Splice.Cut.flip]
    omega

theorem oriented_loss (rev : Bool) (h : Splice.Layout n cs) :
    loss (flipSites rev n cs) = loss cs := flip_loss rev h

end Pattern

namespace Inherit
open Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
  {σ r i x : ℕ} {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
  {E : Finset V} {selected : Finset Band} {rev : Bool} {spent : ℕ}

/-- Supply all current-track obligations in its own coordinates. -/
theorem After.ofOriented {t : Track G P σ} {A : Frame t} (rev : Bool)
    (cycle : q.IsCycle)
    (ends : s(.inl (oriented t rev).x,.inr 0) ∈ q.edges ∧
      s(.inl (oriented t rev).y,.inr 0) ∈ q.edges)
    (markers : ∀ m, .inr m ∈ q.support → m = 0 ∨ 12 < m ∧ .inr m ∈ p.support)
    (retained : ∀ m, 12 < m → ∀ e ∈ p.edges, .inr m ∈ e → e ∈ q.edges)
    (sound : ∀ i ≤ t.p.length, (oriented t rev).p.getVert i ∈ region A E →
      Sound ((oriented t rev).p.map (embed G)) p i →
      Sound ((oriented t rev).p.map (embed G)) q i)
    (keep : ∀ b ∈ selected, ∀ i < t.p.length,
      b.lo ≤ flipEdge rev t.p.length i → flipEdge rev t.p.length i < b.hi →
      Splice.railEdge (oriented t rev) i ∈ p.edges → Splice.railEdge (oriented t rev) i ∈ q.edges)
    (bounds : ∀ b ∈ selected, b.hi ≤ t.p.length)
    (clear : ∀ y ∈ region A E, y ∉ P → .inl y ∈ q.support → .inl y ∈ p.support)
    (cost : p.length ≤ q.length + spent) :
    After t A E selected p q spent := by
  have he : s(.inl t.x,.inr 0) ∈ q.edges ∧ s(.inl t.y,.inr 0) ∈ q.edges := by
    cases rev
    · exact ends
    · exact ends.symm
  refine ⟨cycle,he.1,he.2,markers,retained,?_,?_,clear,cost⟩
  · intro i hi mem ok
    have h := sound _ (flip_le rev hi)
    rw [flip_get t rev hi,flip_sound t rev (flip_le rev hi),
      flip_sound t rev (flip_le rev hi),flip_flip rev hi] at h
    exact h mem ok
  · intro b hb i low high old
    have hi := high.trans_le (bounds _ hb)
    have h := keep b hb _ (flipEdge_lt rev hi)
    rw [flip_rail t rev (flipEdge_lt rev hi),flipEdge_flipEdge rev hi] at h
    exact h low high old

namespace Trial

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X σ a} {M cap : ℕ} {A : Frame z.t}
  {pos : Fin r → ℕ} {cs : List Splice.Cut} {coords : Finset ℕ}
  (trial : Trial z M cap A pos (flipSites rev z.t.p.length cs) E coords selected p)

include trial

theorem oriented_ends :
    s(.inl (oriented z.t rev).x,.inr 0) ∈ p.edges ∧
    s(.inl (oriented z.t rev).y,.inr 0) ∈ p.edges := by
  cases rev
  · exact ⟨trial.left,trial.right⟩
  · exact ⟨trial.right,trial.left⟩

theorem oriented_current {a : ℕ} (ha : a < 12) (hp : Splice.port cs a x) :
    s(.inl ((oriented z.t rev).p.getVert x), .inr (a+1)) ∈ p.edges := by
  rw [oriented_get]
  exact trial.current a ha _ ((Pattern.flip_port rev _).mpr ⟨_,hp,rfl⟩)

theorem oriented_markers {a : ℕ} (ha : a < 12) (hm : .inr (a+1) ∈ p.support) :
    ∃ x, Splice.port cs a x := by
  obtain ⟨_,hp⟩ := trial.markers a ha hm
  obtain ⟨x,hx,_⟩ := (Pattern.flip_port rev _).mp hp
  exact ⟨x,hx⟩

theorem oriented_sound (h : Splice.Layout z.t.p.length cs) (hx : x ≤ z.t.p.length)
    (off : ∀ c ∈ cs, x ≠ c.lo ∧ x ≠ c.hi)
    (safe : ∀ b ∈ selected,
      Pattern.flip rev z.t.p.length x ≠ b.root ∧ Pattern.flip rev z.t.p.length x ≠ b.port) :
    Sound ((oriented z.t rev).p.map (embed G)) p x :=
  (flip_sound z.t rev hx).mpr (trial.sound _ (flip_le rev hx) (flip_clear rev h hx off) safe)

theorem oriented_rails (hi : i < z.t.p.length) (retained : Splice.keep cs i)
    (safe : ∀ b ∈ selected, ¬ Cross b.root b.port (flipEdge rev z.t.p.length i)) :
    Splice.railEdge (oriented z.t rev) i ∈ p.edges := by
  rw [flip_rail z.t rev hi]
  exact trial.rails _ (flipEdge_lt rev hi) ((flip_keep rev hi).mpr retained) safe

theorem oriented_gain (h : Splice.Layout z.t.p.length cs) :
    (oriented z.t rev).p.length + 2 + z.d.length ≤
      p.length + (z.hi-z.lo) + loss cs + 6*M*cap := by
  rw [oriented_length,← flip_loss rev h]
  exact trial.gain

theorem oriented_exclude (h : Splice.Layout z.t.p.length cs)
    (budget : (z.hi-z.lo) + loss cs + 12*M*cap + spent + σ < z.d.length)
    (after : After z.t A E selected p q spent) : False := by
  rw [← flip_loss rev h] at budget
  exact trial.exclude budget after

end Trial
end Inherit
end LargeTransversals.Upper.Search

end

section

/-!
# The three direct layouts on a track oriented towards the new intervals
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct

variable {x y a b u v : Gap} {n : ℕ} {gatesFirst oldFirst : Bool}

theorem initial_layout (hx : Valid n x) (hy : Valid n y) (sep : x.2 < y.1) :
    Splice.Layout n (initial x y) := by
  refine ⟨by simp [initial], ?_, ?_, initial_circuit⟩
  · intro c hc
    rcases initial_mem.mp hc with rfl | rfl
    · exact hx
    · exact hy
  · simpa [initial, tag] using sep

theorem two_layout (hx : Valid n x) (hy : Valid n y) (hu : Valid n u) (hv : Valid n v)
    (sep : if gatesFirst then x.2 < u.1 ∧ u.2 < y.1 ∧ y.2 < v.1
      else u.2 < x.1 ∧ x.2 < v.1 ∧ v.2 < y.1) :
    Splice.Layout n (two gatesFirst x y u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases gatesFirst <;> simp [two]
  · intro c hc
    rcases two_mem.mp hc with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hu
    · exact hv
  · unfold Valid at hx hy hu hv
    cases gatesFirst <;> simp [two, tag] at sep ⊢ <;> omega
  · cases gatesFirst <;> simp [Splice.cutWord, two, tag, Splice.Cut.word] <;>
      apply check_sound (passes := 3) <;> decide

theorem three_layout (hy : Valid n y) (ha : Valid n a) (hb : Valid n b)
    (hu : Valid n u) (hv : Valid n v)
    (sep : y.2 < a.1 ∧ a.2 < b.1)
    (par : if oldFirst then u.2 < v.1 else v.2 < u.1)
    (order : if gatesFirst then b.2 < u.1 ∧ b.2 < v.1 else u.2 < y.1 ∧ v.2 < y.1) :
    Splice.Layout n (three gatesFirst oldFirst y a b u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases gatesFirst <;> cases oldFirst <;> simp [three]
  · intro c hc
    rcases three_mem.mp hc with rfl | rfl | rfl | rfl | rfl
    · exact hy
    · exact ha
    · exact hb
    · exact hu
    · exact hv
  · unfold Valid at hy ha hb hu hv
    cases gatesFirst <;> cases oldFirst <;>
      simp [three, tag] at par order ⊢ <;> omega
  · cases gatesFirst <;> cases oldFirst <;>
      simp [Splice.cutWord, three, tag, Splice.Cut.word] <;>
      apply check_sound (passes := 3) <;> decide

end LargeTransversals.Upper.Search.Pattern.Direct

end

section

/-!
# Port descriptions and the exposed pair in the direct tests

Only two parents participate, so either ordering by the earlier rank
pairs the same two ends. The old and new histories at a shared gate
remain different formal connections.
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct

variable {x y a b u v : Gap} {n i r : ℕ} {gatesFirst oldFirst : Bool} {pos : Fin 2 → ℕ}

theorem initial_port :
    Splice.port (initial x y) i r ↔
      (i = 0 ∧ (r = x.2 ∨ r = y.2)) ∨ (i = 12 ∧ (r = x.1 ∨ r = y.1)) := by
  simp only [Splice.port, initial_mem, or_and_right, exists_or, exists_eq_left, tag]
  grind

theorem two_port :
    Splice.port (two gatesFirst x y u v) i r ↔
      (i = 0 ∧ (r = x.2 ∨ r = y.2)) ∨
      (i = 6 ∧ (r = x.1 ∨ r = u.1)) ∨
      (i = 7 ∧ (r = y.1 ∨ r = v.1)) ∨
      (i = 12 ∧ (r = u.2 ∨ r = v.2)) := by
  simp only [Splice.port, two_mem, or_and_right, exists_or, exists_eq_left, tag]
  grind

theorem three_port :
    Splice.port (three gatesFirst oldFirst y a b u v) i r ↔
      (i = 0 ∧ (r = y.1 ∨ r = b.2)) ∨
      (i = 1 ∧ (r = y.2 ∨ r = a.2)) ∨
      (i = 6 ∧ (r = b.1 ∨ r = u.1)) ∨
      (i = 7 ∧ (r = a.1 ∨ r = v.1)) ∨
      (i = 12 ∧ (r = u.2 ∨ r = v.2)) := by
  simp only [Splice.port, three_mem, or_and_right, exists_or, exists_eq_left, tag]
  grind

private theorem fin_two (j : Fin 2) : j = 0 ∨ j = 1 := by omega

private theorem pos_exists {s t : ℕ} (p : Pos pos s t) (i r : ℕ) :
    (∃ j, i = Splice.dLetter 12 j ∧ r = pos j) ↔ i = 12 ∧ (r = s ∨ r = t) := by
  have aux : (∃ j, i = Splice.dLetter 12 j ∧ r = pos j) ↔
      i = 12 ∧ (r = pos 0 ∨ r = pos 1) := by
    constructor
    · rintro ⟨j,e,rfl⟩
      rcases fin_two j with rfl | rfl
      · exact ⟨e,Or.inl rfl⟩
      · exact ⟨e,Or.inr rfl⟩
    · rintro ⟨e,h|h⟩
      · exact ⟨0,e,h⟩
      · exact ⟨1,e,h⟩
  rw [aux]
  rcases p with ⟨h,h'⟩ | ⟨h,h'⟩
  · rw [h,h']
  · rw [h,h',or_comm]

private theorem pair_exposed {cs : List Splice.Cut} {s t : ℕ}
    (layout : Splice.Layout n cs) (p : Pos pos s t)
    (hp : ∀ i r, 12 ≤ i → (Splice.port cs i r ↔ i = 12 ∧ (r = s ∨ r = t))) :
    Splice.Exposed cs pos 12 := by
  have pe (i r) (hi : 12 ≤ i) := (hp i r hi).trans (pos_exists p i r).symm
  refine ⟨?_,pe⟩
  have hs := (hp 12 s le_rfl).mpr ⟨rfl,Or.inl rfl⟩
  obtain ⟨a,b,lt,h⟩ := layout.pair (Splice.port_mem hs)
  have ha := ((hp 12 a le_rfl).mp ((h a).mpr (Or.inl rfl))).2
  have hb := ((hp 12 b le_rfl).mp ((h b).mpr (Or.inr rfl))).2
  have hne : pos 0 ≠ pos 1 := by unfold Pos at p; omega
  intro i j eq
  rcases fin_two i with rfl | rfl <;> rcases fin_two j with rfl | rfl
  · rfl
  · exact (hne eq).elim
  · exact (hne eq.symm).elim
  · rfl

theorem initial_exposed (h : Splice.Layout n (initial x y)) (p : Pos pos x.1 y.1) :
    Splice.Exposed (initial x y) pos 12 := by
  apply pair_exposed h p
  intro i r hi
  rw [initial_port]
  omega

theorem two_exposed (h : Splice.Layout n (two gatesFirst x y u v)) (p : Pos pos u.2 v.2) :
    Splice.Exposed (two gatesFirst x y u v) pos 12 := by
  apply pair_exposed h p
  intro i r hi
  rw [two_port]
  omega

theorem three_exposed (h : Splice.Layout n (three gatesFirst oldFirst y a b u v))
    (p : Pos pos u.2 v.2) :
    Splice.Exposed (three gatesFirst oldFirst y a b u v) pos 12 := by
  apply pair_exposed h p
  intro i r hi
  rw [three_port]
  omega

/-- Put two distinct earlier roots into the order required by their
rank. The function can include an orientation change. -/
theorem exists_pos {s t : ℕ} (rank : ℕ → ℕ) (h : rank s ≠ rank t) :
    ∃ q : Fin 2 → ℕ, Pos q s t ∧ StrictMono (fun j => rank (q j)) := by
  have mono (f : Fin 2 → ℕ) (hf : rank (f 0) < rank (f 1)) :
      StrictMono (fun j => rank (f j)) := by
    intro i j hij
    have he : i = 0 ∧ j = 1 := by omega
    rw [he.1,he.2]
    exact hf
  rcases lt_or_gt_of_ne h with h | h
  · let f (j : Fin 2) := if j = 0 then s else t
    exact ⟨f,Or.inl ⟨rfl,rfl⟩,mono f h⟩
  · let f (j : Fin 2) := if j = 0 then t else s
    exact ⟨f,Or.inr ⟨rfl,rfl⟩,mono f h⟩

end LargeTransversals.Upper.Search.Pattern.Direct

end

section

/-!
# Passing a two-ended direct test to the previous generation

The two root positions are sorted only after the orientation of the
track has been chosen. Their distinct earlier ranks follow from the
frame and the exposed-pair theorem.
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {A : Inherit.Frame t} {cs : List Splice.Cut}
  {x y d : ℕ} {E : Finset V}

theorem Pos.either {q : Fin 2 → ℕ} (h : Pos q x y) (i : Fin 2) : q i = x ∨ q i = y := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> rcases h with ⟨e,f⟩ | ⟨e,f⟩
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inr f
  · exact Or.inl f

theorem constructWith (rev : Bool)
    (h : Splice.Layout t.p.length cs)
    (ex : ∀ q, Pos q x y → Splice.Exposed cs q 12)
    (small : cs.length ≤ 20)
    (narrow : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d)
    (hx : flip rev t.p.length x ∈ A.roots)
    (hy : flip rev t.p.length y ∈ A.roots)
    (few : E.card ≤ 100)
    (cover : edgeSet t (flipSites rev t.p.length cs) ⊆ E) :
    ∃ q, Pos q x y ∧ Inherit.Test t d A (fun i => flip rev t.p.length (q i))
      (flipSites rev t.p.length cs) E := by
  let f (i : Fin 2) := if i = 0 then x else y
  have hf : Pos f x y := Or.inl ⟨rfl,rfl⟩
  have dist := (flip_exposed rev h (ex f hf)).distinct
  have diff : A.rank (flip rev t.p.length x) ≠ A.rank (flip rev t.p.length y) := by
    intro eq
    have ne : (0 : Fin 2) ≠ 1 := by decide
    exact ne (@dist 0 1 (A.distinct hx hy eq))
  obtain ⟨q,p,mono⟩ := exists_pos (s := x) (t := y)
    (fun u => A.rank (flip rev t.p.length u)) diff
  refine ⟨q,p,toTestWith rev h (ex q p) (Or.inl rfl) ?_ mono small narrow few cover⟩
  intro i
  rcases p.either i with e | e
  · rw [e]
    exact hx
  · rw [e]
    exact hy

theorem construct (rev : Bool)
    (h : Splice.Layout t.p.length cs)
    (ex : ∀ q, Pos q x y → Splice.Exposed cs q 12)
    (small : cs.length ≤ 20)
    (narrow : ∀ c ∈ cs, 50 * (c.hi-c.lo) ≤ d)
    (hx : flip rev t.p.length x ∈ A.roots)
    (hy : flip rev t.p.length y ∈ A.roots)
    (few : E.card ≤ 6) :
    ∃ q, Pos q x y ∧ Inherit.Test t d A (fun i => flip rev t.p.length (q i))
      (flipSites rev t.p.length cs) (edgeSet t (flipSites rev t.p.length cs) ∪ E) := by
  apply constructWith rev h ex small narrow hx hy _ subset_union_left
  have hc := edgeSet_card_le t (flipSites rev t.p.length cs)
  rw [flip_length] at hc
  exact (card_union_le _ _).trans (by omega)

end LargeTransversals.Upper.Search.Pattern.Direct

end
