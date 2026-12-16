module

public import LPTLCT.Upper.Search.Initial
public import LPTLCT.Upper.Search.Inherit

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

def rates (z : Arms G F X 0 b) (ξ x : ℝ) (k g factor : ℕ) : Count.Rates where
  n := Fintype.card V
  m := b.q
  T := ClockBill.horizon ξ 0 k
  Z := ClockBill.limit ξ x 0 k
  blocks := 2 * (z.t.p.length/g) + 1 + 6*b.q
  singles := 3*b.q
  prefixBlocks := 0
  factor := factor
  obstacles := 0
  wall := 4*b.q
  banCost := b.q*(b.f+b.q) + b.q
  prefixCost := 1

theorem funds (z : Arms G F X 0 b) (ξ x : ℝ) (k g factor : ℕ) :
    Funds z g (rates z ξ x k g factor) := by
  refine ⟨le_rfl,rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
  change b.q * (b.f+b.q) + b.q * 1 ≤ b.q * (b.f+b.q) + b.q
  rw [Nat.mul_one]

theorem grid_fits (z : Arms G F X 0 b) (ξ x : ℝ) (k g factor : ℕ) :
    (data z (ClockBill.horizon ξ 0 k) (ClockBill.limit ξ x 0 k) g).Fits F
      (rates z ξ x k g factor) 0 0 :=
  fits z _ _ (funds z ξ x k g factor)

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

theorem row_bound (st : Standard k scale b) (sched : ClockBill.Scale ξ k c) :
    (b.q:ℝ) ≤ (k:ℝ)^(1 + 0 + η ξ/8) := by
  have hq : b.q ≤ k := by rw [st.q]; exact Nat.div_le_self _ _
  calc
    _ ≤ (k:ℝ) := Nat.cast_le.mpr hq
    _ = (k:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := sched.large.mono (by linarith only [sched.large.eta_pos])

theorem wall_bound (st : Standard k scale b) (sched : ClockBill.Scale ξ k c) :
    ((4*b.q : ℕ):ℝ) ≤ (k:ℝ)^(1 + a ξ + 0 + 15*η ξ) := by
  push_cast
  have hq := row_bound st sched
  calc
    _ ≤ 4 * (k:ℝ)^(1 + 0 + η ξ/8) := mul_le_mul_of_nonneg_left hq (by norm_num)
    _ ≤ _ := sched.large.jump (by norm_num) (by
      unfold a ClockBill.margin
      linarith only [sched.large.eta_pos,sched.large.small])

end LargeTransversals.Upper.Search.Initial

end

end

section

noncomputable section

/-!
# The joint grid and clock estimate at phase zero

The density lemma only uses the cardinality of the stationary set.
For this numerical bound we use a range of length three times the
number of roots. The physical grid has at most this many stations by
`Initial.station_count`, with repetitions already removed.
-/

namespace LargeTransversals.Upper.Search.Initial
open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams}
    {ξ x : ℝ} {k c scale J factor : ℕ}

variable (z : Arms G F X 0 b)
    (gl : Global G F z.d.support.toFinset X ξ x k)
    (st : Standard k scale b) (sched : ClockBill.Scale ξ k c)
    (dens : Density.Rates ξ k scale J) (hf : factor ≤ logK k^c)

include gl st sched

theorem density_data :
    Density.Data ξ x 0 k scale J z.t.p.length z.d.length
      (labels z) (range (3*b.q)) := by
  refine ⟨gl.xlo,gl.xhi,le_rfl,sub_nonneg.mpr gl.xhi,?_,?_,?_,?_,?_,?_⟩
  · have track : z.t.p.length ≤ Fintype.card V := by
      have h := card_le_univ z.P
      rw [z.t.card] at h
      omega
    exact (Nat.cast_le.mpr track).trans gl.order
  · have low := gl.low
    rwa [cycle_card z.cycle] at low
  · intro i hi
    obtain ⟨j,rfl⟩ := (mem_labels z).mp hi
    exact mem_Iic.mpr (z.root_bound j).le
  · exact fun _ hi _ hj ne => spaced z hi hj ne
  · rw [labels_card]
    exact row_bound st sched
  · rw [card_range, labels_card]
    push_cast
    calc
      _ ≤ 12*((J:ℝ)+1)*(b.q:ℝ) := mul_le_mul_of_nonneg_right
        (by linarith only [Nat.cast_nonneg (α := ℝ) J]) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans (le_add_of_nonneg_right (by positivity)))
        (by positivity)

include dens

theorem density :
    Density.Bounds ξ x 0 k scale z.t.p.length z.d.length
      (labels z) (range (3*b.q)) := dens (density_data z gl st sched)

theorem wide : 100 * scale ≤ z.d.length := (density z gl st sched dens).wide

theorem positive : 0 < z.d.length / (100 * scale) := (density z gl st sched dens).positive

include hf

theorem bill :
    ClockBill.Data ξ x 0 k c b.s (rates z ξ x k (z.d.length/(100*scale)) factor) := by
  have bounds := density z gl st sched dens
  refine ⟨gl.xlo,le_rfl,sub_nonneg.mpr gl.xhi,gl.order,rfl,rfl,?_,row_bound st sched,
    ?_,?_,?_,hf,?_,?_,exclusions st sched,Nat.zero_le _,?_⟩
  · change (k:ℝ)^(1 + 0 - η ξ) ≤ (b.q:ℝ)
    rw [add_zero,st.q]
    exact sched.firstRows
  · rw [st.s]
    exact sched.firstSupply
  · have h := bounds.blocks
    rw [card_range, show 2*(3*b.q) = 6*b.q by omega] at h
    exact h
  · have h := bounds.stations
    rw [card_range] at h
    exact h
  · change ((0:ℕ):ℝ) ≤ (b.q:ℝ) * (k:ℝ)^(1-α₀ ξ/2)
    rw [Nat.cast_zero]
    positivity
  · exact (wall_bound st sched).trans (le_add_of_nonneg_right (by positivity))
  · change 1 * logK k ^ (3*c+3) ≤ b.s
    rw [one_mul]
    exact prefix_cost st sched

theorem report :
    ClockBill.Report ξ x 0 k c b.s (rates z ξ x k (z.d.length/(100*scale)) factor) := by
  have bounds := density z gl st sched dens
  apply ClockBill.report sched (bill z gl st sched dens hf)
  · have h := bounds.labels
    rw [labels_card] at h
    exact h
  · have h := bounds.sparse
    rw [card_range] at h
    exact h

/-- A single set of rates for the geometry and the time-slice estimate. -/
theorem funded :
    let g := z.d.length / (100*scale)
    let r := rates z ξ x k g factor
    (data z r.T r.Z g).Fits F r 0 0 ∧ ClockBill.Report ξ x 0 k c b.s r :=
  ⟨grid_fits z ξ x k _ factor, report z gl st sched dens hf⟩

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

section

/-!
# Two immediate parent cuts

In current coordinates the lower end of a parent's cut is its port.
Its upper end is the root. All parents and their reserved regions
are indexed on the original track, including when it is reversed.
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct
open Inherit Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ cap : ℕ}
  {t : Track G P σ} {A : Frame t} {cs : List Splice.Cut} {pos : Fin 2 → ℕ}
  {x y u v : Gap} {i : ℕ}

/-- The two gate-to-parent jobs in letter order. -/
def jobs (rev : Bool) (n : ℕ) (x y u v : Gap) : List Gate :=
  [⟨6,flip rev n u.2,flip rev n x.1⟩, ⟨7,flip rev n v.2,flip rev n y.1⟩]

def Free (S : Supply t A D cap) (rev : Bool) (young : List Gap) (u v : Gap) : Prop :=
  ∀ g ∈ young, ∀ q ∈ [flip rev t.p.length u.2,flip rev t.p.length v.2],
    (oriented t rev).p.getVert g.1 ∉ S.area q ∧
    (oriented t rev).p.getVert g.2 ∉ S.area q

namespace Parent

theorem held (S : Supply t A D cap) {p : ℕ} (hp : p ∈ S.pool) :
    t.p.getVert p ∈ S.area p ∧ t.p.getVert (S.band p).port ∈ S.area p := by
  have atPoint (x : ℕ) (hx : x ∈ (S.band p).points) : t.p.getVert x ∈ S.area p :=
    S.held p hp (t.mem_span.mpr ⟨x,(mem_Icc.mp hx).1,(mem_Icc.mp hx).2,rfl⟩)
  obtain ⟨_,direction⟩ := S.aligned _ hp
  refine ⟨atPoint p (mem_Icc.mpr ?_),atPoint _ (direction.cuts ?_)⟩
  · have e := (S.band p).bounds
    rw [S.root _ hp] at e
    exact e
  · simp [Band.cuts]

theorem privateEnds (S : Supply t A D cap) (rev : Bool)
    (hu : flip rev t.p.length u.2 ∈ S.pool)
    (pu : (S.band (flip rev t.p.length u.2)).port = flip rev t.p.length u.1)
    {q : ℕ} (hq : q ∈ S.pool) (neq : q ≠ flip rev t.p.length u.2) :
    (oriented t rev).p.getVert u.1 ∉ S.area q ∧ (oriented t rev).p.getVert u.2 ∉ S.area q := by
  have apart := disjoint_left.mp (S.separate q hq _ hu neq)
  obtain ⟨r,e⟩ := held S hu
  rw [oriented_get, oriented_get, ← pu]
  exact ⟨fun h => apart h e,fun h => apart h r⟩

theorem use (S : Supply t A D cap) (rev : Bool)
    (layout : Splice.Layout t.p.length cs)
    (large : 6 ≤ i) (small : i < 12)
    (hu : flip rev t.p.length u.2 ∈ S.parents (flip rev t.p.length x.1))
    (pu : (S.band (flip rev t.p.length u.2)).port = flip rev t.p.length u.1)
    (own : tag u i 12 ∈ cs) (stop : Splice.port cs i x.1)
    (away : ∀ c ∈ cs, c ≠ tag u i 12 →
      (oriented t rev).p.getVert c.lo ∉ S.area (flip rev t.p.length u.2) ∧
      (oriented t rev).p.getVert c.hi ∉ S.area (flip rev t.p.length u.2)) :
    GateUse S (flipSites rev t.p.length cs)
      ⟨i,flip rev t.p.length u.2,flip rev t.p.length x.1⟩ := by
  have start : Splice.port cs i u.1 := ⟨_,own,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨large,small,hu,(flip_port rev _).mpr ⟨_,stop,rfl⟩,
    (flip_port rev _).mpr ⟨_,start,pu⟩,?_⟩
  have lt : u.1 < u.2 := (layout.valid _ own).1
  dsimp only
  rw [pu]
  cases rev
  · change ∃ c ∈ cs, c.lo = min u.2 u.1 ∧ c.hi = max u.2 u.1 ∧ _
    exact ⟨_,own,(min_eq_right lt.le).symm,(max_eq_left lt.le).symm,away⟩
  · let n := t.p.length
    have le : n-u.2 ≤ n-u.1 := Nat.sub_le_sub_left lt.le _
    refine ⟨(tag u i 12).flip n,Splice.mem_mirror.mpr ⟨_,own,rfl⟩,
      (min_eq_left le).symm,(max_eq_right le).symm,?_⟩
    intro c hc ne
    obtain ⟨d,hd,rfl⟩ := Splice.mem_mirror.mp hc
    have h := away d hd (fun eq => ne (congrArg (Splice.Cut.flip n) eq))
    rw [oriented_get, oriented_get] at h
    exact h.symm

theorem pair (S : Supply t A D cap) (rev : Bool) {young : List Gap}
    (layout : Splice.Layout t.p.length cs)
    (order : Pos pos u.2 v.2) (ex : Splice.Exposed cs pos 12)
    (hu : flip rev t.p.length u.2 ∈ S.parents (flip rev t.p.length x.1))
    (hv : flip rev t.p.length v.2 ∈ S.parents (flip rev t.p.length y.1))
    (pu : (S.band (flip rev t.p.length u.2)).port = flip rev t.p.length u.1)
    (pv : (S.band (flip rev t.p.length v.2)).port = flip rev t.p.length v.1)
    (free : Free S rev young u v)
    (us : tag u 6 12 ∈ cs) (vs : tag v 7 12 ∈ cs)
    (parts : ∀ c ∈ cs, c = tag u 6 12 ∨ c = tag v 7 12 ∨ (c.lo,c.hi) ∈ young)
    (stopX : Splice.port cs 6 x.1) (stopY : Splice.port cs 7 y.1)
    (wires : ∀ a, 6 ≤ a → a < 12 → ∀ r, Splice.port cs a r → a = 6 ∨ a = 7) :
    GateList S (fun i => flip rev t.p.length (pos i)) (flipSites rev t.p.length cs)
      (jobs rev t.p.length x y u v) := by
  have hp := S.options _ hu
  have hq := S.options _ hv
  have diff : flip rev t.p.length u.2 ≠ flip rev t.p.length v.2 := by
    have inj := (flip_exposed rev layout ex).distinct
    have ne : flip rev t.p.length (pos 0) ≠ flip rev t.p.length (pos 1) :=
      inj.ne (by decide)
    rcases order with ⟨a,b⟩ | ⟨a,b⟩
    · rwa [a,b] at ne
    · rw [a,b] at ne
      exact ne.symm
  refine ⟨?_,?_,?_,?_⟩
  · intro g hg
    simp only [jobs,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · apply use S rev layout (by decide) (by decide) hu pu us stopX
      intro c hc ne
      rcases (parts c hc).resolve_left ne with rfl | mem
      · exact privateEnds S rev hq pv hp diff
      · exact free _ mem _ List.mem_cons_self
    · apply use S rev layout (by decide) (by decide) hv pv vs stopY
      intro c hc ne
      rcases parts c hc with rfl | rfl | mem
      · exact privateEnds S rev hp pu hq diff.symm
      · exact (ne rfl).elim
      · exact free _ mem _ (by simp)
  · simp [jobs,diff]
  · intro a ha hb r hr
    obtain ⟨k,hk,_⟩ := (flip_port rev _).mp hr
    rcases wires _ ha hb _ hk with rfl | rfl <;> simp [jobs]
  · intro i
    rcases order.either i with hi | hi
    · rw [hi]
      exact hp
    · rw [hi]
      exact hq

end Parent
end LargeTransversals.Upper.Search.Pattern.Direct

end

section

/-!
# The immediate parent jobs of a two-gate or three-gate test
-/

namespace LargeTransversals.Upper.Search.Pattern.Direct
open Inherit

variable {x y a b u v : Gap} {gatesFirst oldFirst : Bool} {i r : ℕ}

theorem initial_wires (hi : i < 6) (h : Splice.port (initial x y) i r) : i = 0 := by
  rw [initial_port] at h
  omega

theorem two_wires (hi : i < 6) (h : Splice.port (two gatesFirst x y u v) i r) : i = 0 := by
  rw [two_port] at h
  omega

theorem three_wires (hi : i < 6)
    (h : Splice.port (three gatesFirst oldFirst y a b u v) i r) : i = 0 ∨ i = 1 := by
  rw [three_port] at h
  omega

theorem initial_zero : Splice.port (initial x y) 0 r ↔ r = x.2 ∨ r = y.2 := by
  rw [initial_port]
  omega

theorem two_zero : Splice.port (two gatesFirst x y u v) 0 r ↔ r = x.2 ∨ r = y.2 := by
  rw [two_port]
  omega

theorem three_zero : Splice.port (three gatesFirst oldFirst y a b u v) 0 r ↔
    r = y.1 ∨ r = b.2 := by
  rw [three_port]
  omega

theorem three_one : Splice.port (three gatesFirst oldFirst y a b u v) 1 r ↔
    r = y.2 ∨ r = a.2 := by
  rw [three_port]
  omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V} {σ cap : ℕ}
  {t : Track G P σ} {A : Frame t} {pos : Fin 2 → ℕ}

theorem two_gates (S : Supply t A D cap) (rev : Bool)
    (layout : Splice.Layout t.p.length (two gatesFirst x y u v))
    (order : Pos pos u.2 v.2)
    (hu : flip rev t.p.length u.2 ∈ S.parents (flip rev t.p.length x.1))
    (hv : flip rev t.p.length v.2 ∈ S.parents (flip rev t.p.length y.1))
    (pu : (S.band (flip rev t.p.length u.2)).port = flip rev t.p.length u.1)
    (pv : (S.band (flip rev t.p.length v.2)).port = flip rev t.p.length v.1)
    (free : Free S rev [x,y] u v) :
    GateList S (fun i => flip rev t.p.length (pos i))
      (flipSites rev t.p.length (two gatesFirst x y u v)) (jobs rev t.p.length x y u v) := by
  refine Parent.pair S rev layout order (two_exposed layout order) hu hv pu pv free
    (two_mem.mpr (by simp)) (two_mem.mpr (by simp)) ?_ ?_ ?_ ?_
  · intro c hc
    rcases two_mem.mp hc with rfl | rfl | rfl | rfl <;> simp [tag]
  · exact two_port.mpr (by simp)
  · exact two_port.mpr (by simp)
  · intro i hi hj r hr
    rw [two_port] at hr
    omega

theorem three_gates (S : Supply t A D cap) (rev : Bool)
    (layout : Splice.Layout t.p.length (three gatesFirst oldFirst y a b u v))
    (order : Pos pos u.2 v.2)
    (hu : flip rev t.p.length u.2 ∈ S.parents (flip rev t.p.length b.1))
    (hv : flip rev t.p.length v.2 ∈ S.parents (flip rev t.p.length a.1))
    (pu : (S.band (flip rev t.p.length u.2)).port = flip rev t.p.length u.1)
    (pv : (S.band (flip rev t.p.length v.2)).port = flip rev t.p.length v.1)
    (free : Free S rev [y,a,b] u v) :
    GateList S (fun i => flip rev t.p.length (pos i))
      (flipSites rev t.p.length (three gatesFirst oldFirst y a b u v))
      (jobs rev t.p.length b a u v) := by
  refine Parent.pair S rev layout order (three_exposed layout order) hu hv pu pv free
    (three_mem.mpr (by simp)) (three_mem.mpr (by simp)) ?_ ?_ ?_ ?_
  · intro c hc
    rcases three_mem.mp hc with rfl | rfl | rfl | rfl | rfl <;> simp [tag]
  · exact three_port.mpr (by simp)
  · exact three_port.mpr (by simp)
  · intro i hi hj r hr
    rw [three_port] at hr
    omega

end LargeTransversals.Upper.Search.Pattern.Direct

end

section

/-!
# Keeping the older bands during a direct crossing

A checkpoint preserves both the immediate parent bands and every
earlier selected band. The proof is given in current coordinates and
read on the original track for the subsequent parent jobs.
-/

namespace LargeTransversals.Upper.Search.Inherit
open SimpleGraph Splice Restore Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ r cap : ℕ} {u v : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v}
  {E : Finset V} {selected : Finset Band} {rev : Bool} {spent : ℕ}
  {uses : List Gate} {cs : List Splice.Cut} {coords : Finset ℕ} {pos : Fin r → ℕ}

section

variable {t : Track G P σ} {A : Frame t} {S : Supply t A D cap}

private theorem turn_keep (rev : Bool) {b : Band} (bound : b.hi ≤ t.p.length)
    (held : ∀ i < t.p.length, b.lo ≤ flipEdge rev t.p.length i →
      flipEdge rev t.p.length i < b.hi →
      Splice.railEdge (oriented t rev) i ∈ p.edges → Splice.railEdge (oriented t rev) i ∈ q.edges)
    (i : ℕ) (low : b.lo ≤ i) (high : i < b.hi) (old : Splice.railEdge t i ∈ p.edges) :
    Splice.railEdge t i ∈ q.edges := by
  have hi := high.trans_le bound
  have h := held _ (flipEdge_lt rev hi)
  rw [flip_rail t rev (flipEdge_lt rev hi),flipEdge_flipEdge rev hi] at h
  exact h low high old

theorem Checkpoint.ofOriented (rev : Bool) (sites : Selected t A E coords selected)
    (gates : GateList S pos cs uses)
    (cycle : q.IsCycle)
    (ends : s(.inl (oriented t rev).x,.inr 0) ∈ q.edges ∧
      s(.inl (oriented t rev).y,.inr 0) ∈ q.edges)
    (markers : ∀ m, .inr m ∈ q.support → m = 0 ∨ 6 < m ∧ .inr m ∈ p.support)
    (retained : ∀ m, 6 < m → ∀ e ∈ p.edges, .inr m ∈ e → e ∈ q.edges)
    (sound : ∀ i ≤ t.p.length, (oriented t rev).p.getVert i ∈ shield S E uses →
      Sound ((oriented t rev).p.map (embed G)) p i →
      Sound ((oriented t rev).p.map (embed G)) q i)
    (keep : ∀ b ∈ selected, ∀ i < t.p.length,
      b.lo ≤ flipEdge rev t.p.length i → flipEdge rev t.p.length i < b.hi →
      Splice.railEdge (oriented t rev) i ∈ p.edges → Splice.railEdge (oriented t rev) i ∈ q.edges)
    (held : ∀ g ∈ uses, ∀ i < t.p.length,
      (S.band g.parent).lo ≤ flipEdge rev t.p.length i →
      flipEdge rev t.p.length i < (S.band g.parent).hi →
      Splice.railEdge (oriented t rev) i ∈ p.edges → Splice.railEdge (oriented t rev) i ∈ q.edges)
    (clear : ∀ y ∈ shield S E uses, y ∉ P → .inl y ∈ q.support → .inl y ∈ p.support)
    (cost : p.length ≤ q.length + spent) :
    Checkpoint S E selected uses p q spent := by
  have he : s(.inl t.x,.inr 0) ∈ q.edges ∧ s(.inl t.y,.inr 0) ∈ q.edges := by
    cases rev
    · exact ends
    · exact ends.symm
  refine ⟨cycle,he.1,he.2,markers,retained,?_,?_,?_,clear,cost⟩
  · intro i hi mem ok
    have h := sound _ (flip_le rev hi)
    rw [flip_get t rev hi,flip_sound t rev (flip_le rev hi),
      flip_sound t rev (flip_le rev hi),flip_flip rev hi] at h
    exact h mem ok
  · intro b hb
    exact turn_keep rev (sites.bound b hb) (keep b hb)
  · intro g hg
    exact turn_keep rev (S.length _ (gates.each g hg).pool) (held g hg)

end

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X σ a} {M : ℕ} {A : Frame z.t}
  {S : Supply z.t A z.d.support.toFinset cap}

theorem Trial.oriented_exclude_gates
    (trial : Trial z M cap A pos (flipSites rev z.t.p.length cs) E coords selected p)
    (layout : Splice.Layout z.t.p.length cs)
    (gates : GateList S pos (flipSites rev z.t.p.length cs) uses)
    (cp : Checkpoint S E selected uses p q spent)
    (budget : (z.hi-z.lo) + loss cs + 12*M*cap + spent + uses.length*cap + σ < z.d.length) :
    False := by
  rw [← flip_loss rev layout] at budget
  exact trial.exclude_gates (flip_layout rev layout) gates cp budget

end LargeTransversals.Upper.Search.Inherit

end
