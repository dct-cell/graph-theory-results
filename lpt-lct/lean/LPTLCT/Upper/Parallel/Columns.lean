module

public import LPTLCT.Upper.Parallel.Parent
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

section

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

def cell (V : Finset ℕ) (d p : ℕ) := V.filter fun x => x / 2^d = p / 2^d

def earlier (down : Bool) (x y : ℕ) := if down then y < x else x < y

def aligned (rank : ℕ → ℕ) (down : Bool) (S : Finset ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → earlier down (rank x) (rank y)

structure Sequence (S : Finset ℕ) (rank : ℕ → ℕ) (down : Bool) (h n : ℕ) where
  row : Fin (n+1) → Fin 120 → ℕ
  cuts : Fin n → Fin h × Fin h
  mem : ∀ j i, row j i ∈ S
  inj : ∀ j, Function.Injective (row j)
  track : ∀ j : Fin n, ∀ a : Fin (n+1), a.val ≤ j.val → ∀ i,
    row a i / 2^(cuts j).1.val = row 0 0 / 2^(cuts j).1.val
  side : ∀ j : Fin n, ∀ i,
    row 0 0 / 2^(cuts j).1.val < row j.succ i / 2^(cuts j).1.val
  rankCell : ∀ j : Fin n, ∀ a : Fin (n+1), a.val ≤ j.val → ∀ i,
    rank (row a i) / 2^(cuts j).2.val = rank (row 0 0) / 2^(cuts j).2.val
  rankSide : ∀ j : Fin n, ∀ i,
    earlier down (rank (row 0 0) / 2^(cuts j).2.val) (rank (row j.succ i) / 2^(cuts j).2.val)

def need (h n : ℕ) := 120 * (1+h^2)^n

abbrev Key (h : ℕ) := Fin (h+1) × Bool × (Fin 143 → Fin h × Fin h)

variable {k : ℕ} {U : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}

def lower (U : Finset ℕ) (loJ : ℕ → ℕ) (d p : ℕ) :=
  if h : (cell U d p).Nonempty then (cell U d p).inf' h loJ else 0

def upper (U : Finset ℕ) (hiJ : ℕ → ℕ) (d p : ℕ) := (cell U d p).sup hiJ

end LargeTransversals.Upper.Poly.Column

end

section

/-! # A dyadic cell with bounded load and many available parents -/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {h d p B J : ℕ} {V W : Finset ℕ}

/-- A singleton is light. The first heavy ancestor has a light child. -/
private theorem transition (b : 1 ≤ B) (top : B < (cell V h p).card) :
    ∃ d < h, (cell V d p).card ≤ B ∧ B < (cell V (d+1) p).card := by
  induction h with
  | zero =>
    have low : (cell V 0 p).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      simpa only [pow_zero, Nat.div_one] using
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    omega
  | succ h ih =>
    by_cases low : (cell V h p).card ≤ B
    · exact ⟨h, Nat.lt_succ_self _, low, top⟩
    obtain ⟨d,hd,a,c⟩ := ih (lt_of_not_ge low)
    exact ⟨d, Nat.lt_succ_of_lt hd, a, c⟩

/-- Points in a light cell at level d with a heavy parent at level d+1. -/
private def crossing (V W : Finset ℕ) (B d : ℕ) :=
  W.filter fun x => (cell V d x).card ≤ B ∧ B < (cell V (d+1) x).card

/-- Each parent has just two children. If neither light child is rich,
at most 2J points at this level can charge any one position. -/
private theorem parent_charge (v : ℕ)
    (thin : ∀ p ∈ W, (cell V d p).card ≤ B → (cell W d p).card < J) :
    ((crossing V W B d).filter fun p => v / 2^(d+1) = p / 2^(d+1)).card ≤ 2*J := by
  let C := (crossing V W B d).filter fun p => v / 2^(d+1) = p / 2^(d+1)
  let child (a : ℕ) := C.filter fun p => p / 2^d = a
  have small (a : ℕ) : (child a).card ≤ J := by
    rcases (child a).eq_empty_or_nonempty with e | ⟨x,hx⟩
    · simp [e]
    obtain ⟨cx,ix⟩ := mem_filter.mp hx
    obtain ⟨wx,low,_⟩ := mem_filter.mp (mem_filter.mp cx).1
    apply le_trans _ (thin x wx low).le
    apply card_le_card
    intro y hy
    obtain ⟨cy,iy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp cy).1).1,iy.trans ix.symm⟩
  let q := v / 2^(d+1)
  have cover : C ⊆ child (2*q) ∪ child (2*q+1) := by
    intro x hx
    have eq : q = x / 2^(d+1) := (mem_filter.mp hx).2
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at eq
    simp only [mem_union,child,mem_filter,hx,true_and]
    omega
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (small _) (small _)).trans_eq (two_mul J).symm))

private theorem level_charge
    (thin : ∀ p ∈ W, (cell V d p).card ≤ B → (cell W d p).card < J) :
    (crossing V W B d).card * B ≤ V.card * (2*J) := by
  calc
    _ = ∑ _ ∈ crossing V W B d, B := by simp
    _ ≤ ∑ p ∈ crossing V W B d, (cell V (d+1) p).card :=
      sum_le_sum fun _ hp => (mem_filter.mp hp).2.2.le
    _ = ∑ v ∈ V, ((crossing V W B d).filter fun p =>
        v / 2^(d+1) = p / 2^(d+1)).card := by
      simp only [cell,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ V, 2*J := sum_le_sum fun v _ => parent_charge v thin
    _ = _ := by simp

/-- Some dyadic cell has at most B sample points and at least J of the
available points. Count each crossing against all positions of its parent. -/
theorem rich {R : ℕ} (b : 1 ≤ B) (j : 1 ≤ J)
    (hs : W ⊆ V) (items : ∀ x ∈ V, x < 2^h)
    (cap : B < V.card) (room : 2*h*J*R ≤ B) (many : V.card < W.card * R) :
    ∃ d : ℕ, d ≤ h ∧ ∃ p ∈ W, (cell V d p).card ≤ B ∧ J ≤ (cell W d p).card := by
  by_contra! thin
  have cover : W ⊆ (range h).biUnion (crossing V W B) := by
    intro p hp
    have whole : cell V h p = V := by
      exact filter_true_of_mem fun x hx =>
        (Nat.div_eq_of_lt (items x hx)).trans (Nat.div_eq_of_lt (items p (hs hp))).symm
    obtain ⟨d,hd,low,high⟩ := transition (V:=V) (p:=p) (h:=h) b (by rwa [whole])
    exact mem_biUnion.mpr ⟨d,mem_range.mpr hd,mem_filter.mpr ⟨hp,low,high⟩⟩
  have pos : 0 < h := by
    by_contra! zero
    have := card_le_card cover
    rw [Nat.eq_zero_of_le_zero zero] at this
    simp at this
    simp [this] at many
  have estimate : W.card * B ≤ V.card * (2*h*J) := by
    calc
      _ ≤ (∑ d ∈ range h, (crossing V W B d).card) * B :=
        Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)
      _ = ∑ d ∈ range h, (crossing V W B d).card * B := sum_mul _ _ _
      _ ≤ ∑ _ ∈ range h, V.card * (2*J) :=
        sum_le_sum fun d hd => level_charge (thin d (mem_range.mp hd).le)
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring
  have step : V.card * (2*h*J) < W.card * R * (2*h*J) :=
    Nat.mul_lt_mul_of_pos_right many (by positivity)
  rw [Nat.mul_assoc W.card, Nat.mul_comm R] at step
  exact (not_lt_of_ge (Nat.mul_le_mul_left W.card room)) (estimate.trans_lt step)

end LargeTransversals.Upper.Poly.Column

end

section

/-!
# Monotone ranks among potential parents

Use the pair of longest increasing and decreasing lengths ending at
each position. Distinct positions give distinct pairs, since one of
the two sequences can be extended from the earlier to the later point.
-/

namespace LargeTransversals.Upper.Poly.Column

open Finset Filter Search

variable {n : ℕ} {S : Finset ℕ} {rank : ℕ → ℕ} {down : Bool}

private theorem longest_ending (rank : ℕ → ℕ) (down : Bool) (x : S) :
    ∃ A ⊆ S, x.val ∈ A ∧ (∀ y ∈ A, y ≤ x.val) ∧ aligned rank down A ∧
      ∀ B ⊆ S, x.val ∈ B → (∀ y ∈ B, y ≤ x.val) → aligned rank down B →
        B.card ≤ A.card := by
  classical
  let ends := fun A : Finset ℕ => x.val ∈ A ∧ (∀ y ∈ A, y ≤ x.val) ∧ aligned rank down A
  let sets := S.powerset.filter ends
  have one : {x.val} ∈ sets := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr x.property),
      mem_singleton_self _, by simp, by simp [aligned]⟩
  obtain ⟨A, ha, large⟩ := exists_max_image sets card ⟨_, one⟩
  obtain ⟨sub, hit, last, ordered⟩ := mem_filter.mp ha
  refine ⟨A, mem_powerset.mp sub, hit, last, ordered, ?_⟩
  exact fun B hB hx ht ho => large B (mem_filter.mpr ⟨mem_powerset.mpr hB, hx, ht, ho⟩)

private theorem add_last {A : Finset ℕ} {x y : ℕ}
    (hit : x ∈ A) (last : ∀ u ∈ A, u ≤ x) (order : aligned rank down A)
    (xy : x < y) (less : earlier down (rank x) (rank y)) :
    aligned rank down (insert y A) := by
  intro u hu v hv lt
  rcases mem_insert.mp hu with rfl | a
  · rcases mem_insert.mp hv with rfl | b
    · exact (lt_irrefl _ lt).elim
    · exact (lt.not_ge ((last _ b).trans xy.le)).elim
  rcases mem_insert.mp hv with rfl | b
  · rcases (last _ a).eq_or_lt with eq | hx
    · rwa [eq]
    have le := order _ a _ hit hx
    cases down <;> simp [earlier] at le less ⊢ <;> omega
  · exact order _ a _ b lt

/-- The finite Erdős–Szekeres bound in the parent order. -/
theorem monotone_set (h : Set.InjOn rank S) (size : n^2 ≤ S.card) (pos : 0 < n) :
    ∃ A ⊆ S, n ≤ A.card ∧ ∃ down, aligned rank down A := by
  choose A sub hit last order longest using
    fun (b : Bool) (x : S) => longest_ending rank b x
  by_contra! no
  have bound (b : Bool) (x : S) : (A b x).card < n := by
    by_contra! he
    exact no _ (sub b x) he b (order b x)
  let len (b : Bool) (x : S) : Fin (n-1) :=
    ⟨(A b x).card - 1, by
      have hp := card_pos.mpr ⟨_, hit b x⟩
      have hu := bound b x
      omega⟩
  have longer (b : Bool) (x y : S) (lt : x.val < y.val)
      (inc : earlier b (rank x.val) (rank y.val)) : len b x < len b y := by
    have fresh : y.val ∉ A b x := fun hy => lt.not_ge (last b x _ hy)
    have step := longest b y (insert y.val (A b x)) (insert_subset y.property (sub b x))
      (mem_insert_self _ _) (by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · exact (last b x z hz').trans lt.le)
      (add_last (hit b x) (last b x) (order b x) lt inc)
    rw [card_insert_of_notMem fresh] at step
    have hp := card_pos.mpr ⟨_, hit b x⟩
    change (A b x).card - 1 < (A b y).card - 1
    omega
  let code (x : S) := (len false x, len true x)
  have diff (x y : S) (lt : x.val < y.val) : code x ≠ code y := by
    intro eq
    have ne : rank x.val ≠ rank y.val := fun e => lt.ne (h x.property y.property e)
    rcases lt_or_gt_of_ne ne with hi | hi
    · exact (longer false x y lt hi).ne (congrArg Prod.fst eq)
    · exact (longer true x y lt hi).ne (congrArg Prod.snd eq)
  have inj : Function.Injective code := by
    intro x y eq
    rcases lt_trichotomy x.val y.val with lt | he | gt
    · exact (diff x y lt eq).elim
    · exact Subtype.ext he
    · exact (diff y x gt eq.symm).elim
  have upper := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at upper
  exact (Nat.pow_lt_pow_left (show n-1 < n by omega) (by decide : 2 ≠ 0)).not_ge
    (size.trans (by rwa [sq]))

end LargeTransversals.Upper.Poly.Column

end

section

/-! # Extending an ordered sequence by one separated column -/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {h n : ℕ} {S A : Finset ℕ} {rank : ℕ → ℕ} {down : Bool}

private def extend {α : Type} (f : Fin n → α) (b : α) : Fin (n+1) → α :=
  Fin.lastCases (motive := fun _ => α) b f

private theorem extend_old {α : Type} (f : Fin n → α) (b : α) (i : Fin n) :
    extend f b i.castSucc = f i := Fin.lastCases_castSucc i

private theorem extend_new {α : Type} (f : Fin n → α) (b : α) :
    extend f b (Fin.last n) = b := Fin.lastCases_last

private theorem extend_anchor {α : Type} (f : Fin (n+1) → α) (b : α) :
    extend f b 0 = f 0 := by
  simpa only [Fin.castSucc_zero] using extend_old f b 0

/-- A sequence with no cuts consists of one column of distinct points. -/
theorem initial (size : need h 0 ≤ S.card) : Nonempty (Sequence S rank down h 0) := by
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq (show 120 ≤ S.card by simpa [need] using size)
  exact ⟨{
    row := fun _ => B.orderEmbOfFin card
    cuts := Fin.elim0
    mem := fun _ i => sub (B.orderEmbOfFin_mem card i)
    inj := fun _ => (B.orderEmbOfFin card).injective
    track := fun j => Fin.elim0 j
    side := fun j => Fin.elim0 j
    rankCell := fun j => Fin.elim0 j
    rankSide := fun j => Fin.elim0 j
  }⟩

/-- All old points lie in the same cells as the anchor at the new levels.
The chosen column lies strictly beyond these cells in both orders. -/
theorem Sequence.append (q : Sequence A rank down h n) (sub : A ⊆ S)
    (f : Fin 120 → ℕ) (inj : Function.Injective f) (mem : ∀ i, f i ∈ S)
    (u v : Fin h)
    (same : ∀ a ∈ A, ∀ b ∈ A, a / 2^u.val = b / 2^u.val ∧
      rank a / 2^v.val = rank b / 2^v.val)
    (later : ∀ a ∈ A, ∀ i, a / 2^u.val < f i / 2^u.val ∧
      earlier down (rank a / 2^v.val) (rank (f i) / 2^v.val)) :
    Nonempty (Sequence S rank down h (n+1)) := by
  have old : ∀ j : Fin (n+1), ∀ a : Fin (n+2), a.val ≤ j.val →
      ∃ b : Fin (n+1), a = b.castSucc ∧ b.val ≤ j.val := by
    intro j a le
    exact ⟨⟨a.val,le.trans_lt j.isLt⟩,Fin.ext rfl,le⟩
  refine ⟨{
    row := extend q.row f
    cuts := extend q.cuts (u,v)
    mem := ?_
    inj := ?_
    track := ?_
    side := ?_
    rankCell := ?_
    rankSide := ?_
  }⟩
  · intro j i
    cases j using Fin.lastCases with
    | last => rw [extend_new]; exact mem i
    | cast j => rw [extend_old]; exact sub (q.mem j i)
  · intro j
    cases j using Fin.lastCases with
    | last => rw [extend_new]; exact inj
    | cast j => rw [extend_old]; exact q.inj j
  · intro j a le i
    obtain ⟨b,rfl,hb⟩ := old j a le
    rw [extend_old,extend_anchor]
    cases j using Fin.lastCases with
    | last => rw [extend_new]; exact (same _ (q.mem b i) _ (q.mem 0 0)).1
    | cast j => rw [extend_old]; exact q.track j b hb i
  · intro j i
    rw [extend_anchor]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,extend_new,extend_new]
      exact (later _ (q.mem 0 0) i).1
    | cast j =>
      rw [Fin.succ_castSucc,extend_old,extend_old]
      exact q.side j i
  · intro j a le i
    obtain ⟨b,rfl,hb⟩ := old j a le
    rw [extend_old,extend_anchor]
    cases j using Fin.lastCases with
    | last => rw [extend_new]; exact (same _ (q.mem b i) _ (q.mem 0 0)).2
    | cast j => rw [extend_old]; exact q.rankCell j b hb i
  · intro j i
    rw [extend_anchor]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,extend_new,extend_new]
      exact (later _ (q.mem 0 0) i).2
    | cast j =>
      rw [Fin.succ_castSucc,extend_old,extend_old]
      exact q.rankSide j i

theorem need_step (h n : ℕ) : 120 + need h n * h^2 ≤ need h (n+1) := by
  have base : 120 ≤ need h n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have eq : need h (n+1) = need h n + need h n * h^2 := by
    unfold need
    rw [pow_succ,← Nat.mul_assoc,Nat.mul_add,Nat.mul_one]
  rw [eq]
  exact Nat.add_le_add_right base _

private theorem lt_of_cell_lt {x y d : ℕ} (lt : x / d < y / d) : x < y :=
  lt_of_not_ge fun ge => lt.not_ge (Nat.div_le_div_right ge)

/-- Different samples with a common anchor and split levels can be read
together. Only the cut immediately preceding the later column is needed. -/
theorem Sequence.across (q : Sequence S rank down h n) (r : Sequence A rank down h n)
    (anchor : q.row 0 0 = r.row 0 0) (cuts : q.cuts = r.cuts) :
    ∀ a b : Fin (n+1), a < b → ∀ i j,
      q.row a i < r.row b j ∧ earlier down (rank (q.row a i)) (rank (r.row b j)) := by
  intro a b lt i j
  cases b using Fin.cases with
  | zero => exact (Fin.not_lt_zero a lt).elim
  | succ b =>
    have ab : a.val ≤ b.val := Nat.le_of_lt_succ lt
    have low := q.track b a ab i
    have rankLow := q.rankCell b a ab i
    rw [cuts,anchor] at low rankLow
    have high := r.side b j
    have rankHigh := r.rankSide b j
    refine ⟨lt_of_cell_lt (low.trans_lt high),?_⟩
    rw [← rankLow] at rankHigh
    unfold earlier at rankHigh ⊢
    cases down <;> exact lt_of_cell_lt rankHigh

end LargeTransversals.Upper.Poly.Column

end

section

/-!
# Reserving a column on two ordered lists

Set aside the last 120 entries. Each earlier entry separates from the
first reserved one at a dyadic split in each of the two orders. A common
pair of split levels fixes both cells on the earlier side and separates
them from all reserved entries.
-/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {h B : ℕ} {S : Finset ℕ} {rank : ℕ → ℕ} {down : Bool}

/-- At the first common ancestor, the two points belong to different
children. Their quotients at the child level therefore differ by one. -/
private theorem consecutive {x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) (lt : x < y) :
    ∃ u : Fin h, x / 2^u.val + 1 = y / 2^u.val := by
  have reach : ∃ k : ℕ, x / 2^k = y / 2^k :=
    ⟨h,(Nat.div_eq_of_lt hx).trans (Nat.div_eq_of_lt hy).symm⟩
  have lim : Nat.find reach ≤ h :=
    Nat.find_min' reach ((Nat.div_eq_of_lt hx).trans (Nat.div_eq_of_lt hy).symm)
  have together := Nat.find_spec reach
  cases e : Nat.find reach with
  | zero =>
    rw [e] at together
    simp only [pow_zero,Nat.div_one] at together
    exact (lt.ne together).elim
  | succ u =>
    refine ⟨⟨u,by omega⟩,?_⟩
    have diff : x / 2^u ≠ y / 2^u := Nat.find_min reach (by omega : u < Nat.find reach)
    have le := Nat.div_le_div_right (c := 2^u) lt.le
    rw [e,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at together
    change x / 2^u + 1 = y / 2^u
    omega

/-- The last 120 entries in the order on the track. -/
private theorem reserve (size : 120 + B * h^2 ≤ S.card) :
    ∃ T ⊆ S, ∃ f : Fin 120 → ℕ, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      T.card = B*h^2 ∧ (∀ x ∈ T, x < f 0) ∧ ∀ i, f 0 ≤ f i := by
  let e := S.orderEmbOfFin rfl
  let g : Fin (B*h^2) → ℕ := fun i => e ⟨i.val,by omega⟩
  let f : Fin 120 → ℕ := fun i => e ⟨S.card - 120 + i.val,by omega⟩
  have inj : Function.Injective g := fun _ _ eq => Fin.ext (congrArg (@Fin.val S.card) (e.injective eq))
  refine ⟨univ.image g,?_,f,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact orderEmbOfFin_mem _ _ _
  · intro i j eq
    have eq' := congrArg Fin.val (e.injective eq)
    exact Fin.ext (Nat.add_left_cancel eq')
  · exact fun i => orderEmbOfFin_mem _ _ _
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact e.strictMono (by simp only [Fin.lt_def,Fin.val_zero];omega)
  intro i
  exact e.monotone (by simp only [Fin.le_def,Fin.val_zero];omega)

/-- Encode the two separation levels relative to a common anchor. -/
private theorem keys (height : 0 < h) (vals : ∀ x ∈ S, x < 2^h ∧ rank x < 2^h)
    (order : aligned rank down S) {T : Finset ℕ} (sub : T ⊆ S)
    {p : ℕ} (hp : p ∈ S) (low : ∀ x ∈ T, x < p) :
    ∃ key : ℕ → Fin h × Fin h, ∀ x ∈ T,
      x / 2^(key x).1.val + 1 = p / 2^(key x).1.val ∧
        (if down then rank p / 2^(key x).2.val + 1 = rank x / 2^(key x).2.val
         else rank x / 2^(key x).2.val + 1 = rank p / 2^(key x).2.val) := by
  have chooseKey (x) : ∃ k : Fin h × Fin h, x ∈ T →
      x / 2^k.1.val + 1 = p / 2^k.1.val ∧
        (if down then rank p / 2^k.2.val + 1 = rank x / 2^k.2.val
         else rank x / 2^k.2.val + 1 = rank p / 2^k.2.val) := by
    by_cases hx : x ∈ T
    · obtain ⟨a,b⟩ := vals x (sub hx)
      obtain ⟨c,d⟩ := vals p hp
      have lt := low x hx
      obtain ⟨u,hu⟩ := consecutive a c lt
      have e := order x (sub hx) p hp lt
      unfold earlier at e
      cases down
      · obtain ⟨v,hv⟩ := consecutive b d e
        exact ⟨(u,v),fun _ => ⟨hu,hv⟩⟩
      obtain ⟨v,hv⟩ := consecutive d b e
      exact ⟨(u,v),fun _ => ⟨hu,hv⟩⟩
    exact ⟨(⟨0,height⟩,⟨0,height⟩),fun h => (hx h).elim⟩
  exact Classical.axiomOfChoice chooseKey

/-- Keep a large common bucket in both coordinates and reserve an
injectively indexed column strictly after it in the aligned orders. -/
theorem bucket (height : 0 < h) (vals : ∀ x ∈ S, x < 2^h ∧ rank x < 2^h)
    (order : aligned rank down S) (size : 120 + B * h^2 ≤ S.card) (nz : 0 < B) :
    ∃ A ⊆ S, ∃ f : Fin 120 → ℕ, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ B ≤ A.card ∧
    ∃ u v : Fin h,
      (∀ a ∈ A, ∀ b ∈ A, a / 2^u.val = b / 2^u.val ∧
        rank a / 2^v.val = rank b / 2^v.val) ∧
      ∀ a ∈ A, ∀ i, a / 2^u.val < f i / 2^u.val ∧
        earlier down (rank a / 2^v.val) (rank (f i) / 2^v.val) := by
  obtain ⟨T,sub,f,inj,hf,card,low,first⟩ := reserve size
  obtain ⟨key,spec⟩ := keys height vals order sub (hf 0) low
  have ne : (univ : Finset (Fin h × Fin h)).Nonempty := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < T.card by rw [card]; positivity)
    exact ⟨key x,mem_univ _⟩
  have many : (univ : Finset (Fin h × Fin h)).card * B ≤ T.card := by
    rw [card,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two,Nat.mul_comm B]
  obtain ⟨⟨u,v⟩,_,count⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := key) (fun _ _ => mem_univ _) ne many
  let A := T.filter fun x => key x = (u,v)
  have each (x) (hx : x ∈ A) :
      x / 2^u.val + 1 = f 0 / 2^u.val ∧
        (if down then rank (f 0) / 2^v.val + 1 = rank x / 2^v.val
         else rank x / 2^v.val + 1 = rank (f 0) / 2^v.val) := by
    obtain ⟨ht,hk⟩ := mem_filter.mp hx
    have e := spec x ht
    rw [hk] at e
    exact e
  refine ⟨A,(filter_subset _ _).trans sub,f,inj,hf,count,u,v,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,b⟩ := each x hx
    obtain ⟨c,d⟩ := each y hy
    split_ifs at b d <;> omega
  intro x hx i
  obtain ⟨a,b⟩ := each x hx
  refine ⟨lt_of_lt_of_le (by omega : x / 2^u.val < f 0 / 2^u.val)
    (Nat.div_le_div_right (first i)),?_⟩
  have weak : if down then rank (f i) ≤ rank (f 0) else rank (f 0) ≤ rank (f i) := by
    rcases (first i).eq_or_lt with eq|lt
    · rw [eq];split <;> exact le_rfl
    have e := order _ (hf 0) _ (hf i) lt
    unfold earlier at e
    split_ifs at e ⊢ <;> exact e.le
  unfold earlier
  split_ifs at b weak ⊢
  · exact lt_of_le_of_lt (Nat.div_le_div_right weak) (by omega)
  exact lt_of_lt_of_le (by omega) (Nat.div_le_div_right weak)

end LargeTransversals.Upper.Poly.Column

end

section

/-! # Ordered columns in two simultaneous dyadic orders -/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {h n : ℕ} {S A : Finset ℕ} {rank : ℕ → ℕ} {down : Bool}

/-- Repeatedly set aside a rightmost column, keeping a large subset
whose points have a common pair of splitting levels against that column. -/
theorem build (height : 0 < h) (vals : ∀ x ∈ S, x < 2^h ∧ rank x < 2^h)
    (order : aligned rank down S) (size : need h n ≤ S.card) :
    Nonempty (Sequence S rank down h n) := by
  induction n generalizing S with
  | zero => exact initial size
  | succ n ih =>
    have pos : 0 < need h n := by unfold need; positivity
    obtain ⟨A,sub,f,inj,mem,many,u,v,same,later⟩ :=
      bucket height vals order ((need_step h n).trans size) pos
    have ord : aligned rank down A :=
      fun x hx y hy => order x (sub hx) y (sub hy)
    obtain ⟨q⟩ := ih (fun x hx => vals x (sub hx)) ord many
    exact q.append sub f inj mem u v same later

end LargeTransversals.Upper.Poly.Column

end

section

/-!
# Load of the intervals of parent choices

A point covered by several intervals determines one common dyadic cell
at the coarsest of the levels in use. All the anchors lie in this cell.
We count its sampled points, although its endpoints were computed using
the full set of possible parents.
-/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {k d e h B x p q : ℕ} {U V S : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}

/-- The full ordering of the cell, the extended start and its base. -/
theorem nested_limits (g : ParentOrder k U rank loJ hiJ) (mem : x ∈ cell U d p) :
    lower U loJ d p ≤ loJ x ∧ loJ x ≤ x ∧ x ≤ hiJ x ∧ hiJ x ≤ upper U hiJ d p := by
  have live : (cell U d p).Nonempty := ⟨x,mem⟩
  have hx := (mem_filter.mp mem).1
  rw [lower,dite_eq_left live,upper]
  exact ⟨Finset.inf'_le loJ mem,g.low x hx,g.high x hx,Finset.le_sup mem⟩

/-- The interval of the cell contains every extended start in it. -/
theorem limits (g : ParentOrder k U rank loJ hiJ) (mem : x ∈ cell U d p) :
    lower U loJ d p ≤ loJ x ∧ hiJ x ≤ upper U hiJ d p :=
  ⟨(nested_limits g mem).1,(nested_limits g mem).2.2.2⟩

private theorem coarser (mem : x ∈ cell U d p) (level : d ≤ h) :
    x / 2^h = p / 2^h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le level
  rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,(mem_filter.mp mem).2]

/-- Comparison of opposite endpoints implies the same weak order of
the anchors' indices at any common coarser level. -/
private theorem cell_order (g : ParentOrder k U rank loJ hiJ)
    (hp : p ∈ U) (hq : q ∈ U) (dh : d ≤ h) (eh : e ≤ h)
    (le : lower U loJ d p ≤ upper U hiJ e q) : p / 2^h ≤ q / 2^h := by
  have a : (cell U d p).Nonempty := ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  have b : (cell U e q).Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨u,hu,first⟩ := exists_mem_eq_inf' a loJ
  obtain ⟨v,hv,last⟩ := exists_mem_eq_sup _ b hiJ
  rw [lower,dite_eq_left a,upper,first,last] at le
  have uv : u ≤ v :=
    le_of_not_gt fun bad => (g.apart v (mem_filter.mp hv).1 u (mem_filter.mp hu).1 bad).not_ge le
  rw [← coarser hu dh,← coarser hv eh]
  exact Nat.div_le_div_right uv

/-- Even when anchors choose different levels, no point is covered more
often than the bound on the sampled population of each chosen cell. -/
theorem load (g : ParentOrder k U rank loJ hiJ) (s : V ⊆ U) (a : S ⊆ V)
    (level : ℕ → ℕ) (light : ∀ p ∈ S, (cell V (level p) p).card ≤ B) (z : ℕ) :
    (S.filter fun p => lower U loJ (level p) p ≤ z ∧ z ≤ upper U hiJ (level p) p).card ≤ B := by
  let T := S.filter fun p => lower U loJ (level p) p ≤ z ∧ z ≤ upper U hiJ (level p) p
  change T.card ≤ B
  rcases T.eq_empty_or_nonempty with empty | live
  · rw [empty,card_empty]
    exact Nat.zero_le _
  obtain ⟨p,hp,largest⟩ := T.exists_max_image level live
  obtain ⟨ps,left,right⟩ := mem_filter.mp hp
  apply le_trans _ (light p ps)
  apply card_le_card
  intro q hq
  obtain ⟨qs,low,high⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨a qs,le_antisymm
    (cell_order g (s (a qs)) (s (a ps)) (largest q hq) le_rfl (low.trans right))
    (cell_order g (s (a ps)) (s (a qs)) le_rfl (largest q hq) (left.trans high))⟩

end LargeTransversals.Upper.Poly.Column

end

section

/-!
# Sample size and the number of codes for the parent columns

The number of column cuts is kept as a variable in the polynomial
estimates. Only the final comparison uses its value 143.
-/

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search

variable {L h : ℕ}

private theorem twice (pos : 0 < L) (short : h ≤ 4*L) :
    h*h ≤ 16*L^2 ∧ 1+h^2 ≤ 17*L^2 := by
  have a : h*h ≤ 16*L^2 :=
    (Nat.mul_le_mul short short).trans_eq (by ring)
  have b : 0 < L^2 := Nat.pow_pos pos
  rw [← pow_two h] at a
  exact ⟨by rw [← pow_two]; exact a,by omega⟩

private theorem need_bound (n : ℕ) (pos : 0 < L) (short : h ≤ 4*L) :
    need h n ≤ (120*17^n) * L^(2*n) := by
  unfold need
  refine (Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left (twice pos short).2 n)).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_assoc]

private theorem extraction_bound (n : ℕ) (pos : 0 < L) (short : h ≤ 4*L) :
    2*h*(need h n)^2*L^8 ≤ (8*(120*17^n)^2) * L^(1 + 2*n*2 + 8) := by
  refine (Nat.mul_le_mul_right (L^8) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 2 short) (Nat.pow_le_pow_left (need_bound n pos short) 2))).trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_add L (1 + 2*n*2) 8, pow_add L 1 (2*n*2), pow_one]
  ring

private theorem code_bound (n : ℕ) (pos : 0 < L) (short : h ≤ 4*L) :
    (h+1)*(2*(h*h)^n) ≤ (10*16^n) * L^(2*n+1) := by
  have x : h+1 ≤ 5*L := by omega
  refine (Nat.mul_le_mul x
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (twice pos short).1 n))).trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_succ]
  ring

private theorem pay {a d b : ℕ} (pos : 0 < L) (fixed : a ≤ L) (room : d + 1 ≤ b) :
    a * L^d ≤ L^b := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ fixed).trans
    ((pow_succ L d).ge.trans (Nat.pow_le_pow_right pos room))

private theorem half (n m : ℕ) (big : 4 ≤ L) (eq : n+40 = m) : L^n < L^m/2 := by
  subst m
  have pos : 0 < L := by omega
  have a : 4 ≤ L^40 := big.trans (Nat.le_self_pow (by decide) _)
  refine (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_
  rw [pow_add]
  have b : 0 < L^n := Nat.pow_pos pos
  exact le_trans (by omega) (Nat.mul_le_mul_left _ a)

theorem parent_size : ∀ᶠ k : ℕ in atTop,
    let L := logK k
    let h := 3*L+1
    0 < L ∧ k^3 < 2^h ∧ L^700 < L^740/2 ∧
      2*h*(need h 143)^2*L^8 ≤ L^700 ∧ Fintype.card (Key h) ≤ L^288 := by
  filter_upwards [tendsto_logK.eventually_ge_atTop 4,
    tendsto_logK.eventually_ge_atTop (8*(120*17^143)^2),
    tendsto_logK.eventually_ge_atTop (10*16^143)] with k big first second
  have pos : 0 < logK k := Nat.succ_pos _
  have short : 3*logK k+1 ≤ 4*logK k := by omega
  have bound := Form.depth (k:=k) (n:=k^3) le_rfl
  have e1 := pay (b:=700) (d:=1+2*143*2+8) pos first (by decide)
  have e2 := (extraction_bound 143 pos short).trans e1
  refine ⟨pos,bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),
    half 700 740 big (by decide),e2,?_⟩
  simp only [Key,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fun]
  exact (code_bound 143 pos short).trans (pay (b:=288) (d:=2*143+1) pos second (by decide))

end LargeTransversals.Upper.Poly.Column

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly.Column
open Finset Filter Search
open scoped Classical

/-- A certificate keeps the small cell and the ordered columns inside it.
The code only remembers the scale, the orientation and two split levels
for each column after the first. -/
structure Certificate (rank : ℕ → ℕ) (V : Finset ℕ) (p h B : ℕ) where
  level : Fin (h+1)
  small : (cell V level.val p).card ≤ B
  down : Bool
  domain : Finset ℕ
  within : domain ⊆ cell V level.val p
  columns : Sequence domain rank down h 143
  anchor : columns.row 0 0 = p

variable {k p h B R : ℕ} {rank loJ hiJ : ℕ → ℕ} {U V W : Finset ℕ}

def Certificate.key (a : Certificate rank V p h B) : Key h :=
  (a.level,a.down,a.columns.cuts)

theorem find_anchor (g : ParentOrder k U rank loJ hiJ) (height : 0 < h) (items : k^3 < 2^h)
    (sub : V ⊆ U) (w : W ⊆ V) (room : 2*h*(need h 143)^2*R ≤ B)
    (b : 1 ≤ B) (cap : B < V.card) (many : V.card < W.card * R) :
    ∃ p ∈ W, Nonempty (Certificate rank V p h B) := by
  have pos : 0 < need h 143 := by unfold need; positivity
  obtain ⟨d,dh,q,_,small,big⟩ := rich b (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ pos.ne') : 1 ≤ (need h 143)^2) w
    (fun x hx => (g.track x (sub hx)).trans_lt items) cap room many
  have z : cell W d q ⊆ U := (filter_subset _ _).trans (w.trans sub)
  obtain ⟨S,part,size,down,order⟩ :=
    monotone_set (g.inj.mono (show (cell W d q : Set ℕ) ⊆ U from fun _ hx => z hx)) big pos
  have vals (x) (hx : x ∈ S) : x < 2^h ∧ rank x < 2^h :=
    ⟨(g.track x (z (part hx))).trans_lt items,(g.bound x (z (part hx))).trans_lt items⟩
  obtain ⟨a⟩ := build height vals order size
  let p := a.row 0 0
  obtain ⟨hp,eq⟩ := mem_filter.mp (part (a.mem 0 0))
  have same : cell V d p = cell V d q := by
    unfold cell p
    rw [eq]
  have inside : S ⊆ cell V d p := by
    rw [same]
    exact part.trans (filter_subset_filter _ w)
  exact ⟨p,hp,⟨⟨⟨d,Nat.lt_succ_of_le dh⟩,same.symm ▸ small,down,S,inside,a,rfl⟩⟩⟩

def good (rank : ℕ → ℕ) (h B : ℕ) (V : Finset ℕ) :=
  V.filter fun p => Nonempty (Certificate rank V p h B)

theorem many_anchors (g : ParentOrder k U rank loJ hiJ)
    (height : 0 < h) (items : k^3 < 2^h) (sub : V ⊆ U)
    (room : 2*h*(need h 143)^2*R ≤ B) (b : 1 ≤ B) (cap : B < V.card) :
    (V.card - (good rank h B V).card) * R ≤ V.card := by
  have gg : good rank h B V ⊆ V := filter_subset _ _
  rw [← card_sdiff_of_subset gg]
  by_contra! many
  obtain ⟨p,out,e⟩ := find_anchor g height items sub sdiff_subset room b cap many
  exact (mem_sdiff.mp out).2 (mem_filter.mpr ⟨(mem_sdiff.mp out).1,e⟩)

end LargeTransversals.Upper.Poly.Column

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open Finset Filter Search
open scoped Classical

namespace Column

variable {k p h B r : ℕ} {rank loJ hiJ : ℕ → ℕ} {U V W : Finset ℕ}

private theorem order_of_key (a : Certificate rank V p h B) (b : Certificate rank W p h B)
    (eq : a.key = b.key) :
    ∀ i j : Fin 144, i < j → ∀ u v,
      a.columns.row i u < b.columns.row j v ∧
      earlier a.down (rank (a.columns.row i u)) (rank (b.columns.row j v)) := by
  rcases a with ⟨d,sz,down,S,part,q,aq⟩
  rcases b with ⟨d',sz',down',T,part',t,at'⟩
  obtain ⟨_,side,cut⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  change down = down' at side
  subst down'
  exact q.across t (aq.trans at'.symm) cut

abbrev ArrayOfRows := Fin 144 → Fin 120 → ℕ

private theorem choices (rank : ℕ → ℕ) (h B : ℕ) [NeZero h] :
    ∃ (f : Finset ℕ → ℕ → Key h) (row : Finset ℕ → ℕ → ArrayOfRows),
      ∀ V p, p ∈ good rank h B V →
        ∃ c : Certificate rank V p h B, f V p = c.key ∧ row V p = c.columns.row := by
  have one (V : Finset ℕ) (p : ℕ) : ∃ (a : Key h) (b : ArrayOfRows),
      p ∈ good rank h B V →
        ∃ c : Certificate rank V p h B, a = c.key ∧ b = c.columns.row := by
    by_cases test : p ∈ good rank h B V
    · obtain ⟨c⟩ := (mem_filter.mp test).2
      exact ⟨c.key,c.columns.row,fun _ => ⟨c,rfl,rfl⟩⟩
    exact ⟨default,default,fun h => False.elim (test h)⟩
  choose f row ok using one
  exact ⟨f,row,ok⟩

theorem assemble (order : ParentOrder k U rank loJ hiJ) (height : 0 < h)
    (items : k^3 < 2^h) (b : 1 ≤ B) (cap : B < logK k ^ 740 / 2)
    (room : 2*h*(need h 143)^2*logK k^8 ≤ B) (capacity : Fintype.card (Key h) ≤ r) :
    Nonempty (TableBook k r B U rank loJ hiJ) := by
  let _ : NeZero h := ⟨height.ne'⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (capacity.trans_eq (Fintype.card_fin r).symm)
  let dec := Function.invFun enc
  have inv : ∀ i, dec (enc i) = i := Function.leftInverse_invFun enc.injective
  obtain ⟨f,row,spec⟩ := choices rank h B
  let ok := good rank h B
  have sub (V : Finset ℕ) : ok V ⊆ V := filter_subset _ _
  have row_mem (V : Finset ℕ) (p : ℕ) (a : p ∈ ok V) (j i) :
      row V p j i ∈ cell V (f V p).1.val p := by
    obtain ⟨c,tag,eq⟩ := spec V p a
    rw [tag,eq]
    exact c.within (c.columns.mem _ _)
  have pos (V : Finset ℕ) (s : Sample k U V) (p : ℕ) (a : p ∈ ok V) (j i) :
      row V p j i ∈ cell U (f V p).1.val p :=
    filter_subset_filter _ s.sub (row_mem V p a j i)
  refine ⟨⟨ok,fun V p => enc (f V p),row,fun p u => lower U loJ (dec u).1.val p,
    fun p u => upper U hiJ (dec u).1.val p,fun u => (dec u).2.1,
    fun _ => sub _,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro V s
    exact many_anchors order height items s.sub room b (cap.trans_le s.lower)
  · intro V s z
    simp only [inv]
    apply load order s.sub (sub V) (fun p => (f V p).1.val)
    intro p a
    obtain ⟨c,eq,_⟩ := spec V p a
    rw [eq]
    exact c.small
  · intro V p _ a
    obtain ⟨c,_,eq⟩ := spec V p a
    rw [eq]
    exact c.anchor
  · intro V p _ a j i
    exact (mem_filter.mp (row_mem V p a j i)).1
  · intro V p _ a j
    obtain ⟨c,_,eq⟩ := spec V p a
    rw [eq]
    exact c.columns.inj j
  · intro V p s a j i
    rw [inv]
    exact (limits order (pos V s p a j i)).1
  · intro V p s a j i
    rw [inv]
    exact (limits order (pos V s p a j i)).2
  · intro V W p _ _ a b same
    obtain ⟨c,tag,eq⟩ := spec V p a
    obtain ⟨e,tag',eq'⟩ := spec W p b
    rw [inv,tag,eq,eq']
    exact order_of_key c e (tag.symm.trans ((enc.injective same).trans tag'))

end Column

private theorem positive_power {L : ℕ} (pos : 0 < L) (n : ℕ) : 1 ≤ L^n :=
  Nat.pow_pos pos

theorem deterministic : Deterministic := by
  filter_upwards [Column.parent_size] with k scale
  obtain ⟨pos,items,cap,room,bound⟩ := scale
  intro U rank loJ hiJ order
  exact Column.assemble order (Nat.succ_pos _) items (positive_power pos 700) cap room bound

end LargeTransversals.Upper.Poly

end

end
