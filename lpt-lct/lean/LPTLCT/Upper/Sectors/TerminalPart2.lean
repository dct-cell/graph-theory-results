module

public import LPTLCT.Upper.Sectors.BisectPart2
public import LPTLCT.Upper.Sectors.Slot
public import LPTLCT.Upper.Sectors.LandingPart1
public import LPTLCT.Upper.Sectors.Ladder

@[expose] public section

section

noncomputable section

/-!
# The common terminal set after bisection

The incidence bound for the sparse cut of each group need only hold for
the incidences on its own cut. Off that cut the bisection bound already
controls the total number of incidences across groups.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Real

variable {ξ : ℝ} {E F : Table} {group target : ℕ → ℕ}
  {k m h R C : ℕ} {W : Finset ℕ}

theorem Direct.mono (h : Direct E group target) (sub : F ⊆ E) :
    Direct F group target :=
  fun i j ne eq x y u v o p e f g a b c d =>
    h i j ne eq x y u v o p e f g (sub a) (sub b) (sub c) (sub d)

theorem Coding.mono (h : Coding R C E group target) (sub : F ⊆ E) :
    Coding R C F group target := by
  obtain ⟨dec,ok⟩ := h
  exact ⟨dec,fun x y lt eq S T a b d hs ht =>
    ok x y lt eq S T a b d (hs.mono sub) (ht.mono sub)⟩

theorem targets_mono (sub : F ⊆ E) (t : ℕ → ℕ) : targets F t ⊆ targets E t :=
  image_subset_image (image_subset_image sub)

theorem labels_mono (sub : F ⊆ E) : labels F ⊆ labels E := image_subset_image sub

theorem Keeps.mono (h : Keeps F target W) (sub : F ⊆ E) : Keeps E target W :=
  ⟨h.1.trans (image_subset_image sub),h.2⟩

theorem Keeps.card (h : Keeps E target W) : W.card ≤ (targets E target).card := by
  rw [← card_image_of_injOn h.2]
  exact card_le_card (image_subset_image h.1)

theorem Keeps.unique (h : Keeps E target W)
    {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) (eq : target x = target y) : x = y :=
  h.2 hx hy eq

namespace Large

variable (a : Large ξ k)
include a

theorem charges (N s U B : ℕ)
    (groups : (s:ℝ)*(k:ℝ)^(1-100*η ξ) ≤ m)
    (num : (N:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (terms : (U:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ))
    (charge : (B:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ))
    (depth : h ≤ 4*logK k) :
    (s:ℝ)*N + h*((U:ℝ)+B) ≤ m * (k:ℝ)^(1-ξ/2+6*η ξ) := by
  have group_part : (s:ℝ)*N ≤ m * (k:ℝ)^(1-ξ+500*η ξ) := by
    calc
      _ ≤ s * (k:ℝ)^(2-ξ+5*η ξ) := mul_le_mul_of_nonneg_left num (Nat.cast_nonneg _)
      _ = s * (k:ℝ)^(1-100*η ξ) * (k:ℝ)^(1-ξ+105*η ξ) := by
        rw [mul_assoc,← rpow_add a.kpos]
        ring_nf
      _ ≤ _ := mul_le_mul groups (rpow_le_rpow_of_exponent_le a.base (by linarith [a.eta]))
        (by positivity) (by positivity)
  have hle : (h:ℝ) ≤ 4 * (k:ℝ)^(η ξ) := by
    have n : (h:ℝ) ≤ 4 * logK k := by exact_mod_cast depth
    exact n.trans (mul_le_mul_of_nonneg_left a.log (by norm_num))
  have poly : 1+ (4*(k:ℝ)^(η ξ))*2 ≤ (k:ℝ)^(5*η ξ) := by
    have two := a.two
    have large : (16:ℝ) ≤ ((k:ℝ)^(η ξ))^4 :=
      le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) two _)
    rw [show 5*η ξ = η ξ * (4:ℕ) + η ξ by push_cast; ring,rpow_add a.kpos,
      rpow_mul_natCast a.kpos.le]
    nlinarith
  let D := (m:ℝ)*(k:ℝ)^(1-ξ+500*η ξ)
  calc
    _ ≤ D + 4*(k:ℝ)^(η ξ)*(D+D) :=
      add_le_add group_part (mul_le_mul hle (add_le_add terms charge)
        (by positivity) (by positivity))
    _ = (1+(4*(k:ℝ)^(η ξ))*2)*D := by ring
    _ ≤ (k:ℝ)^(5*η ξ) * D := mul_le_mul_of_nonneg_right poly (by unfold D; positivity)
    _ ≤ _ := by
      unfold D
      rw [mul_left_comm, ← rpow_add a.kpos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le a.base
      unfold η
      linarith [a.pos]

theorem absorb :
    m * (k:ℝ)^(1-ξ/2+6*η ξ) + m * (k:ℝ)^(1-ξ/2+6*η ξ) ≤
        m * (k:ℝ)^(1-ξ/3) := by
  rw [← mul_add,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_right a.two (by positivity)).trans
  rw [← rpow_add a.kpos]
  apply rpow_le_rpow_of_exponent_le a.base
  unfold η
  linarith [a.pos]

end Large

/-- Recover a common set directly from the two bisection tests, the
opposite-order exclusion and the collision code. -/
theorem reduce (a : Large ξ k)
    {cut : ℕ → Finset ℕ} (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (ord : Monotone target) (one : Bisect.One E group target cut)
    (no : Bisect.NoPair E group target id cut)
    (small : ∀ e ∈ E, e.2 < 2^h) (depth : h ≤ 4*logK k)
    (direct : Direct E group target) (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (ng : (groups.card:ℝ)*(k:ℝ)^(1-100*η ξ) ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (terms : ((points E).card:ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ))
    (cost : ((∑ g ∈ groups, (cut g).card : ℕ):ℝ) ≤ m * (k:ℝ)^(1-ξ+500*η ξ)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/3) := by
  obtain ⟨E',sub,fee,off⟩ := Bisect.terminal_partition groups hit ord one no small
  have fee' := (Nat.cast_le.mpr fee).trans cost
  have num' := (Nat.cast_le.mpr (card_le_card (targets_mono sub target))).trans num
  obtain ⟨W,keep,le⟩ := bound_sharp a (direct.mono sub) (code.mono sub) hr rate codes
    ((card_le_card (labels_mono sub)).trans mass) num' fee'
  have apart : ((E \ E').card:ℝ) ≤ m * (k:ℝ)^(1-ξ/2+6*η ξ) := by
    apply le_trans _ (a.charges _ _ _ _ ng num terms cost depth)
    exact_mod_cast off
  refine ⟨W,keep.mono sub,?_⟩
  apply le_trans _ ((add_le_add apart le).trans a.absorb)
  exact_mod_cast missed_le E E' W

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Representatives for a fresh search

The representative of a terminal is selected after exceptional labels
have been removed. Distinct terminals in a group then give distinct
positions. A second restriction to one incidence per label and target
permits the ordinary first-arrival bound to be applied in that group.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search

variable {E F Q : Table} {group target : ℕ → ℕ} {b r d : ℕ}

def FirstBound (E : Table) (group target : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ u : ℕ, ∀ P ⊆ E, (∀ e ∈ P, group e.1 = u) → Count.Independent target P → P.card ≤ b

/-- The two disjoint charges are the earlier occupied pairs and the
actual offers at a receiver with no earlier tag. -/
theorem first_of_occupied {c : ℕ} (occupied : ℕ → Table)
    (early : ∀ u, (occupied u).card ≤ b)
    (fresh : ∀ u : ℕ, ∀ P ⊆ E, (∀ e ∈ P, group e.1 = u) →
      (∀ e ∈ P, (e.1,target e.2) ∉ occupied u) → Count.Independent target P → P.card ≤ c) :
    FirstBound E group target (b+c) := by
  intro u P sub role ind
  let U := fun e : ℕ × ℕ => (e.1,target e.2) ∈ occupied u
  have seen : (P.filter U).card ≤ b := by
    apply le_trans _ (early u)
    exact card_le_card_of_injOn _ (fun _ he => (mem_filter.mp he).2)
      (ind.2.mono (filter_subset _ _))
  have un : (P.filter fun e => ¬ U e).card ≤ c :=
    fresh u _ ((filter_subset _ _).trans sub)
      (fun e he => role e (mem_filter.mp he).1) (fun _ he => (mem_filter.mp he).2)
      (ind.mono (filter_subset _ _))
  rw [← card_filter_add_card_filter_not (s := P) U]
  exact Nat.add_le_add seen un

theorem FirstBound.mono (p : FirstBound E group target b) (sub : F ⊆ E) :
    FirstBound F group target b :=
  fun u P hp => p u P (hp.trans sub)

theorem representatives {α : Type*} [DecidableEq α] (E : Table) (f : ℕ × ℕ → α) :
    ∃ Q ⊆ E, Set.InjOn f (Q : Set (ℕ × ℕ)) ∧ Q.image f = E.image f := by
  obtain ⟨Q,hq,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := f) (E : Set (ℕ × ℕ)) (E.image f) (fun _ hx => mem_image.mp hx)
  exact ⟨Q,hq,inj,eq⟩

/-- For each group and each occupied terminal there is one selected
incidence, even if the original supplier chosen for it was discarded. -/
structure Reps (E Q : Table) (group : ℕ → ℕ) : Prop where
  sub : Q ⊆ E
  unique : Set.InjOn (fun e => (group e.1,e.2)) (Q : Set (ℕ × ℕ))
  eq : cells Q group = cells E group

theorem choose_reps (E : Table) (group : ℕ → ℕ) :
    ∃ Q, Reps E Q group := by
  obtain ⟨Q,hq,inj,eq⟩ := representatives E (fun e => (group e.1,e.2))
  exact ⟨Q,hq,inj,eq⟩

namespace Reps

variable (p : Reps E Q group)
include p

theorem card : Q.card = (cells E group).card := by
  rw [← p.eq]
  exact (card_image_of_injOn p.unique).symm

theorem points_in_group {P : Table} (sub : P ⊆ Q) {u : ℕ}
    (role : ∀ e ∈ P, group e.1 = u) : Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) := by
  intro e he f hf eq
  exact p.unique (sub he) (sub hf) (Prod.ext ((role _ he).trans (role _ hf).symm) eq)

theorem pairs (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (first : FirstBound E group target b) :
    (Q.image fun e => (e.1,target e.2)).card ≤ b * groups.card := by
  obtain ⟨P,sub,inj,eq⟩ := representatives Q (fun e => (e.1,target e.2))
  rw [← eq,card_image_of_injOn inj]
  apply card_le_mul_card_image_of_maps_to (f := fun e => group e.1)
    (fun e he => hit _ (p.sub (sub he)))
  intro u _
  have hrole : ∀ e ∈ P.filter (fun e => group e.1 = u), group e.1 = u :=
    fun _ he => (mem_filter.mp he).2
  have inside := (filter_subset (fun e => group e.1 = u) P).trans sub
  exact first u _ (inside.trans p.sub) hrole
    ⟨p.points_in_group inside hrole,inj.mono (filter_subset _ P)⟩

end Reps

/-- The opposite-order test supplies the uniqueness condition at every
dyadic node, before any trimming of the incidence set. -/
theorem Direct.cross (direct : Direct E group target) (ord : Monotone target)
    (no : Bisect.NoMatching (Bisect.Cross E target d) group r) :
    Bisect.Controlled (Bisect.Cross E target d) group r := by
  refine ⟨?_,no⟩
  intro t i j hi hj gr
  obtain ⟨x,y,ix,iy,txy,_,xs,ys,bx,by'⟩ := hi.positions
  obtain ⟨u,v,ju,jv,tuv,_,us,vs,bu,bv⟩ := hj.positions
  have lv := Split.before_of_bits (xs.trans vs.symm) bx bv
  have ly := Split.before_of_bits (us.trans ys.symm) bu by'
  have eq : target x = target u :=
    le_antisymm ((ord lv.le).trans_eq tuv.symm) ((ord ly.le).trans_eq txy.symm)
  by_contra ne
  exact direct i j ne gr x v u y lv ly (eq.trans tuv) eq txy ix jv ju iy

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# A larger allowance for old reservations

Only the linear error from incomplete batches involves the number of
group-terminal cells. The quadratic term only sees the target count,
the label count and the palette.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Real

variable {ξ : ℝ} {k m R C : ℕ} {E : Table} {group target : ℕ → ℕ}

theorem relaxed (a : Large ξ k)
    (direct : Direct E group target) (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (instances : ((cells E group).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/12)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m * (k:ℝ)^(1-ξ/20) := by
  obtain ⟨W,L,ok,drop,cross⟩ := count direct code hr
  have root := a.root_bound num mass codes cross
  have root' : (L:ℝ) ≤ m * (k:ℝ)^(1-ξ/12) := by
    refine root.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le a.base ?_) (Nat.cast_nonneg _))
    unfold η
    linarith [a.pos]
  have both := add_le_add instances root'
  rw [← two_mul] at both
  refine ⟨W,ok,?_⟩
  have le : ((missed E W).card:ℝ) ≤ R*(((cells E group).card:ℝ)+L) := by
    rw [mul_add]
    exact_mod_cast drop
  calc
    _ ≤ (k:ℝ)^(η ξ) * (2*(m * (k:ℝ)^(1-ξ/12))) :=
      le.trans (mul_le_mul rate both (by positivity) (by positivity))
    _ ≤ (k:ℝ)^(η ξ) * ((k:ℝ)^(η ξ)*(m * (k:ℝ)^(1-ξ/12))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a.two (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc, mul_left_comm, ← rpow_add a.kpos, ← rpow_add a.kpos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le a.base
      unfold η
      linarith [a.pos]

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Size of the fresh-search charges

At a fixed binary depth a group-pair matching bound with r selected
sites costs O(r*s²) labels and O(r*s³) incidences. The estimates below
keep both terms uniform in the layer. We allow r up to k^(4η), which
includes twelve once k is sufficiently large.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Search Real

variable {ξ : ℝ} {k m s r h b u : ℕ}

structure Bill (ξ : ℝ) (k m s r h b u : ℕ) : Prop where
  large : Large ξ k
  labels : (m:ℝ) ≤ (k:ℝ)^(2-ξ+η ξ)
  groups : (s:ℝ) * (k:ℝ)^(1-100*η ξ) ≤ m
  rank : (r:ℝ) ≤ (k:ℝ)^(4*η ξ)
  height : h ≤ 3*logK k
  first : (b:ℝ) ≤ (k:ℝ)^(2-ξ+500*η ξ)
  terms : (u:ℝ) ≤ m * (k:ℝ)^(1-ξ/10)

theorem Large.twelve (a : Large ξ k) : (12:ℝ) ≤ (k:ℝ)^(4*η ξ) := by
  rw [mul_comm,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_mul_natCast a.kpos.le]
  exact (by norm_num : (12:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) a.two _)

namespace Bill

variable (a : Bill ξ k m s r h b u)
include a

theorem group_growth : (s:ℝ) ≤ (k:ℝ)^(1-ξ+101*η ξ) := by
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos a.large.kpos (1-100*η ξ))
  refine a.groups.trans (a.labels.trans ?_)
  rw [← rpow_add a.large.kpos,show 1-ξ+101*η ξ + (1-100*η ξ) = 2-ξ+η ξ by ring]

theorem square : (s:ℝ)^2 ≤ m*(k:ℝ)^(-ξ+201*η ξ) := by
  calc
    _ ≤ (s:ℝ)*(k:ℝ)^(1-ξ+101*η ξ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left a.group_growth (Nat.cast_nonneg _)
    _ = s*(k:ℝ)^(1-100*η ξ)*(k:ℝ)^(-ξ+201*η ξ) := by
      rw [mul_assoc,← rpow_add a.large.kpos]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right a.groups (by positivity)

theorem depth : (h:ℝ) ≤ (k:ℝ)^(3*η ξ) := by
  have ht : (h:ℝ) ≤ 3*logK k := by exact_mod_cast a.height
  calc
    _ ≤ (k:ℝ)^(η ξ)*(k:ℝ)^(η ξ)*(k:ℝ)^(η ξ) :=
      ht.trans (mul_le_mul ((by norm_num : (3:ℝ) ≤ 2*2).trans
        (mul_le_mul a.large.two a.large.two (by norm_num) (by positivity)))
        a.large.log (by positivity) (by positivity))
    _ = _ := by
      rw [← rpow_add a.large.kpos, ← rpow_add a.large.kpos]
      ring_nf

theorem rows : ((2*r*s^2*h:ℕ):ℝ) ≤ m * (k:ℝ)^(-ξ/2) := by
  push_cast
  calc
    _ ≤ (k:ℝ)^(η ξ)*(k:ℝ)^(4*η ξ) * (m*(k:ℝ)^(-ξ+201*η ξ)) * (k:ℝ)^(3*η ξ) :=
      mul_le_mul (mul_le_mul (mul_le_mul a.large.two a.rank (by positivity) (by positivity))
        a.square (by positivity) (by positivity)) a.depth (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm (_ * _) (m:ℝ), mul_assoc, ← rpow_add a.large.kpos,
        ← rpow_add a.large.kpos, ← rpow_add a.large.kpos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le a.large.base
      unfold η
      linarith [a.large.pos]

theorem cube : (r:ℝ)*(s:ℝ)^3 ≤ m*(k:ℝ)^(1-ξ/10) := by
  rw [pow_succ]
  calc
    _ ≤ (k:ℝ)^(4*η ξ) * (m*(k:ℝ)^(-ξ+201*η ξ) * (k:ℝ)^(1-ξ+101*η ξ)) :=
      mul_le_mul a.rank (mul_le_mul a.square a.group_growth (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (m:ℝ),mul_left_comm _ (m:ℝ),← rpow_add a.large.kpos,
        ← rpow_add a.large.kpos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le a.large.base
      unfold η
      linarith [a.large.pos]

theorem tags : (b:ℝ)*s ≤ m*(k:ℝ)^(1-ξ/10) := by
  calc
    _ ≤ (s:ℝ)*(k:ℝ)^(2-ξ+500*η ξ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left a.first (by positivity)
    _ = (s:ℝ)*(k:ℝ)^(1-100*η ξ)*(k:ℝ)^(1-ξ+600*η ξ) := by
      rw [mul_assoc,← rpow_add a.large.kpos]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul a.groups _ (by positivity) (by positivity)
      apply rpow_le_rpow_of_exponent_le a.large.base
      unfold η
      linarith [a.large.pos]

theorem incidences : ((b*s + h*(u+r*s^3) : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/12) := by
  let B := (m:ℝ)*(k:ℝ)^(1-ξ/10)
  have nn : 0 ≤ B := by unfold B; positivity
  have ge := one_le_rpow a.large.base (show 0 ≤ 3*η ξ by linarith [a.large.eta])
  have le : (1:ℝ)+2*(k:ℝ)^(3*η ξ) ≤ (k:ℝ)^(7*η ξ) := by
    rw [show 7*η ξ = 4*η ξ + 3*η ξ by ring,rpow_add a.large.kpos]
    nlinarith [a.large.twelve]
  push_cast
  calc
    _ ≤ B + (k:ℝ)^(3*η ξ) * (B+B) := add_le_add a.tags
      (mul_le_mul a.depth (add_le_add a.terms a.cube) (by positivity) (by positivity))
    _ = B * (1+2*(k:ℝ)^(3*η ξ)) := by ring
    _ ≤ B * (k:ℝ)^(7*η ξ) := mul_le_mul_of_nonneg_left le nn
    _ ≤ _ := by
      unfold B
      rw [mul_assoc,← rpow_add a.large.kpos]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply rpow_le_rpow_of_exponent_le a.large.base
      unfold η
      linarith [a.large.pos]

end Bill
end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# The terminal estimate after the exceptional labels have been removed

All bisection tests are made before the deletion. The representatives
per terminal and group are chosen afterwards, so dropping a representative
can never hide a surviving incidence.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search

variable {ξ : ℝ} {k m r b h R C : ℕ} {E : Table} {group target : ℕ → ℕ}

def remain (E : Table) (del : Finset ℕ) : Table := E.filter fun p => p.1 ∉ del

theorem remain_sub (E : Table) (del : Finset ℕ) : remain E del ⊆ E := filter_subset _ _

theorem after_deletion (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (direct : Direct E group target)
    (no : ∀ d < h, Bisect.NoMatching (Bisect.Cross E target d) group r)
    (first : FirstBound E group target b) :
    ∃ del ⊆ labels E, del.card ≤ 2*r*groups.card^2*h ∧
      (cells (remain E del) group).card ≤
        b*groups.card + h*((points E).card + r*groups.card^3) := by
  obtain ⟨del,inside,size,all⟩ := Bisect.bounded_pairs groups groups.card h r le_rfl
    hit small ord (fun d hd => direct.cross ord (no d hd))
  obtain ⟨Q,reps⟩ := choose_reps (remain E del) group
  have sub := remain_sub E del
  have new := reps.sub.trans sub
  have main := reps.pairs groups (fun e he => hit _ (sub he)) (first.mono sub)
  have bound := all Q new
  have eq : Q.filter (fun p => p.1 ∉ del) = Q :=
    filter_eq_self.mpr (fun _ he => (mem_filter.mp (reps.sub he)).2)
  rw [eq] at bound
  refine ⟨del,inside,size,?_⟩
  rw [← reps.card]
  exact bound.trans (Nat.add_le_add main (Nat.mul_le_mul_left h
    (Nat.add_le_add_right (card_le_card (image_mono Prod.snd new)) _)))

/-- The selected terminals are actual points. Both estimates refer to
the original number of rows. -/
structure Selection (E : Table) (target : ℕ → ℕ) (ξ : ℝ) (k m : ℕ) where
  del : Finset ℕ
  W : Finset ℕ
  inside : del ⊆ labels E
  keeps : Keeps E target W
  deleted : (del.card:ℝ) ≤ m*(k:ℝ)^(-ξ/2)
  loss : ((missed (remain E del) W).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/20)

theorem select_after_exact (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (direct : Direct E group target)
    (no : ∀ d < h, Bisect.NoMatching (Bisect.Cross E target d) group r)
    (first : FirstBound E group target b)
    (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (bill : Bill ξ k m groups.card r h b (points E).card) :
    ∃ q : Selection E target ξ k m, q.del.card ≤ 2*r*groups.card^2*h := by
  obtain ⟨del,sub,size,cost⟩ := after_deletion groups hit small ord direct no first
  have le := remain_sub E del
  have n := (Nat.cast_le.mpr (card_le_card (targets_mono le target))).trans num
  obtain ⟨W,ok,loss⟩ := relaxed bill.large (direct.mono le) (code.mono le) hr rate codes
    ((card_le_card (labels_mono le)).trans mass) n
    ((Nat.cast_le.mpr cost).trans bill.incidences)
  exact ⟨⟨del,W,sub,ok.mono le,(Nat.cast_le.mpr size).trans bill.rows,loss⟩,size⟩

theorem select_after (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (direct : Direct E group target)
    (no : ∀ d < h, Bisect.NoMatching (Bisect.Cross E target d) group r)
    (first : FirstBound E group target b)
    (code : Coding R C E group target)
    (hr : 0 < R) (rate : (R:ℝ) ≤ (k:ℝ)^(η ξ)) (codes : (C:ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (bill : Bill ξ k m groups.card r h b (points E).card) :
    Nonempty (Selection E target ξ k m) := by
  obtain ⟨sel,_⟩ := select_after_exact groups hit small ord direct no first code hr rate codes mass num bill
  exact ⟨sel⟩

/-- The four-cut obstruction enters only through the ban on a pair of
mixed occurrences with the prescribed coordinate comparisons. -/
theorem select_twin_exact {c w H B : ℕ} {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (direct : Direct E group target)
    (no : ∀ d < h, Bisect.NoMatching (Bisect.Cross E target d) group r)
    (first : FirstBound E group target b)
    (scale : Slot.ScalePair c w k H B (η ξ))
    (coords : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Slot.Twin E group target X T → False)
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (bill : Bill ξ k m groups.card r h b (points E).card) :
    ∃ q : Selection E target ξ k m, q.del.card ≤ 2*r*groups.card^2*h :=
  select_after_exact groups hit small ord direct no first (Slot.coding scale coords exclude)
    (Slot.demand_pos _ _ _ _) ((Nat.cast_le.mpr scale.enough).trans bill.large.log)
    scale.count mass num bill

theorem select_twin {c w H B : ℕ} {X : ℕ → Fin c → ℕ} {T : ℕ → ℕ → Fin w → ℕ}
    (groups : Finset ℕ) (hit : ∀ e ∈ E, group e.1 ∈ groups)
    (small : ∀ e ∈ E, e.2 < 2^h) (ord : Monotone target)
    (direct : Direct E group target)
    (no : ∀ d < h, Bisect.NoMatching (Bisect.Cross E target d) group r)
    (first : FirstBound E group target b)
    (scale : Slot.ScalePair c w k H B (η ξ))
    (coords : ∀ i ∈ labels E, i ≤ k^3 ∧ ∀ p, X i p ≤ k^3)
    (exclude : Slot.Twin E group target X T → False)
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (bill : Bill ξ k m groups.card r h b (points E).card) :
    Nonempty (Selection E target ξ k m) := by
  obtain ⟨sel,_⟩ := select_twin_exact groups hit small ord direct no first scale coords exclude mass num bill
  exact ⟨sel⟩

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Combining track and exterior costs

The two selections discard labels independently. Every incidence of
a surviving label is covered by a retained terminal, or added to that
label's deletion set. A fixed exceptional set may be retained separately.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Real

variable {V : Type*} [DecidableEq V] {ξ : ℝ} {k m s r h b u : ℕ}
  {F : Finset (ℕ × V)} {E : Table} {group target : ℕ → ℕ}

def surviving (F : Finset (ℕ × V)) (del : Finset ℕ) := F.filter fun p => p.1 ∉ del

structure Exterior (F : Finset (ℕ × V)) (ξ : ℝ) (k m : ℕ) where
  del : Finset ℕ
  inside : del ⊆ F.image Prod.fst
  deleted : (del.card:ℝ) ≤ m*(k:ℝ)^(-ξ/2)
  loss : ((surviving F del).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/12)

/-- The same scale suffices for a smaller matching threshold outside
the track. No hypothesis on the number of neighbors of a terminal is used. -/
theorem outside_exact (bill : Bill ξ k m s r h b u)
    {r' : ℕ} (rank : r' ≤ r)
    (groups : Finset ℕ) (size : groups.card ≤ s)
    (hit : ∀ p ∈ F, group p.1 ∈ groups)
    (ctrl : Bisect.Controlled (fun x i => (i,x) ∈ F) group r')
    (sites : ((F.image Prod.snd).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    ∃ f : Exterior F ξ k m, f.del.card ≤ 2*r'*s^2 := by
  obtain ⟨del,sub,deletion,remaining⟩ :=
    Bisect.bounded_external groups s r' size hit ctrl
  have aux : Bill ξ k m s r 1 b (F.image Prod.snd).card :=
    ⟨bill.large,bill.labels,bill.groups,bill.rank,by unfold logK; omega,bill.first,sites⟩
  refine ⟨⟨del,sub,?_,?_⟩,deletion⟩
  · apply le_trans _ aux.rows
    apply Nat.cast_le.mpr
    rw [Nat.mul_one]
    exact deletion.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rank))
  · apply le_trans _ aux.incidences
    apply Nat.cast_le.mpr
    rw [Nat.one_mul]
    exact (remaining F (Subset.refl _)).trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ rank) _).trans (Nat.le_add_left _ _))

theorem outside (bill : Bill ξ k m s r h b u)
    {r' : ℕ} (rank : r' ≤ r)
    (groups : Finset ℕ) (size : groups.card ≤ s)
    (hit : ∀ p ∈ F, group p.1 ∈ groups)
    (ctrl : Bisect.Controlled (fun x i => (i,x) ∈ F) group r')
    (sites : ((F.image Prod.snd).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)) :
    Nonempty (Exterior F ξ k m) := by
  obtain ⟨ext,_⟩ := outside_exact bill rank groups size hit ctrl sites
  exact ⟨ext⟩

namespace Large

variable (a : Large ξ k)
include a

theorem twice {e f : ℝ} (diff : e + η ξ ≤ f) :
    m*(k:ℝ)^e + m*(k:ℝ)^e ≤ m*(k:ℝ)^f := by
  rw [← mul_add,← mul_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left a.two (rpow_pos_of_pos a.kpos e).le).trans
    ((rpow_add a.kpos _ _).ge.trans (rpow_le_rpow_of_exponent_le a.base diff))

theorem pair {e e' f : ℝ} {x y : ℝ} (left : x ≤ m * (k:ℝ)^e)
    (right : y ≤ m * (k:ℝ)^e') (le : e + η ξ ≤ f) (le' : e' + η ξ ≤ f) :
    x+y ≤ m*(k:ℝ)^f := by
  have h1 := rpow_le_rpow_of_exponent_le a.base (show e ≤ f-η ξ by linarith)
  have h2 := rpow_le_rpow_of_exponent_le a.base (show e' ≤ f-η ξ by linarith)
  exact (add_le_add (left.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
    (right.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans
    (a.twice (by linarith))

end Large

namespace Selection

variable (q : Selection E target ξ k m) (f : Exterior F ξ k m)

/-- All exceptional labels in this step. -/
def drop (q : Selection E target ξ k m) (f : Exterior F ξ k m) := q.del ∪ f.del

/-- Private exclusion after both selections. -/
def pay (q : Selection E target ξ k m) (f : Exterior F ξ k m)
    (A : ℕ → Finset V) (point : ℕ → V) : ℕ → Finset V :=
  Bisect.pay (Bisect.pay A (surviving F f.del) id) (missed (remain E q.del) q.W) point

omit [DecidableEq V] in
theorem drop_le (a : Large ξ k) : ((q.drop f).card:ℝ) ≤ m*(k:ℝ)^(-ξ/3) := by
  have le : -ξ/2 + η ξ ≤ -ξ/3 := by unfold η; linarith [a.pos]
  have bound := a.pair q.deleted f.deleted le le
  exact le_trans (by exact_mod_cast (card_union_le q.del f.del)) bound

theorem pay_le (a : Large ξ k) (L : Finset ℕ) (A : ℕ → Finset V) (point : ℕ → V) :
    ((∑ i ∈ L, (q.pay f A point i).card:ℕ):ℝ) ≤
      ((∑ i ∈ L, (A i).card:ℕ):ℝ) + m*(k:ℝ)^(1-ξ/24) := by
  have cost := a.pair (f.loss) (q.loss) (f := 1-ξ/24)
    (by unfold η; linarith [a.pos]) (by unfold η; linarith [a.pos])
  have le := (Bisect.pay_le L (Bisect.pay A (surviving F f.del) id)
    (missed (remain E q.del) q.W) point).trans
      (Nat.add_le_add_right (Bisect.pay_le L A (surviving F f.del) id) _)
  rw [Nat.add_assoc] at le
  exact le_trans (by exact_mod_cast le) (add_le_add_right cost _)

theorem payment {i : ℕ} {v : V} {A : ℕ → Finset V} {point : ℕ → V} :
    v ∈ q.pay f A point i ↔
      v ∈ A i ∨ (i ∉ f.del ∧ (i,v) ∈ F) ∨
        (i ∉ q.del ∧ ∃ x, (i,x) ∈ E ∧ x ∉ q.W ∧ point x = v) := by
  simp only [pay,Bisect.mem_pay,surviving,missed,remain,mem_filter,id_eq]
  grind

theorem retains (A : ℕ → Finset V) (point : ℕ → V) (i : ℕ) :
    A i ⊆ q.pay f A point i :=
  fun _ hv => (q.payment f).mpr (.inl hv)

theorem track_cover {i x : ℕ} (A : ℕ → Finset V) (point : ℕ → V)
    (good : i ∉ q.drop f) (edge : (i,x) ∈ E) :
    x ∈ q.W ∨ point x ∈ q.pay f A point i := by
  by_cases keep : x ∈ q.W
  · exact .inl keep
  · exact .inr ((q.payment f).mpr (.inr (.inr
      ⟨fun hi => good (mem_union_left _ hi),x,edge,keep,rfl⟩)))

theorem off_cover {i : ℕ} {v : V} (A : ℕ → Finset V) (point : ℕ → V)
    (good : i ∉ q.drop f) (edge : (i,v) ∈ F) : v ∈ q.pay f A point i :=
  (q.payment f).mpr (.inr (.inl ⟨fun hi => good (mem_union_right _ hi),edge⟩))

end Selection
end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# A group count from the actual fresh histories

Offers need not have one common time. The occupied part is charged to
the actual first tags. The other part is itself a set of first arrivals.
In particular the bound is insensitive to the number of later tags.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {C : Config t} {A : State C} {B : Count.Barriers} {r : Count.Rates}
  {E Q : Table} {n : ℕ} {group target : ℕ → ℕ}

theorem first_seen (bounded : Count.Bound A B r)
    (num : ((Iic t.p.length).image C.block).card ≤ n) :
    A.occupied.card ≤ r.first n := by
  obtain ⟨U,early,ind,cov⟩ := Count.first_tags A
  have actual : ∀ e ∈ U, Count.First A B e := fun _ h => .inl (early _ h)
  have sub : (U.image fun e => C.block e.2) ⊆ (Iic t.p.length).image C.block := by
    intro x hx
    obtain ⟨⟨i,y⟩,h,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_Iic.mpr (Count.First.length (actual _ h)))
  exact (card_le_card cov).trans (card_image_le.trans ((bounded _ actual ind).trans
    (Count.Rates.first_mono ((card_le_card sub).trans num))))

def Offered (A : State C) (B : Count.Barriers) (e : ℕ × ℕ) : Prop :=
  e.2 ∉ B.single ∧ ∃ d < C.T, e ∈ A.contacts d

theorem first_from_state (bounded : Count.Bound A B r)
    (num : ((Iic t.p.length).image C.block).card ≤ n)
    (offered : ∀ e ∈ Q, Offered A B e)
    (ind : Count.Independent C.block Q) :
    Q.card ≤ 2 * r.first n := by
  let known (e : ℕ × ℕ) := (e.1,C.block e.2) ∈ A.occupied
  have seen : (Q.filter known).card ≤ r.first n := by
    apply le_trans _ (first_seen bounded num)
    exact card_le_card_of_injOn _ (fun _ he => (mem_filter.mp he).2)
      (ind.2.mono (filter_subset _ _))
  let F := Q.filter fun e => ¬ known e
  have fresh : ∀ e ∈ F, Count.First A B e := by
    intro e he
    obtain ⟨he,nk⟩ := mem_filter.mp he
    obtain ⟨ns,d,hd,h⟩ := offered e he
    exact .inr ⟨d,hd,h,ns,nk⟩
  have sub : (F.image fun e => C.block e.2) ⊆ (Iic t.p.length).image C.block := by
    intro x hx
    obtain ⟨⟨i,y⟩,h,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_Iic.mpr (Count.First.length (fresh _ h)))
  have now : F.card ≤ r.first n :=
    (bounded F fresh (ind.mono (filter_subset _ _))).trans
      (Count.Rates.first_mono ((card_le_card sub).trans num))
  rw [← card_filter_add_card_filter_not (s := Q) known,two_mul]
  exact Nat.add_le_add seen now

/-- Each group can supply a different recorded search, with its own
issuing labels and times. Only its receiver map has to agree. -/
theorem first_from_groups (t : Track G P σ)
    (ready : ∀ u ∈ (labels E).image group,
      ∃ (C : Config t) (A : State C) (B : Count.Barriers) (r : Count.Rates) (b : ℕ),
        C.block = target ∧ Count.Bound A B r ∧
        ((Iic t.p.length).image C.block).card ≤ b ∧ 2 * r.first b ≤ n ∧
        ∀ e ∈ E, group e.1 = u → Offered A B e) :
    FirstBound E group target n := by
  intro u Q sub role ind
  rcases Q.eq_empty_or_nonempty with h | ⟨e,he⟩
  · rw [h,card_empty]; exact Nat.zero_le _
  have hu : u ∈ (labels E).image group :=
    mem_image.mpr ⟨e.1,mem_image_of_mem _ (sub he),role e he⟩
  obtain ⟨cfg,A,B,r,b,rfl,bounded,num,lim,offers⟩ := ready u hu
  exact (first_from_state bounded num (fun e he => offers _ (sub he) (role e he)) ind).trans lim

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Transporting a group count to the original track

The fresh search reads positions in reverse. Number physical targets by
the reflected block name. This preserves their linear order and keeps
the cuts and intervals in the original coordinates.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Grow

def turn (n : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (n-e.1,n-e.2)

def reindex (E : Table) (n : ℕ) := E.image (turn n)

def physical (n : ℕ) (block : ℕ → ℕ) (x : ℕ) := n - block (n-x)

def InRange (E : Table) (n : ℕ) := ∀ e ∈ E, e.1 ≤ n ∧ e.2 ≤ n

variable {E Q : Table} {n b : ℕ} {group block : ℕ → ℕ}

theorem physical_mono (n : ℕ) (ord : Monotone block) : Monotone (physical n block) :=
  fun _ _ xy => Nat.sub_le_sub_left (ord (Nat.sub_le_sub_left xy _)) _

theorem physical_view (block : ℕ → ℕ) {x : ℕ} (hx : x ≤ n) :
    physical n block (n-x) = n-block x := by
  rw [physical,Nat.sub_sub_self hx]

theorem physical_targets (block : ℕ → ℕ) (E : Table) (n : ℕ) :
    (targets E (physical n block)).card ≤ ((Iic n).image block).card := by
  let f := fun i => n-i
  have sub : targets E (physical n block) ⊆ ((Iic n).image block).image f := by
    intro u hu
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨_,mem_image_of_mem _ (mem_Iic.mpr (Nat.sub_le n x)),rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem InRange.mono (h : InRange E n) (sub : Q ⊆ E) : InRange Q n :=
  fun e he => h e (sub he)

theorem InRange.inj (h : InRange E n) : Set.InjOn (turn n) (E : Set (ℕ × ℕ)) := by
  intro e he f hf eq
  have := h e he
  have := h f hf
  unfold turn at eq
  obtain ⟨hl,hr⟩ := Prod.mk.inj eq
  exact Prod.ext (by omega) (by omega)

theorem InRange.size (h : InRange E n) : (reindex E n).card = E.card :=
  card_image_of_injOn h.inj

theorem InRange.independent (h : InRange E n)
    (ind : Count.Independent (physical n block) E) :
    Count.Independent block (reindex E n) := by
  constructor
  · intro p hp q hq eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
    change n-e.2 = n-f.2 at eq
    exact congrArg (turn n) (ind.1 he hf (by
      have := h e he
      have := h f hf
      omega))
  · intro p hp q hq eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hq
    change (n-e.1,block (n-e.2)) = (n-f.1,block (n-f.2)) at eq
    obtain ⟨hl,ht⟩ := Prod.mk.inj eq
    have hl' : e.1 = f.1 := by
      have := h e he
      have := h f hf
      omega
    exact congrArg (turn n) (ind.2 he hf (Prod.ext hl' (congrArg (fun x => n-x) ht)))

theorem reflected_keep {W : Finset ℕ}
    (ind : Set.InjOn (physical n block) (W : Set ℕ)) :
    Set.InjOn block ((W.image (fun i => n-i)) : Set ℕ) := by
  intro a ha b hb eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  exact congrArg (fun x => n-x) (ind hi hj (congrArg (fun x => n-x) eq))

theorem turned_first (h : InRange E n)
    (first : FirstBound (reindex E n) group block b) :
    FirstBound E (fun i => group (n-i)) (physical n block) b := by
  intro u Q sub same ind
  rw [← (h.mono sub).size]
  apply first u _ (image_mono _ sub) _ ((h.mono sub).independent ind)
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact same e he

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t} {A : State C} {B : Count.Barriers} {r : Count.Rates}

/-- An independent physical table supplied by one group. The active
search can be the restriction of a full search to this group. -/
theorem first_from_reversed (h : InRange Q t.p.length) (bounded : Count.Bound A B r)
    (num : ((Iic t.p.length).image C.block).card ≤ n)
    (offered : ∀ e ∈ Q, Offered A B (turn t.p.length e))
    (ind : Count.Independent (physical t.p.length C.block) Q) :
    Q.card ≤ 2 * r.first n := by
  rw [← h.size]
  apply first_from_state bounded num _ (h.independent ind)
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact offered _ he

end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# Reading a single group of physical contact histories

The labels and the terminal positions are in the original coordinates.
Read the group on the reversed track so its bands point forwards. Its
earlier class supplies the detour order directly. In particular, the
coarse targets need not be the slots of the search that produced the
histories.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j cap : ℕ} {A : Frame z.t} {E : Table}

def reverseLabels (E : Table) (n : ℕ) := (labels E).image fun y => n-y

namespace Scene

variable (r : Land.Resources z j cap A E)

def band (i : ℕ) : Band :=
  Form.reflectBand true z.t.p.length (r.band (z.t.p.length-i))

def area (i : ℕ) := r.area (z.t.p.length-i)

def data (block : ℕ → ℕ) : Form.Scene where
  block := block
  starts x := (reverseLabels E z.t.p.length).filter fun y =>
    z.t.p.getVert (z.t.p.length-x) ∈ area r y
  owner x := (reverseLabels E z.t.p.length).filter fun y =>
    z.t.p.getVert (z.t.p.length-x) ∈ area r y
  prior _ := ∅
  parents _ := ∅
  detour x := A.rank (z.t.p.length-x)

theorem original {n : ℕ} (i : ℕ) (hi : i ∈ reverseLabels E n)
    (small : ∀ y ∈ labels E, y ≤ n) : n-i ∈ labels E ∧ i ≤ n := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  rw [Nat.sub_sub_self (small y hy)]
  exact ⟨hy,Nat.sub_le _ _⟩

theorem sent {e} (he : e ∈ reindex E z.t.p.length) :
    e.1 ∈ reverseLabels E z.t.p.length := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨a.1,mem_image_of_mem _ ha,rfl⟩

include r

theorem small (y) (hy : y ∈ labels E) : y ≤ z.t.p.length :=
  A.valid _ (r.roots hy)

theorem inRange : InRange E z.t.p.length := fun _ he =>
  ⟨small r _ (mem_image_of_mem _ he),r.bounded _ (mem_image_of_mem _ he)⟩

theorem back (i : ℕ) (hi : i ∈ reverseLabels E z.t.p.length) :
    z.t.p.length-i ∈ labels E ∧ i ≤ z.t.p.length :=
  original i hi (small r)

theorem original_band {i : ℕ} (hi : i ∈ reverseLabels E z.t.p.length) :
    Form.reflectBand true z.t.p.length (band r i) = r.band (z.t.p.length-i) :=
  Count.reflected_twice _ _ (r.length _ (back r _ hi).1) (r.aligned _ (back r _ hi).1)

theorem active :
    Form.Areas z.t A z.d.support.toFinset true (reverseLabels E z.t.p.length) (band r) (area r) := by
  constructor
  · intro i hi
    rw [original_band r hi]
    exact r.held _ (back r _ hi).1
  · intro i hi u hu ne
    obtain ⟨pi,li⟩ := back r i hi
    obtain ⟨pu,lu⟩ := back r u hu
    exact r.separate _ pi _ pu (fun eq => ne (by omega))
  · intro i hi
    rw [union_comm]
    exact r.away _ (back r _ hi).1

theorem bands (positive : 0 < j) :
    Shape.Bands (reverseLabels E z.t.p.length) (band r) true z.t.p.length z.d.length := by
  constructor
  · intro i hi
    obtain ⟨pp,le⟩ := back r i hi
    change z.t.p.length - (r.band (z.t.p.length-i)).root = i
    rw [r.root _ pp,Nat.sub_sub_self le]
  · intro i hi
    have pp := (back r i hi).1
    have old : (r.band (z.t.p.length-i)).Directed false := by
      simpa [positive.ne'] using r.aligned _ pp
    exact Count.reflected_direction false (r.length _ pp) old
  · exact fun i hi => Count.reflected_hi true (r.length _ (back r i hi).1)
  · intro i hi
    have pp := (back r i hi).1
    exact (congrArg (50 * ·) (Count.reflected_width true (r.length _ pp))).le.trans
      (r.narrow _ pp)
  · intro i hi u hu ne
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp ((active r).apart i hi u hu ne)
      (Count.on_area (active r) hi hx) (Count.on_area (active r) hu hy)

theorem ready (block : ℕ → ℕ) (depth : ℕ) :
    Form.Ready (data r block) (reverseLabels E z.t.p.length) depth 0 true := by
  change Set.InjOn (fun i => A.rank (z.t.p.length-i)) _
  intro i hi u hu he
  obtain ⟨pi,li⟩ := back r i hi
  obtain ⟨pu,lu⟩ := back r u hu
  have eq := A.distinct (r.roots pi) (r.roots pu) he
  omega

theorem live (block : ℕ → ℕ) :
    Form.Live z.t A z.d.support.toFinset cap (data r block) (reverseLabels E z.t.p.length)
      (reindex E z.t.p.length) true true (band r) (band r) (area r) (area r) := by
  refine ⟨fun p hp => r.roots (back r p hp).1,fun _ _ => rfl,active r,?_,?_,?_,?_,?_,?_⟩
  · intro he; contradiction
  · intro he; contradiction
  · exact fun _ _ _ hi mem => mem_filter.mpr ⟨hi,mem⟩
  · intro he; contradiction
  · intro e he _
    obtain ⟨⟨y,x⟩,hy,rfl⟩ := mem_image.mp he
    have hy' := small r _ (Land.label hy)
    have hx' := r.bounded _ (Land.point hy)
    obtain ⟨job,reg,clear⟩ := r.history y x hy
    have sent' : z.t.p.length-y ∈ reverseLabels E z.t.p.length :=
      mem_image.mpr ⟨_,Land.label hy,rfl⟩
    refine ⟨job,?_,clear,?_⟩
    · change Registered z.t (Form.reflectBand true z.t.p.length (band r (z.t.p.length-y)))
        (r.area (z.t.p.length-(z.t.p.length-y)))
        (z.t.p.length-(z.t.p.length-x)) cap job
      rw [original_band r sent',Nat.sub_sub_self hy',Nat.sub_sub_self hx']
      exact reg
    · intro p hp v hv ext
      obtain ⟨u,hu,outside,eq⟩ := reg.exterior _ ext
      obtain rfl := Sum.inl.inj eq
      exact r.tails _ (Land.label hy) _ (back r _ hp).1 _ hu outside hv
  · intro he; contradiction

end Scene
end LargeTransversals.Upper.Cube.Terminal

end

end

section

noncomputable section

/-!
# First arrivals from fresh physical histories

For a group of actual terminals every contact avoids the ordinary
range of its sender. Thus the only history needed from each selected
label is its incoming one. No occupation estimate on the intervening
time slots is necessary.
-/

namespace LargeTransversals.Upper.Cube.Terminal.Scene

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j cap M d k : ℕ} {A : Frame z.t} {E : Table}
    (r : Land.Resources z j cap A E) {block : ℕ → ℕ} {g : ℕ} {K : Finset ℕ}

theorem reach {n : ℕ} {e : ℕ × ℕ} (he : e ∈ reindex E n) : e.2 ≤ n := by
  obtain ⟨e',_,rfl⟩ := mem_image.mp he
  exact Nat.sub_le _ _

theorem stationary (pins : ∀ y ∈ labels E, z.t.p.length-y ∈ K) :
    ∀ i ∈ reverseLabels E z.t.p.length, Grid.refined z.t.p.length g K i = i := by
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact Grid.refined_fixed _ _ (pins _ hy)

include r
theorem distinct (hd : z.t.p.length < 2^d) (sort : Monotone block)
    (le : ∀ x, block x ≤ x)
    (fixed : ∀ i ∈ reverseLabels E z.t.p.length, block i = i)
    (ind : Count.Independent (physical z.t.p.length block) E) :
    Form.Distinct (data r block) (reverseLabels E z.t.p.length)
      (reindex E z.t.p.length) d 0 := by
  have moved := (inRange r).independent ind
  refine ⟨fun _ he => sent he,
    fun i hi => (back r _ hi).2.trans_lt hd, fun _ he => (reach he).trans_lt hd,
    fun _ _ => le _,fixed,sort,moved.1,moved.2,?_,?_,?_⟩
  · exact fun _ _ => Count.on_area_unique (active r).apart
  · exact fun _ _ => Count.on_area_unique (active r).apart
  · exact fun _ _ => le_rfl

theorem geometry (positive : 0 < j) (sort : Monotone block) (le : ∀ x, block x ≤ x)
    (fixed : ∀ i ∈ reverseLabels E z.t.p.length, block i = i)
    (brief : ∀ x y, block x = block y → 50*(y-x) ≤ z.d.length) :
    Shape.Geometry (data r block) (reverseLabels E z.t.p.length) (reindex E z.t.p.length)
      true z.t.p.length z.d.length (band r) (band r) := by
  refine ⟨fun _ he => reach he,fun e _ f _ eq => brief e.2 f.2 eq,bands r positive,?_,?_,?_,?_⟩
  · intro e _ i hi h
    have lo := (bands r positive).root i hi
    have dir := (bands r positive).directed i hi
    change (band r i).root < (band r i).port ∧ (band r i).port ≤ (band r i).last at dir
    have m := mem_Icc.mp h
    unfold Band.lo Band.hi at m
    have low := sort (show i ≤ e.2 by omega)
    rw [fixed _ hi] at low
    have point : block e.2 ∈ (band r i).points := by
      rw [Band.points,mem_Icc,Band.lo,Band.hi]
      have := le e.2
      omega
    exact mem_filter.mpr ⟨hi,Count.on_area (active r) hi point⟩
  · intro e; contradiction
  · intro e; contradiction
  · intro e; contradiction

theorem first (positive : 0 < j) (hd : z.t.p.length < 2^d)
    (hg : 0 < g) (size : 50*g ≤ z.d.length)
    (real : Realization z M cap j A)
    (gain : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pins : ∀ y ∈ labels E, z.t.p.length-y ∈ K)
    (ind : Count.Independent (physical z.t.p.length (Grid.refined z.t.p.length g K)) E) :
    E.card ≤ ((labels E).card + (2*(z.t.p.length/g)+1+2*K.card))*Form.factor d 0 := by
  let f := Grid.refined z.t.p.length g K
  have sort := Grid.refined_mono z.t.p.length g K
  have le := Grid.refined_le z.t.p.length g K
  have fix := stationary (z := z) (g := g) pins
  have brief (x y) (e : f x = f y) : 50*(y-x) ≤ z.d.length :=
    (Nat.mul_le_mul_left 50 (Grid.refined_width hg e)).trans size
  have bound := Form.bound (distinct r hd sort le fix ind) (ready r f d)
    (geometry r positive sort le fix brief) (live r f) hd.le real (by simpa only [Nat.add_zero] using gain)
  rw [(inRange r).size] at bound
  have sub : ((reindex E z.t.p.length).image fun e => f e.2) ⊆
      (Iic z.t.p.length).image f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem f (mem_Iic.mpr (reach he))
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add card_image_le
    ((card_le_card sub).trans (Grid.refined_total _ _ _))))

end LargeTransversals.Upper.Cube.Terminal.Scene

end

end

section

noncomputable section

/-!
# Reading a single group of the shared history

The detour order and earlier reservation are unchanged by passing to
a single class. This gives the first-arrival input for the selected
representatives without restricting the fresh search or its clock.
-/

namespace LargeTransversals.Upper.Cube.Terminal

open Finset Search Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {j cap M d k g : ℕ} {A : Frame z.t}
    {E Q : Table} {K : Finset ℕ} {group : ℕ → ℕ}

theorem sub_labels (sub : Q ⊆ E) {u : ℕ} (role : ∀ e ∈ Q, group e.1 = u) :
    labels Q ⊆ (labels E).filter (fun x => group x = u) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨mem_image_of_mem _ (sub he),role e he⟩

def group_resources (r : Land.Resources z j cap A E) (u : ℕ) (sub : Q ⊆ E)
    (role : ∀ e ∈ Q, group e.1 = u) : Land.Resources z j cap (groupFrame A group u) Q where
  band := r.band
  area := r.area
  roots _ hy := mem_groupFrame.mpr ⟨r.roots (labels_mono sub hy),
    (mem_filter.mp (sub_labels sub role hy)).2⟩
  root y hy := r.root y (labels_mono sub hy)
  port y hy := r.port y (labels_mono sub hy)
  aligned y hy := r.aligned y (labels_mono sub hy)
  length y hy := r.length y (labels_mono sub hy)
  narrow y hy := r.narrow y (labels_mono sub hy)
  held y hy := r.held y (labels_mono sub hy)
  away y hy := r.away y (labels_mono sub hy)
  tails y hy i hi := r.tails y (labels_mono sub hy) i (labels_mono sub hi)
  separate y hy i hi := r.separate y (labels_mono sub hy) i (labels_mono sub hi)
  bounded x hx := r.bounded x (image_subset_image sub hx)
  stopped x hx y hy := r.stopped x (image_subset_image sub hx) y (labels_mono sub hy)
  own y x hx := r.own y x (sub hx)
  history y x hx := r.history y x (sub hx)

def groupCost (k N g f d : ℕ) := (k + (2*(N/g)+1+2*f))*Form.factor d 0

theorem first_land (r : Land.Resources z j cap A E)
    (positive : 0 < j) (hd : z.t.p.length < 2^d) (hg : 0 < g) (size : 50*g ≤ z.d.length)
    (real : ∀ u, Realization z M cap j (groupFrame A group u))
    (gain : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pins : ∀ y ∈ labels E, z.t.p.length-y ∈ K)
    (limit : ∀ u, ((labels E).filter fun y => group y = u).card ≤ k) :
    FirstBound E group (physical z.t.p.length (Grid.refined z.t.p.length g K))
      (groupCost k z.t.p.length g K.card d) := by
  intro u Q sub role independent
  have cut := group_resources r u sub role
  have bound := Scene.first cut positive hd hg size (real u) gain
    (fun y hy => pins y (labels_mono sub hy)) independent
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    ((card_le_card (sub_labels sub role)).trans (limit u)) _))

theorem first_ladder (r : Land.Resources z j cap A E)
    (positive : 0 < j) (hd : z.t.p.length < 2^d) (hg : 0 < g) (size : 50*g ≤ z.d.length)
    (L : Ladder z M cap j A group) (depth : j ≤ M)
    (gain : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pins : ∀ y ∈ labels E, z.t.p.length-y ∈ K)
    (limit : ∀ u, (groupFrame A group u).roots.card ≤ k) :
    FirstBound E group (physical z.t.p.length (Grid.refined z.t.p.length g K))
      (groupCost k z.t.p.length g K.card d) := by
  apply first_land r positive hd hg size (L.realization depth) gain pins
  intro u
  apply le_trans _ (limit u)
  exact card_le_card (filter_subset_filter _ r.roots)

end LargeTransversals.Upper.Cube.Terminal

end

end
