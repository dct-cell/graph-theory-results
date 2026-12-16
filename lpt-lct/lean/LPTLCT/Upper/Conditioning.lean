module

public import LPTLCT.Upper.Rail.RandomRouting

@[expose] public section

section

/-!
# Terminal avoidance and congestion estimates

The walk with an initial ordinary step also has the same law as one
ending in an ordinary step. This bounds every positive-time visit to the
sparse terminal set. Detailed balance gives the transpose estimate needed
when summing over all starting points.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

variable {V : Type*} {t : ℕ} [DecidableEq V]

def mark (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

theorem mark_nonneg (S : Finset V) (x : V) : 0 ≤ mark S x := by
  unfold mark
  split <;> norm_num

theorem marks_nonneg (S : Finset V) (l : List V) : 0 ≤ (l.map (mark S)).sum := by
  induction l with
  | nil => simp
  | cons x r ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (mark_nonneg _ _) ih

theorem marks_ge_one {S : Finset V} {v : V} (hv : v ∈ S)
    {l : List V} (hl : v ∈ l) : 1 ≤ (l.map (mark S)).sum := by
  induction l with
  | nil => simp at hl
  | cons x r ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hl with h | h
    · subst x
      exact le_add_of_le_of_nonneg (by simp [mark, hv]) (marks_nonneg _ _)
    · exact le_add_of_nonneg_of_le (mark_nonneg _ _) (ih h)

/-- Both half-walks, retaining only the set of states visited at positive times. -/
def marks (p : Half V t × Half V t) : Finset V :=
  (states p.1).toFinset ∪ (states p.2).toFinset

theorem marks_size (p : Half V t × Half V t) : (marks p).card ≤ 2 * (t+1) := by
  have le := (card_union_le (states p.1).toFinset (states p.2).toFinset).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))
  simpa only [length_states, marks, two_mul] using le

theorem marks_pay {v : V} {S : Finset V} (hv : v ∈ S)
    {r s : Half V t} (h : v ∈ marks (r,s)) :
    1 ≤ cost (mark S) r + cost (mark S) s := by
  rcases mem_union.mp h with hr | hs
  · exact le_add_of_le_of_nonneg
      (marks_ge_one hv (List.mem_toFinset.mp hr)) (marks_nonneg _ _)
  · exact le_add_of_nonneg_of_le
      (marks_nonneg _ _) (marks_ge_one hv (List.mem_toFinset.mp hs))

namespace Chain

variable [Fintype V] (g : Chain V) {S : Finset V} {z R : ℝ}

private theorem act_mark (p : Kernel V) (S : Finset V) (x : V) :
    p.act (mark S) x = ∑ y ∈ S, p x y := by
  simp only [Kernel.act, mark, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

theorem walk_thin (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z) (i : ℕ) (x : V) :
    ∑ y ∈ S, g.walk i x y ≤ z := by
  rw [← act_mark, g.walk_comm, Kernel.comp_act]
  have le (u : V) : g.Q.act (mark S) u ≤ z := by rw [act_mark]; exact thin u
  exact ((g.lazyWalk i).act_mono (g := fun _ => z) le x).trans
    ((g.lazyWalk i).act_const z x).le

theorem walk_thin_transpose (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z)
    (ratio : ∀ x y, g.degree y ≤ R * g.degree x) (nr : 0 ≤ R)
    (i : ℕ) (y : V) :
    ∑ x ∈ S, g.walk i x y ≤ R * z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.walk_thin thin i y) nr)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  apply le_of_mul_le_mul_left _ (g.degree_pos x)
  rw [g.walk_balanced i x y, ← mul_assoc, mul_comm (g.degree x)]
  exact mul_le_mul_of_nonneg_right (ratio x y) ((g.walk i).nonneg _ _)

theorem half_thin (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z) (t : ℕ) (x : V) :
    ∑ r, g.halfWeight t x r * cost (mark S) r ≤ ((t : ℝ)+1) * z := by
  rw [g.half_cost]
  calc
    _ ≤ ∑ _i ∈ range (t+1), z := sum_le_sum fun i _ => by
      rw [act_mark]
      exact g.walk_thin thin i x
    _ = _ := by simp

theorem half_thin_transpose (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z)
    (ratio : ∀ x y, g.degree y ≤ R * g.degree x) (nr : 0 ≤ R)
    (t : ℕ) (y : V) :
    ∑ x ∈ S, ∑ r, g.halfWeight t x r * cost (mark {y}) r ≤
      ((t : ℝ)+1) * (R*z) := by
  simp only [g.half_cost, act_mark, sum_singleton]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range (t+1), R*z := sum_le_sum fun i _ =>
      g.walk_thin_transpose thin ratio nr i y
    _ = _ := by simp

theorem paired_bad (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z)
    (mixing : ∀ x y, g.pi y / 2 ≤ g.walk t x y) (a b : V) :
    (∑ p, if ¬ Disjoint S (marks p) then (g.paired t mixing).joint a b p else 0)
      ≤ 4 * ((t : ℝ)+1) * z := by
  have h := (g.paired t mixing).bad_bound a b (fun p => ¬ Disjoint S (marks p))
    (cost (mark S)) (cost (mark S)) (fun _ => marks_nonneg _ _)
    (fun _ => marks_nonneg _ _) (by
      intro r s _ h
      obtain ⟨v, hv, hm⟩ := not_disjoint_iff.mp h
      exact marks_pay hv hm)
  refine h.trans ?_
  change 2 * ((∑ r, g.halfWeight t a r * cost (mark S) r) +
    ∑ r, g.halfWeight t b r * cost (mark S) r) ≤ _
  linarith [g.half_thin thin t a, g.half_thin thin t b]

omit [Fintype V] in
private theorem double_count {I : Type*} [Fintype I]
    (f : V → ℝ) (a : I → V) (ha : ∀ i, a i ∈ S) :
    ∑ i, f (a i) = ∑ x ∈ S, ((univ.filter fun i => a i = x).card : ℝ) * f x := by
  calc
    _ = ∑ i, ∑ x ∈ S, if a i = x then f x else 0 := by
      exact sum_congr rfl fun i _ => by simp [ha i]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_filter]; simp

omit [Fintype V] in
private theorem sum_ends_le {I : Type*} [Fintype I]
    (a b : I → V) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (mult : ∀ v, (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2)
    (f : V → ℝ) (nn : ∀ x, 0 ≤ f x) :
    ∑ i, (f (a i) + f (b i)) ≤ 2 * ∑ x ∈ S, f x := by
  rw [sum_add_distrib, double_count f a ha, double_count f b hb, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro v _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mult v) (nn v)

theorem paired_load {I : Type*} [Fintype I]
    (thin : ∀ x, ∑ y ∈ S, g.Q x y ≤ z)
    (ratio : ∀ x y, g.degree y ≤ R * g.degree x) (nr : 0 ≤ R)
    (mixing : ∀ x y, g.pi y / 2 ≤ g.walk t x y)
    (a b : I → V) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (mult : ∀ v, (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2)
    (y : V) :
    (∑ i, ∑ p, if y ∈ marks p then (g.paired t mixing).joint (a i) (b i) p else 0)
      ≤ 4 * R * ((t : ℝ)+1) * z := by
  let f := fun x => ∑ r, g.halfWeight t x r * cost (mark {y}) r
  have nn (x : V) : 0 ≤ f x :=
    sum_nonneg fun r _ => mul_nonneg (g.half_nonneg t x r) (marks_nonneg _ _)
  calc
    _ ≤ ∑ i, 2 * (f (a i) + f (b i)) := by
      refine sum_le_sum fun i _ => (g.paired t mixing).bad_bound (a i) (b i)
        (fun p => y ∈ marks p) (cost (mark {y})) (cost (mark {y}))
        (fun _ => marks_nonneg _ _) (fun _ => marks_nonneg _ _) ?_
      exact fun _ _ _ h => marks_pay (mem_singleton_self y) h
    _ ≤ 2 * (2 * ∑ x ∈ S, f x) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_ends_le a b ha hb mult f nn) (by norm_num)
    _ ≤ 2 * (2 * (((t : ℝ)+1) * (R*z))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (g.half_thin_transpose thin ratio nr t y)
          (by norm_num)) (by norm_num)
    _ = _ := by ring

end Chain
end
end LargeTransversals.Upper.Mix

end

section

/-!
# From the hypotheses on a simple graph to mixing estimates
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

def adjWeight (x y : V) : ℝ := if G.Adj x y then 1 else 0

theorem adjWeight_sum (x : V) (s : Finset V) :
    ∑ y ∈ s, adjWeight G x y = ((G.neighborFinset x ∩ s).card : ℝ) := by
  have e : s.filter (G.Adj x) = G.neighborFinset x ∩ s := by
    ext y
    simp [and_comm]
  simp only [adjWeight, sum_boole, e]

theorem adjWeight_degree (x : V) :
    ∑ y, adjWeight G x y = (G.degree x : ℝ) := by
  simp [adjWeight_sum]

/-- Simple graph as a chain with unit edge weights. -/
def simple (pos : ∀ v, 0 < G.degree v) : Chain V where
  w := adjWeight G
  nonneg x y := by unfold adjWeight; split <;> norm_num
  symm x y := by
    by_cases h : G.Adj x y
    · simp [adjWeight, h, h.symm]
    · simp [adjWeight, h, show ¬ G.Adj y x from fun h' => h h'.symm]
  row_pos x := by rw [adjWeight_degree]; exact_mod_cast pos x

variable (pos : ∀ v, 0 < G.degree v) {d L t : ℕ}

theorem simple_degree (x : V) : (simple G pos).degree x = (G.degree x : ℝ) :=
  adjWeight_degree G x

theorem simple_adj {x y : V} (h : 0 < (simple G pos).w x y) : G.Adj x y := by
  by_contra no
  change 0 < adjWeight G x y at h
  simp [adjWeight, no] at h

theorem simple_vol (hi : ∀ v, G.degree v ≤ d) (s : Finset V) :
    (simple G pos).vol s ≤ d * (s.card : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ s, (d : ℝ) := by
      apply sum_le_sum
      intro x _
      rw [simple_degree]
      exact_mod_cast hi x
    _ = _ := by simp [mul_comm]

theorem simple_scale (lo : ∀ v, d ≤ 8 * G.degree v) (hi : ∀ v, G.degree v ≤ d)
    (hn : Fintype.card V ≤ 2^L) (x : V) :
    (simple G pos).vol univ ≤ 2^(L+3) * (simple G pos).degree x := by
  rw [simple_degree]
  refine le_trans (simple_vol G pos hi univ) ?_
  rw [card_univ]
  calc
    _ ≤ (8 * (G.degree x : ℝ)) * 2^L :=
      mul_le_mul (by exact_mod_cast lo x) (by exact_mod_cast hn)
        (by positivity) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem simple_ratio (lo : ∀ v, d ≤ 8 * G.degree v) (hi : ∀ v, G.degree v ≤ d)
    (x y : V) : (simple G pos).degree y ≤ 8 * (simple G pos).degree x := by
  rw [simple_degree, simple_degree]
  exact_mod_cast (hi y).trans (lo x)

theorem simple_cut (hL : 0 < L) (hi : ∀ v, G.degree v ≤ d)
    (cut : ∀ A : Finset V, d * min A.card Aᶜ.card ≤
      16 * L * ∑ v ∈ A, (G.neighborFinset v ∩ Aᶜ).card) :
    (simple G pos).Conductance (1 / (16 * (L : ℝ))) := by
  intro s
  change _ ≤ ∑ x ∈ s, ∑ y ∈ sᶜ, adjWeight G x y
  simp only [adjWeight_sum]
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 16 * (L : ℝ))]
  calc
    _ ≤ d * min (s.card : ℝ) (sᶜ.card : ℝ) := by
      rcases le_total (s.card : ℝ) (sᶜ.card : ℝ) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (simple_vol G pos hi s)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (simple_vol G pos hi sᶜ)
    _ ≤ _ := by exact_mod_cast cut s

theorem simple_thin (S : Finset V) (ht : 0 < t) (hd : t^4 ≤ d)
    (lo : ∀ v, d ≤ 8 * G.degree v)
    (sparse : ∀ v, (G.neighborFinset v ∩ S).card ≤ d / t^4 + 1) (x : V) :
    ∑ y ∈ S, (simple G pos).Q x y ≤ 16 / (t : ℝ)^4 := by
  let c := (G.neighborFinset x ∩ S).card
  have bound : c * t^4 ≤ 16 * G.degree x := by
    calc
      _ ≤ (d / t^4 + 1) * t^4 := Nat.mul_le_mul_right _ (sparse x)
      _ ≤ d + d := by rw [add_mul, one_mul]; exact Nat.add_le_add (Nat.div_mul_le_self _ _) hd
      _ ≤ 16 * G.degree x := by have := lo x; omega
  simp only [Chain.Q_apply, ← sum_div, simple_degree]
  change (∑ y ∈ S, adjWeight G x y) / _ ≤ _
  rw [adjWeight_sum, div_le_div_iff₀ (by exact_mod_cast pos x) (by positivity)]
  exact_mod_cast bound

theorem simple_mix (hL : 0 < L) (hN : Fintype.card V ≤ 2^L)
    (htime : 4 * (16*L)^2 * (2*(L+3)+2) ≤ t)
    (lo : ∀ v, d ≤ 8 * G.degree v) (hi : ∀ v, G.degree v ≤ d)
    (cut : ∀ A : Finset V, d * min A.card Aᶜ.card ≤
      16 * L * ∑ v ∈ A, (G.neighborFinset v ∩ Aᶜ).card)
    (x y : V) : (simple G pos).pi y / 2 ≤ (simple G pos).walk t x y := by
  have le : 1 / (16 * (L : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have block : 4 ≤ ((4 * (16*L)^2 : ℕ) : ℝ) * (1 / (16 * (L : ℝ)))^2 := by
    push_cast
    have : (L : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  exact ((simple G pos).mix_walk (by positivity) le (simple_cut G pos hL hi cut)
    block (simple_scale G pos lo hi hN) htime x y).1

end
end LargeTransversals.Upper.Mix

end

section

/-!
# Random connections in one expanding piece

The vertices have degree between d/8 and d, and each vertex sees only a
small fraction of the terminals. For any list of pairs with terminal
multiplicity at most two, we give the independent-variable laws needed
for the local lemma.
-/

namespace LargeTransversals.Upper.Mix

open Finset

theorem routes {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : I → V)
    {d L t : ℕ} (hL : 0 < L) (ht : 128 ≤ t) (hd : t^4 ≤ d)
    (hN : Fintype.card V ≤ 2^L)
    (htime : 4 * (16*L)^2 * (2*(L+3)+2) ≤ t)
    (degLo : ∀ v, d ≤ 8 * G.degree v) (degHi : ∀ v, G.degree v ≤ d)
    (cut : ∀ A : Finset V, d * min A.card Aᶜ.card ≤
      16 * L * ∑ v ∈ A, (G.neighborFinset v ∩ Aᶜ).card)
    (hS : ∀ v, (G.neighborFinset v ∩ S).card ≤ d / t^4 + 1)
    (aS : ∀ i, a i ∈ S) (bS : ∀ i, b i ∈ S) (dist : ∀ i, a i ≠ b i)
    (mult : ∀ v, (univ.filter fun i => a i = v).card +
      (univ.filter fun i => b i = v).card ≤ 2) :
    Nonempty (Routes G S a b t (16 / (t:ℝ)^4)) := by
  have tpos : 0 < t := by omega
  have dpos : 0 < d := lt_of_lt_of_le (pow_pos tpos _) hd
  have pos (v : V) : 0 < G.degree v := by have := degLo v; omega
  let g := simple G pos
  have thin := simple_thin G pos S tpos hd degLo hS
  have mixed := simple_mix G pos hL hN htime degLo degHi cut
  let law := g.paired t mixed
  refine ⟨{
    Ω := Half V t × Half V t
    w := fun i => law.joint (a i) (b i)
    nonneg := fun i => law.joint_nonneg _ _
    row := fun i => law.joint_total _ _
    support := marks
    size := marks_size
    path := ?_
    bad := fun i => g.paired_bad thin mixed _ _
    load := ?_
  }⟩
  · intro i p hp clear
    obtain ⟨same, left, right⟩ := law.joint_spec hp
    have chain (v : V) (r : Half V t) (hr : 0 < law.weight v r) :
        (v :: states r).IsChain (fun x y => x = y ∨ G.Adj x y) ∧
        law.finish v r ∈ states r := by
      have visit := g.half_valid (x := v) (r := r) hr
      exact ⟨visit.1.imp fun _ _ e => e.imp_right (simple_adj G pos), visit.2⟩
    obtain ⟨cl, ml⟩ := chain _ _ left
    obtain ⟨cr, mr⟩ := chain _ _ right
    rw [← same] at mr
    exact LocalLemma.path_of_halves G S _ _ _ _ (aS i) (bS i) (dist i)
      cl cr ⟨_, ml, mr⟩ clear
  · intro v
    have e := g.paired_load thin (simple_ratio G pos degLo degHi) (by norm_num)
      mixed a b aS bS mult v
    norm_num at e
    exact e

end LargeTransversals.Upper.Mix

end

section

/-!
# Parallel-edge connection statements

Edges are directed labels. In applications each label remembers the two
rays witnessing the passage. The two halves are both oriented toward a
common state, since the test on the first step need not be symmetric.
-/

namespace LargeTransversals.Upper.Mix

open Finset

variable {G E B : Type*}

noncomputable def theta [DecidableEq G] [Fintype E] (src dst : E → G)
    (w : E → ℝ) (x y : G) : ℝ :=
  ∑ e ∈ univ.filter (fun e => src e = x ∧ dst e = y), w e

def Follows (X : Finset G) (src dst : E → G) : G → List E → G → Prop
  | x, [], z => x = z ∧ x ∈ X
  | x, e :: r, z => src e = x ∧ x ∈ X ∧ Follows X src dst (dst e) r z

/-- A short list of short connections, robust against each obstruction
in a finite family. Repetitions of an edge or a vertex are permitted. -/
structure Connections (X : Finset G) (src dst : E → G) (w : E → ℝ)
    (bad : B → E → Prop) (L : ℕ) (x y : G) where
  left : Fin (L+1) → List E
  right : Fin (L+1) → List E
  meeting : ∀ i, ∃ z ∈ X, Follows X src dst x (left i) z ∧ Follows X src dst y (right i) z
  left_short : ∀ i, (left i).length ≤ L^6
  right_short : ∀ i, (right i).length ≤ L^6
  positive : ∀ i, ∀ e ∈ left i ++ right i, 0 < w e
  avoids : ∀ b, ∃ i, ∀ e ∈ left i ++ right i, ¬ bad b e

end LargeTransversals.Upper.Mix

end

section

/-!
# Symmetric walks with a common denominator

At a state whose outgoing weight is below ν we put the unused mass on
its diagonal, then lazify. Thus each labelled transition of weight w is
taken with probability w/(2ν), and the stationary law is uniform.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

/-- A symmetric weighted graph, with a uniform upper bound on row sums. -/
structure Uniform (V : Type*) [Fintype V] where
  w : V → V → ℝ
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  ν : ℝ
  positive : 0 < ν
  row : ∀ x, ∑ y, w x y ≤ ν

namespace Uniform

variable {V : Type*} [Fintype V] [DecidableEq V] (u : Uniform V)

def slack (x : V) : ℝ := u.ν - ∑ y, u.w x y

omit [DecidableEq V] in
theorem slack_nonneg (x : V) : 0 ≤ u.slack x := sub_nonneg.mpr (u.row x)

def filled (x y : V) : ℝ := u.w x y + if x = y then u.slack x else 0

theorem filled_row (x : V) : ∑ y, u.filled x y = u.ν := by
  simp [filled, sum_add_distrib, slack]

def chain : Chain V where
  w := u.filled
  nonneg x y := add_nonneg (u.nonneg x y) (by split; exact u.slack_nonneg _; exact le_rfl)
  symm x y := by
    by_cases e : x = y
    · subst y; rfl
    · simp [filled, e, Ne.symm e, u.symm x y]
  row_pos x := by rw [u.filled_row]; exact u.positive

theorem degree (x : V) : u.chain.degree x = u.ν := u.filled_row x

theorem volume (s : Finset V) : u.chain.vol s = u.ν * s.card := by
  simp [Chain.vol, degree, mul_comm]

theorem transition (x y : V) : u.chain.P x y =
    ((if x = y then u.ν + u.slack x else 0) + u.w x y) / (2 * u.ν) := by
  rw [Chain.P, Kernel.hold_apply, Kernel.idle_apply, Chain.Q_apply, degree]
  change ((if x = y then 1 else 0) + u.filled x y / u.ν) / 2 = _
  have pos := u.positive
  by_cases e : x = y <;> simp only [filled, e, ↓reduceIte] <;> field_simp <;> ring

theorem expansion {φ : ℝ}
    (cut : ∀ s : Finset V, φ * u.ν * min (s.card : ℝ) (sᶜ.card : ℝ) ≤
      ∑ x ∈ s, ∑ y ∈ sᶜ, u.w x y) :
    u.chain.Conductance φ := by
  intro s
  have min_vol : min (u.chain.vol s) (u.chain.vol sᶜ) =
      u.ν * min (s.card : ℝ) (sᶜ.card : ℝ) := by
    rw [u.volume, u.volume]
    rcases le_total (s.card : ℝ) (sᶜ.card : ℝ) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h u.positive.le)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h u.positive.le)]
  rw [min_vol, ← mul_assoc]
  refine (cut s).trans_eq ?_
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  have ne : x ≠ y := fun e => mem_compl.mp hy (e ▸ hx)
  change _ = u.filled x y
  simp [filled, ne]

/-- Explicit polynomial in the binary size bound L. -/
theorem mixed {L : ℕ} (big : 256 ≤ L) (size : Fintype.card V ≤ 2^L)
    (cut : ∀ s : Finset V, (1 / (L : ℝ)^2) * u.ν * min (s.card : ℝ) (sᶜ.card : ℝ) ≤
      ∑ x ∈ s, ∑ y ∈ sᶜ, u.w x y) (x y : V) :
    u.chain.pi y / 2 ≤ u.chain.lazyWalk (L^6) x y := by
  have hl : 0 < L := by omega
  have le : 1 / (L : ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hl
    nlinarith
  have block : 4 ≤ ((4 * L^4 : ℕ) : ℝ) * (1 / (L : ℝ)^2)^2 := by
    push_cast
    field_simp
    norm_num
  have small (x : V) : u.chain.vol univ ≤ 2^L * u.chain.degree x := by
    rw [volume, degree, card_univ, mul_comm u.ν]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) u.positive.le
  have time : 4 * L^4 * (2*L+2) ≤ L^6 := by
    calc
      _ = L^4 * (8*L+8) := by ring
      _ ≤ L^4 * L^2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring
  exact (u.chain.mix (by positivity) le (u.expansion cut) block small time x y).1

end Uniform
end
end LargeTransversals.Upper.Mix

end

section

/-!
# Halving a finite set of obstructions

Whenever each obstruction rules out at most half the mass, some outcome
of positive weight rules out at most half the obstructions. Iteration
gives a logarithmic list without constructing a product probability space.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

variable {Ω B : Type*} [Fintype Ω]

private theorem half_choice (w : Ω → ℝ) (nn : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (bad : B → Ω → Prop) [∀ b, DecidablePred (bad b)]
    [∀ x, DecidablePred (fun b => bad b x)]
    (rare : ∀ b, (∑ x, if bad b x then w x else 0) ≤ 1/2) (s : Finset B) :
    ∃ x, 0 < w x ∧ 2 * (s.filter fun b => bad b x).card ≤ s.card := by
  let count := fun x => (s.filter fun b => bad b x).card
  have eq (x : Ω) : w x * (count x : ℝ) =
      ∑ b ∈ s, if bad b x then w x else 0 := by
    calc
      _ = ∑ b ∈ s.filter (fun b => bad b x), w x := by simp [count, mul_comm]
      _ = _ := sum_filter _ _
  have upper : ∑ x, w x * (count x : ℝ) ≤ (s.card : ℝ) * (1/2) := by
    simp only [eq]
    rw [sum_comm]
    exact (sum_le_sum (s := s) (fun b _ => rare b)).trans_eq (by simp)
  by_contra! no
  have lower (x : Ω) : w x * ((s.card : ℝ) + 1) ≤ 2 * (w x * (count x : ℝ)) := by
    rcases (nn x).eq_or_lt with h | h
    · simp [← h]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (no x h : s.card + 1 ≤ 2 * count x)) h.le
  have sum := sum_le_sum (s := univ) fun x _ => lower x
  rw [← sum_mul, total, ← mul_sum] at sum
  linarith

/-- Cover all tests by at most n choices, whose individual outcomes all
have positive probability. -/
theorem cover_choices (w : Ω → ℝ) (nn : ∀ x, 0 ≤ w x) (total : ∑ x, w x = 1)
    (bad : B → Ω → Prop) [∀ b, DecidablePred (bad b)]
    (rare : ∀ b, (∑ x, if bad b x then w x else 0) ≤ 1/2) (s : Finset B)
    {n : ℕ} (size : s.card < 2^n) :
    ∃ choices : Fin n → Ω, (∀ i, 0 < w (choices i)) ∧
      ∀ b ∈ s, ∃ i, ¬ bad b (choices i) := by
  classical
  induction n generalizing s with
  | zero =>
    have empty : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using size))
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [empty]⟩
  | succ n ih =>
    obtain ⟨x, pos, compressed⟩ := half_choice w nn total bad rare s
    rw [pow_succ] at size
    let rest := s.filter (fun b => bad b x)
    have small : rest.card < 2^n := by unfold rest; omega
    obtain ⟨c, positive, good⟩ := ih rest small
    refine ⟨Fin.cons x c, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using pos
      | succ j => simpa using positive j
    · intro b hb
      by_cases h : bad b x
      · obtain ⟨j, hj⟩ := good b (mem_filter.mpr ⟨hb,h⟩)
        exact ⟨j.succ, by simpa using hj⟩
      · exact ⟨0, by simpa using h⟩

end
end LargeTransversals.Upper.Mix

end

section

/-!
# Robust connections for labelled reversible walks

The two halves use the same directed test on labels. This matters when
the state at time zero is exempt from a restriction on intermediate
states. The bound on the number of tests is independent of the number
of states or of parallel labels.
-/

namespace LargeTransversals.Upper.Mix.Sampler

open Finset
noncomputable section

variable {V E B : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (s : Sampler V E) {t : ℕ} (g : Chain V)

def coupled (t : ℕ) (lower : ∀ x y, g.pi y / 2 ≤ s.p.steps t x y) :
    Bridge V (Fin t → E) where
  pi := g.pi
  positive := g.pi_pos
  total := g.sum_pi
  weight := s.trace t
  nonneg := s.trace_nonneg t
  finish := s.finish t
  p := s.p.steps t
  ending := s.trace_expect t
  lower := lower

def penalty (bad : E → Prop) [DecidablePred bad] (e : E) : ℝ :=
  if bad e then 1 else 0

omit [Fintype E] in
private theorem penalty_nn (bad : E → Prop) [DecidablePred bad] (r : List E) :
    0 ≤ (r.map (penalty bad)).sum := by
  induction r with
  | nil => simp
  | cons e r ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (by unfold penalty; split <;> norm_num) ih

omit [Fintype E] in
private theorem penalty_hit (bad : E → Prop) [DecidablePred bad] {r : List E}
    {e : E} (mem : e ∈ r) (hit : bad e) : 1 ≤ (r.map (penalty bad)).sum := by
  induction r with
  | nil => simp at mem
  | cons d r ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · subst d
      exact le_add_of_le_of_nonneg (by simp [penalty, hit]) (penalty_nn _ _)
    · exact le_add_of_nonneg_of_le (by unfold penalty; split <;> norm_num) (ih h)

private theorem trace_bound (bad : E → Prop) [DecidablePred bad] {ε : ℝ}
    (bound : ∀ x, s.oneCost (penalty bad) x ≤ ε) (t : ℕ) (x : V) :
    ∑ r, s.trace t x r * ((List.ofFn r).map (penalty bad)).sum ≤ t * ε := by
  rw [s.trace_cost]
  calc
    _ ≤ ∑ _i ∈ range t, ε := sum_le_sum fun i _ =>
      ((s.p.steps i).act_mono (g := fun _ => ε) bound x).trans
        ((s.p.steps i).act_const _ x).le
    _ = _ := by simp

/-- A list of connections such that, for each test, both halves of a
common list entry avoid every forbidden label. -/
theorem robust [Fintype B]
    (lower : ∀ x y, g.pi y / 2 ≤ s.p.steps t x y)
    (bad : B → E → Prop) [∀ b, DecidablePred (bad b)]
    {ε : ℝ} (bound : ∀ b x, s.oneCost (penalty (bad b)) x ≤ ε)
    (safe : 8 * (t : ℝ) * ε ≤ 1) {n : ℕ} (count : Fintype.card B < 2^n)
    (x y : V) :
    ∃ left right : Fin n → List E,
      (∀ i, ∃ z : V, s.Valid x (left i) z ∧ s.Valid y (right i) z) ∧
      (∀ i, (left i).length = t ∧ (right i).length = t) ∧
      ∀ b, ∃ i, ∀ e ∈ left i ++ right i, ¬ bad b e := by
  classical
  let law := s.coupled g t lower
  let hit := fun (b : B) (p : (Fin t → E) × (Fin t → E)) =>
    ∃ e ∈ List.ofFn p.1 ++ List.ofFn p.2, bad b e
  have rare (b : B) :
      (∑ p, if hit b p then law.joint x y p else 0) ≤ 1 / 2 := by
    let f := fun r : Fin t → E => ((List.ofFn r).map (penalty (bad b))).sum
    have fn (r) : 0 ≤ f r := penalty_nn _ _
    have pay (r q : Fin t → E) (_ : 0 < law.joint x y (r,q)) (h : hit b (r,q)) :
        1 ≤ f r + f q := by
      obtain ⟨e, mem, bad_e⟩ := h
      have h := penalty_hit _ mem bad_e
      rwa [List.map_append, List.sum_append] at h
    refine (law.bad_bound x y (hit b) f f fn fn pay).trans ?_
    have l : (∑ r, law.weight x r * f r) ≤ t * ε :=
      s.trace_bound _ (bound b) t x
    have r : (∑ q, law.weight y q * f q) ≤ t * ε :=
      s.trace_bound _ (bound b) t y
    linarith
  obtain ⟨c, pos, good⟩ := cover_choices (law.joint x y)
    (law.joint_nonneg x y) (law.joint_total x y) hit rare univ
      (show (univ : Finset B).card < 2^n by rwa [card_univ])
  refine ⟨fun i => List.ofFn (c i).1, fun i => List.ofFn (c i).2, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨same, l, r⟩ := law.joint_spec (pos i)
    refine ⟨law.finish x (c i).1, s.valid_trace (n := t) (x := x) (r := (c i).1) l, ?_⟩
    rw [same]
    exact s.valid_trace (n := t) (x := y) (r := (c i).2) r
  · simp
  · intro b
    obtain ⟨i, hi⟩ := good b (mem_univ b)
    exact ⟨i, fun e he eb => hi ⟨e, he, eb⟩⟩

end
end LargeTransversals.Upper.Mix.Sampler

end

section

/-!
# Labelling all transitions of a symmetric walk

The auxiliary outcomes are pairs consisting of the destination and an
optional original edge. A missing edge records a stationary step. When
the direction of a real edge is specified, only its source and its
destination can receive its weight.
-/

namespace LargeTransversals.Upper.Mix

open Finset
noncomputable section

structure Parallel (G E : Type*) [DecidableEq G] [Fintype E] where
  X : Finset G
  src : E → G
  dst : E → G
  w : E → ℝ
  ν : ℝ
  positive : 0 < ν
  nn : ∀ e, 0 ≤ w e
  symm : ∀ x y, theta src dst w x y = theta src dst w y x
  row : ∀ x : X, ∑ y : X, theta src dst w x y ≤ ν

namespace Parallel

variable {G E : Type*} [DecidableEq G] [Fintype E] (a : Parallel G E)

def uniform : Uniform a.X where
  w x y := theta a.src a.dst a.w x y
  nonneg _ _ := sum_nonneg fun e _ => a.nn e
  symm x y := a.symm x y
  ν := a.ν
  positive := a.positive
  row := a.row

/-- Unnormalised weights, including the holding probability. -/
def raw (x y : a.X) : Option E → ℝ
  | none => if x = y then a.ν + a.uniform.slack x else 0
  | some e => if a.src e = x.val ∧ a.dst e = y.val then a.w e else 0

theorem raw_nonneg (x y : a.X) (e : Option E) : 0 ≤ a.raw x y e := by
  cases e with
  | none =>
    rw [raw]
    split
    · exact add_nonneg a.positive.le (a.uniform.slack_nonneg _)
    · exact le_rfl
  | some e =>
    rw [raw]
    split
    · exact a.nn e
    · exact le_rfl

theorem sum_raw (x y : a.X) :
    ∑ e, a.raw x y e / (2 * a.ν) = a.uniform.chain.P x y := by
  rw [← sum_div, Fintype.sum_option, Uniform.transition]
  change (a.raw x y none + ∑ e, a.raw x y (some e)) / (2*a.ν) =
    ((if x = y then a.ν + a.uniform.slack x else 0) +
      theta a.src a.dst a.w x y) / (2 * a.ν)
  simp only [raw, theta, sum_filter]

theorem denom_pos : 0 < 2 * a.ν := mul_pos (by norm_num) a.positive

def sampler : Sampler a.X (a.X × Option E) where
  dest := Prod.fst
  weight x e := a.raw x e.1 e.2 / (2 * a.ν)
  nonneg x e := div_nonneg (a.raw_nonneg _ _ _) a.denom_pos.le
  p := a.uniform.chain.P
  mean x f := by
    rw [Fintype.sum_prod_type, Kernel.act]
    exact sum_congr rfl fun y _ => by dsimp only; rw [← sum_mul, sum_raw]

theorem raw_pos {x y : a.X} {e : Option E} (pos : 0 < a.sampler.weight x (y,e)) :
    0 < a.raw x y e := by
  change 0 < a.raw x y e / (2 * a.ν) at pos
  simpa only [lt_div_iff₀ a.denom_pos, zero_mul] using pos

/-- Delete all stationary labels. The retained edges are positive and form
a walk with exactly the original endpoints inside the part. -/
theorem follows {x z : a.X} {r : List (a.X × Option E)}
    (h : a.sampler.Valid x r z) :
    Follows a.X a.src a.dst x.val (r.filterMap Prod.snd) z.val ∧
      ∀ e ∈ r.filterMap Prod.snd, 0 < a.w e := by
  induction r generalizing x with
  | nil =>
    rw [Sampler.Valid] at h
    subst z
    exact ⟨⟨rfl, x.property⟩, by simp⟩
  | cons d l ih =>
    obtain ⟨y, e⟩ := d
    rw [Sampler.Valid] at h
    have tail := ih (x := y) h.2
    have pos := a.raw_pos h.1
    cases e with
    | none =>
      have eq : x = y := by
        by_contra ne
        simp [raw, ne] at pos
      subst x
      simpa using tail
    | some e =>
      have endpoints : a.src e = x.val ∧ a.dst e = y.val := by
        by_contra ne
        simp only [raw, ite_eq_right ne, lt_self_iff_false] at pos
      rw [raw, ite_eq_left endpoints] at pos
      simp only [List.filterMap_cons, Follows]
      refine ⟨⟨endpoints.1, x.property, ?_⟩, ?_⟩
      · rw [endpoints.2]
        exact tail.1
      · intro d hd
        rcases List.mem_cons.mp hd with eq | mem
        · subst d; exact pos
        · exact tail.2 d mem

end Parallel
end
end LargeTransversals.Upper.Mix

end

section

/-!
# Charging only the prohibited labelled transitions
-/

namespace LargeTransversals.Upper.Mix.Parallel

open Finset
noncomputable section

variable {G E : Type*} [DecidableEq G] [Fintype E] (a : Parallel G E)

/-- Obstruction of an original edge. A stationary outcome is always safe. -/
def blocked (bad : E → Prop) (p : a.X × Option E) : Prop :=
  match p.2 with
  | none => False
  | some e => bad e

instance (bad : E → Prop) [dec : DecidablePred bad] :
    DecidablePred (a.blocked bad) := by
  rintro ⟨_, _ | e⟩
  · exact isFalse id
  · exact dec e

private theorem raw_sum_dest (x : a.X) (e : E) :
    ∑ y : a.X, a.raw x y (some e) =
      if a.src e = x.val ∧ a.dst e ∈ a.X then a.w e else 0 := by
  by_cases dest : a.dst e ∈ a.X
  · let z : a.X := ⟨a.dst e, dest⟩
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · simp [raw, z, dest]
    · intro y _ ne
      have hy : a.dst e ≠ y.val := fun h => ne (Subtype.ext h.symm)
      simp [raw, hy]
  · rw [ite_eq_right (fun h => dest h.2)]
    apply sum_eq_zero
    intro y _
    have hy : a.dst e ≠ y.val := fun h => dest (h.symm ▸ y.property)
    simp [raw, hy]

/-- Exact failure mass at the next step, including the common denominator. -/
theorem one_cost (bad : E → Prop) [DecidablePred bad] (x : a.X) :
    a.sampler.oneCost (Sampler.penalty (a.blocked bad)) x =
      (∑ e ∈ univ.filter (fun e => a.src e = x.val ∧ a.dst e ∈ a.X ∧ bad e), a.w e)
        / (2 * a.ν) := by
  have row (y : a.X) :
      ∑ o : Option E, a.sampler.weight x (y,o) * Sampler.penalty (a.blocked bad) (y,o) =
        ∑ e, if bad e then a.raw x y (some e) / (2 * a.ν) else 0 := by
    rw [Fintype.sum_option]
    simp only [Sampler.penalty, blocked, ↓reduceIte, mul_zero, zero_add, mul_ite, mul_one]
    rfl
  rw [Sampler.oneCost, Fintype.sum_prod_type]
  simp only [row]
  rw [sum_comm, sum_filter, sum_div]
  apply sum_congr rfl
  intro e _
  by_cases h : bad e
  · simp only [h, ↓reduceIte, ← sum_div, raw_sum_dest, and_true]
  · simp [h]

theorem blocked_free {bad : E → Prop} {r : List (a.X × Option E)}
    (free : ∀ q ∈ r, ¬ a.blocked bad q) :
    ∀ e ∈ r.filterMap Prod.snd, ¬ bad e := by
  intro e he
  obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp he
  have hf := free _ hq
  simpa only [blocked, eq] using hf

end
end LargeTransversals.Upper.Mix.Parallel

end

section

/-!
# Robust connections in a weighted part of a directed multigraph

For every two groups we retain at most L+1 pairs of directed lists, each
of length at most L⁶. The two lists end together. For every deletion test
some pair avoids all prohibited edges. The lists are produced before any
test is specified as the one to be avoided.
-/

namespace LargeTransversals.Upper.Mix

open Finset

variable {G E B : Type*} [DecidableEq G] [Fintype E] [Fintype B]

private theorem Parallel.connect (a : Parallel G E)
    (bad : B → E → Prop) [∀ b, DecidablePred (bad b)]
    {L : ℕ} (hL : 256 ≤ L) (hN : a.X.card ≤ 2^L) (hB : Fintype.card B ≤ 2^L)
    (cut : ∀ S : Finset a.X,
      (1 / (L : ℝ)^2) * a.ν * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
        ∑ x ∈ S, ∑ y ∈ Sᶜ, theta a.src a.dst a.w x y)
    (loss : ∀ b x, x ∈ a.X → 4 * (L:ℝ)^6 *
      (∑ e ∈ univ.filter (fun e => a.src e = x ∧ a.dst e ∈ a.X ∧ bad b e), a.w e)
        ≤ a.ν)
    (x y : a.X) :
    Nonempty (Connections a.X a.src a.dst a.w bad L x y) := by
  have hl : 0 < L := by omega
  have size : Fintype.card a.X ≤ 2^L := by rwa [Fintype.card_coe]
  have lower (u v : a.X) : a.uniform.chain.pi v / 2 ≤ a.sampler.p.steps (L^6) u v :=
    a.uniform.mixed hL size cut u v
  have count : Fintype.card B < 2^(L+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^L := by positivity
    omega
  have bound (b : B) (u : a.X) :
      a.sampler.oneCost (Sampler.penalty (a.blocked (bad b))) u ≤ 1 / (8 * (L:ℝ)^6) := by
    rw [a.one_cost, div_le_div_iff₀ a.denom_pos (by positivity)]
    linarith [loss b _ u.property]
  have safe : 8 * ((L^6 : ℕ) : ℝ) * (1 / (8 * (L:ℝ)^6)) ≤ 1 := by
    rw [Nat.cast_pow, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨r, s, meet, len, good⟩ := a.sampler.robust a.uniform.chain lower
    (fun b => a.blocked (bad b)) bound safe count x y
  refine ⟨{
    left := fun i => (r i).filterMap Prod.snd
    right := fun i => (s i).filterMap Prod.snd
    meeting := ?_
    left_short := fun i => (List.length_filterMap_le _ _).trans_eq (len i).1
    right_short := fun i => (List.length_filterMap_le _ _).trans_eq (len i).2
    positive := ?_
    avoids := ?_
  }⟩
  · intro i
    obtain ⟨z, l, r⟩ := meet i
    exact ⟨z.val, z.property, (a.follows l).1, (a.follows r).1⟩
  · intro i e he
    obtain ⟨z, l, r⟩ := meet i
    exact (List.mem_append.mp he).elim ((a.follows l).2 e) ((a.follows r).2 e)
  · intro b
    obtain ⟨i, hi⟩ := good b
    exact ⟨i, by simpa only [List.filterMap_append] using a.blocked_free hi⟩

/-- Directed parallel-edge version of the connection theorem. The weight
sum between two vertices is symmetric. Individual tests need not be. -/
theorem connectors (X : Finset G) (src dst : E → G) (w : E → ℝ)
    (bad : B → E → Prop) [∀ b, DecidablePred (bad b)]
    {ν : ℝ} {L : ℕ} (hL : 256 ≤ L) (hN : X.card ≤ 2^L) (hB : Fintype.card B ≤ 2^L)
    (hv : 0 < ν) (nn : ∀ e, 0 ≤ w e)
    (symm : ∀ x y, theta src dst w x y = theta src dst w y x)
    (row : ∀ x : X, ∑ y : X, theta src dst w x y ≤ ν)
    (cut : ∀ S : Finset X, (1 / (L : ℝ)^2) * ν * min (S.card : ℝ) (Sᶜ.card : ℝ) ≤
      ∑ x ∈ S, ∑ y ∈ Sᶜ, theta src dst w x y)
    (loss : ∀ b x, x ∈ X → 4 * (L:ℝ)^6 *
      (∑ e ∈ univ.filter (fun e => src e = x ∧ dst e ∈ X ∧ bad b e), w e) ≤ ν)
    (x y : G) (hx : x ∈ X) (hy : y ∈ X) :
    Nonempty (Connections X src dst w bad L x y) :=
  let a : Parallel G E := ⟨X, src, dst, w, ν, hv, nn, symm, row⟩
  a.connect bad hL hN hB cut loss ⟨x,hx⟩ ⟨y,hy⟩

end LargeTransversals.Upper.Mix

end
