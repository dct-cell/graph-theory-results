module

public import LPTLCT.Upper.Search.CountForm
public import LPTLCT.Upper.Search.LevelPickStep
public import Mathlib.Data.List.Nodup

@[expose] public section

section

noncomputable section

/-!
# A uniform conversion from powers of the binary logarithm

The same threshold works at every choice of the variable exponents
`x,p`. In particular the count inequalities can be applied again after
a new generation has selected its own exponents.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter Real

variable {ξ δ : ℝ} {k c : ℕ}

/-- A fixed real multiple of any fixed power of the binary logarithm
is eventually absorbed by an arbitrarily small power. -/
theorem eventually_polylog (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, D * (logK k : ℝ)^c ≤ (k : ℝ)^δ := by
  let e := δ / ((c:ℝ)+1)
  have pe : 0 < e := by unfold e; positivity
  filter_upwards [eventually_ge_atTop (1 : ℕ),Parents.eventually_log pe,
    Parents.eventually_power pe D] with k hk logs fixed
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : (logK k : ℝ) ≤ (k : ℝ)^e := logs k (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ (k : ℝ)^e * ((k : ℝ)^e)^c :=
      mul_le_mul fixed (pow_le_pow_left₀ (Nat.cast_nonneg _) hl c)
        (by positivity) (by positivity)
    _ = (k : ℝ)^δ := by
      rw [← rpow_mul_natCast hp.le,← rpow_add hp]
      congr 1
      unfold e
      field_simp
      ring

/-- A weighted multiplicity can be absorbed before dividing by the
weights. No positive lower bound on the quantity being counted is needed. -/
theorem eventually_log_ratio (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ {u v m : ℝ}, 0 ≤ m → u + δ ≤ v →
      (k : ℝ)^v ≤ m * (D * (logK k : ℝ)^c) → (k : ℝ)^u ≤ m := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),eventually_polylog c D hd] with k hk slack
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos := zero_lt_one.trans_le one
  intro u v m hm gap lower
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos pos δ)
  rw [← rpow_add pos]
  exact (rpow_le_rpow_of_exponent_le one gap).trans
    (lower.trans (mul_le_mul_of_nonneg_left slack hm))

theorem eventually_log_product (c : ℕ) (D : ℝ) (hd : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ {u v q : ℝ}, u + δ ≤ v →
      q ≤ (k : ℝ)^u * (D * (logK k : ℝ)^c) → q ≤ (k : ℝ)^v := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),eventually_polylog c D hd] with k hk slack
  have one : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos := zero_lt_one.trans_le one
  intro u v q gap upper
  refine (upper.trans (mul_le_mul_of_nonneg_left slack (rpow_pos_of_pos pos u).le)).trans ?_
  rw [← rpow_add pos]
  exact rpow_le_rpow_of_exponent_le one gap

def margin (ξ : ℝ) := η ξ / 10000

/-- Sufficient consequences of taking the order parameter large. -/
structure Large (ξ : ℝ) (k c : ℕ) : Prop where
  pos : 0 < ξ
  small : ξ ≤ 1/1000
  base : 1 ≤ (k : ℝ)
  loglo : 20 ≤ logK k
  fixed : 1000000 ≤ (k : ℝ)^margin ξ
  factor : (logK k : ℝ)^c ≤ (k : ℝ)^margin ξ
  logs : ∀ n : ℕ, n ≤ k^3 → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (k : ℝ)^margin ξ

theorem eventually_large (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Large ξ k c := by
  have hm : 0 < margin ξ := by unfold margin η; positivity
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop ((2:ℕ)^20),
    Parents.eventually_power hm 1000000,eventually_polylog c 1 hm,Parents.eventually_log hm]
    with k hk hlo fix fac logs
  have low : 20 ≤ logK k := (Nat.le_log_of_pow_le (by decide) hlo).trans (Nat.le_succ _)
  exact ⟨hξ,hs,by exact_mod_cast hk,low,fix,by simpa only [one_mul] using fac,logs⟩

namespace Large

variable (g : Large ξ k c)
include g

theorem kpos : (0:ℝ) < k := zero_lt_one.trans_le g.base

theorem eta_pos : 0 < η ξ := by
  have := g.pos
  unfold η
  positivity

theorem margin_pos : 0 < margin ξ := by
  unfold margin
  exact div_pos g.eta_pos (by norm_num)

theorem mono {u v : ℝ} (h : u ≤ v) : (k:ℝ)^u ≤ (k:ℝ)^v :=
  rpow_le_rpow_of_exponent_le g.base h

theorem jump {u v D : ℝ} (small : D ≤ 1000000) (gap : u + margin ξ ≤ v) :
    D * (k:ℝ)^u ≤ (k:ℝ)^v := by
  calc
    _ ≤ (k:ℝ)^margin ξ * (k:ℝ)^u :=
      mul_le_mul_of_nonneg_right (small.trans g.fixed) (rpow_pos_of_pos g.kpos _).le
    _ ≤ _ := by rw [← rpow_add g.kpos,add_comm]; exact g.mono gap

theorem prod {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ (k:ℝ)^x) (hby : b ≤ (k:ℝ)^y) :
    a * b ≤ (k:ℝ)^(x+y) := by
  rw [rpow_add g.kpos]
  exact mul_le_mul hax hby hb (ha.trans hax)

theorem prod_lower {a b x y : ℝ}
    (hax : (k:ℝ)^x ≤ a) (hby : (k:ℝ)^y ≤ b) :
    (k:ℝ)^(x+y) ≤ a * b := by
  rw [rpow_add g.kpos]
  exact mul_le_mul hax hby (rpow_pos_of_pos g.kpos y).le ((rpow_pos_of_pos g.kpos x).le.trans hax)

end Large
end LargeTransversals.Upper.Search.ClockBill

end

end

section

/-!
# Finite charging inequalities for the search

The only logarithmic square comes from the two clearance counts.
All inequalities are over natural numbers, before any asymptotic estimate.
-/

namespace LargeTransversals.Upper.Search.ClockBill

variable {r : Count.Rates} {s volume : ℕ}

/-- Sufficient numerical room, keeping the horizon multiplied through.
The constants leave slack for both the average and the six-way tests. -/
structure Room (r : Count.Rates) (s volume : ℕ) : Prop where
  time : 0 < r.T
  rows : 6 ≤ r.m
  retire : 6 * r.occupied ≤ (r.Z + 1) * r.m
  bulky : 6 * r.n ≤ (volume + 1) * r.m
  ban : 1000 * r.banCost ≤ r.m * s
  prefixes : 1000 * (r.first r.prefixBlocks * r.prefixCost) ≤ r.m * s
  walls : 1000 * r.wall ≤ r.m * s
  clearance : 100000 * ((r.occupied + r.obstacles) * r.log^2) ≤ r.m * s
  front : 10000 * (r.log * r.n) ≤ r.T * (r.m * s)

theorem log_pos (r : Count.Rates) : 1 ≤ r.log := Nat.succ_pos _

theorem slots_le (r : Count.Rates) :
    r.slots ≤ 9 * (r.occupied + r.obstacles) * r.log := by
  have h := Nat.mul_le_mul_left (r.occupied+r.obstacles) (log_pos r)
  unfold Count.Rates.slots
  linarith only [h]

theorem ordinary_le (r : Count.Rates) :
    r.ordinary + 4 * r.slots ≤ r.wall + 134 * ((r.occupied+r.obstacles) * r.log^2) := by
  have q := slots_le r
  have sq := Nat.mul_le_mul_right r.log q
  have sl := Nat.mul_le_mul_left r.slots (log_pos r)
  have bulk := Nat.mul_le_mul_left ((r.occupied+r.obstacles)*r.log) (log_pos r)
  have spare := Nat.zero_le (r.obstacles*r.log)
  unfold Count.Rates.ordinary
  linarith only [sq,sl,bulk,spare]

theorem Room.fixed (h : Room r s volume) :
    100 * (r.fixed + 4 * r.slots) ≤ r.m * s := by
  unfold Count.Rates.fixed
  linarith only [ordinary_le r,h.walls,h.clearance,h.ban,h.prefixes,Nat.zero_le (r.m*s)]

theorem Room.costly (h : Room r s volume) :
    6 * r.bill ≤ r.T * ((s/10 + 1) * r.m) := by
  have stat := Nat.mul_le_mul_left r.T h.fixed
  have n : r.n ≤ r.log * r.n := by simpa using Nat.mul_le_mul_right r.n (log_pos r)
  have rounded : s ≤ 10 * (s / 10 + 1) := by omega
  have room := Nat.mul_le_mul_left r.T (Nat.mul_le_mul_right r.m rounded)
  unfold Count.Rates.bill Count.Rates.waiting
  linarith only [stat,h.front,n,room,Nat.zero_le (r.T * (r.m * s))]

theorem Room.fits (h : Room r s volume) : r.Fits (r.m/3) (s/10) volume where
  time := h.time
  retire := h.retire
  costly := h.costly
  bulky := h.bulky
  enough := by have := h.rows; omega

/-- The two prefix factors are absorbed by the explicit logarithmic
saving at a protected starting interval. -/
theorem prefix_le {L c : ℕ} (low : 20 ≤ L)
    (nf : r.factor ≤ L ^ c) (np : r.prefixBlocks ≤ r.m * L ^ c)
    (cost : r.prefixCost * L ^ (3*c+3) ≤ s) :
    1000 * (r.first r.prefixBlocks * r.prefixCost) ≤ r.m * s := by
  have lp : 1 ≤ L := by omega
  have factor : 1 ≤ L^c := Nat.one_le_pow _ _ (by omega)
  have m := Nat.mul_le_mul_left r.m factor
  have size : r.m + r.prefixBlocks ≤ 2 * r.m * L^c := by linarith only [m,np]
  have power : 2000 * (L^c * L^c) ≤ L^(3*c+3) := by
    have three : 2000 ≤ L^3 := (by decide : 2000 ≤ 20^3).trans (Nat.pow_le_pow_left low _)
    refine (Nat.mul_le_mul_right _ three).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right lp (by omega)
  calc
    _ ≤ 1000 * ((2 * r.m * L^c * L^c) * r.prefixCost) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul size nf))
    _ = r.m * (r.prefixCost * (2000 * (L^c * L^c))) := by ring
    _ ≤ r.m * (r.prefixCost * L^(3*c+3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power)
    _ ≤ _ := Nat.mul_le_mul_left _ cost

end LargeTransversals.Upper.Search.ClockBill

end

section

noncomputable section

/-! # Initial search thresholds -/

namespace LargeTransversals.Upper.Search.ClockBill

open Filter Real

structure Scale (ξ : ℝ) (k c : ℕ) : Prop where
  large : Large ξ k c
  wide : 2000 ≤ logK k
  «prefix» : logK k ^ (3*c+11) ≤ k
  firstRows : (k:ℝ)^(1 - η ξ) ≤ ((k / logK k ^ 28 : ℕ) : ℝ)
  firstSupply : (k:ℝ)^(1 - η ξ / 1000) ≤ ((k / logK k ^ 8 : ℕ) : ℝ)

variable {ξ : ℝ} {k c : ℕ}

theorem eventually_scale (hξ : 0 < ξ) (hs : ξ ≤ 1/1000) (c : ℕ) :
    ∀ᶠ k : ℕ in atTop, Scale ξ k c := by
  have hη : 0 < η ξ := by unfold η; positivity
  have tiny : η ξ ≤ 1 := by unfold η; linarith
  filter_upwards [eventually_large hξ hs c,eventually_ge_atTop (2^2000:ℕ),
    eventually_polylog (3*c+11) 1 (show (0:ℝ) < 1 by norm_num),
    ArmScale.eventually_div hη tiny 28,
    ArmScale.eventually_div (show 0 < η ξ/1000 by positivity) (by linarith) 8] with k large wide pref rows supply
  have log : 2000 ≤ logK k :=
    (Nat.le_log_of_pow_le (by decide) wide).trans (Nat.le_succ _)
  rw [one_mul,rpow_one] at pref
  exact ⟨large,log,by exact_mod_cast pref,rows,supply⟩

namespace Scale

variable (g : Scale ξ k c)
include g

theorem factor {f : ℕ} (h : f ≤ logK k^c) : (f:ℝ) ≤ (k:ℝ)^(η ξ/1000) :=
  (show (f:ℝ) ≤ (logK k:ℝ)^c by exact_mod_cast h).trans
    (g.large.factor.trans (g.large.mono (by unfold margin; linarith only [g.large.eta_pos])))

end Scale
end LargeTransversals.Upper.Search.ClockBill

end

end

section

/-!
# Availability at every step of a reverse trace

A trace can be extended after inspecting the present path and choosing
the direction of the next cut. All older cuts leave the pivot and both
candidate edge sets intact. In a missing slot the new singleton is
outside every previously restored interval, including an interval of
an untagged first pivot.
-/

namespace LargeTransversals.Upper.Clock.Book

variable {I : Type*} {B : Book I} {i : I} {x c b e start : ℕ}
variable {L : List (Move I)} {m : Move I}

theorem Ticket.early (h : B.Ticket i x c b) : B.send x < b :=
  lt_of_lt_of_le (Nat.lt_add_of_pos_right h.positive) h.arrive

theorem Ticket.both (h : B.Ticket i x c b) (active : B.live i = true ∨ x ∉ B.tags i) :
    (∃ a, a < x ∧ B.Choice i x a) ∧ (∃ z, x < z ∧ B.Choice i x z) := by
  obtain ⟨⟨a,ax,ha⟩,⟨z,xz,hz⟩⟩ := choose_both h.ready
  exact ⟨⟨a,ax,Or.inl ⟨active,ha⟩⟩,⟨z,xz,Or.inl ⟨active,hz⟩⟩⟩

theorem singleton (missing : B.live i = false) (tag : x ∈ B.tags i) :
    B.Choice i x x :=
  Or.inr ⟨missing,tag,rfl⟩

theorem Choice.chosen (h : B.Choice i x e) (active : B.live i = true ∨ x ∉ B.tags i) :
    Chosen (B.tags i) B.time x (B.send x) e := by
  rcases h with ⟨_,he⟩ | ⟨miss,hx,_⟩
  · exact he
  · rcases active with h | h
    · simp [miss] at h
    · exact (h hx).elim

theorem Choice.eq (h : B.Choice i x e) (missing : B.live i = false) (tag : x ∈ B.tags i) :
    e = x := by
  rcases h with ⟨h,_⟩ | ⟨_,_,h⟩
  · simp [missing,tag] at h
  · exact h

theorem Choice.mem (h : B.Choice i x e) : e ∈ B.tags i := by
  rcases h with ⟨_,he⟩ | ⟨_,hx,rfl⟩
  · exact (paid he.1).1
  · exact hx

theorem Choice.inRange (h : B.Choice i x e) : InRange (B.tags i) x := by
  rcases h with ⟨_,he⟩ | ⟨_,hx,_⟩
  · exact he.1.inRange
  · exact inRange_of_mem hx

theorem Ticket.spent (h : B.Ticket i x c b) (chi : B.Choice i x e) :
    B.time e + Nat.dist x e ≤ B.send x := by
  rcases chi with ⟨_,he⟩ | ⟨_,hx,rfl⟩
  · exact (paid he.1).2.1
  · simpa only [Nat.dist_self,Nat.add_zero] using h.tagged hx

theorem Ticket.pay (h : B.Ticket i x c b) (chi : B.Choice i x e) :
    B.time e + Nat.dist x e + c ≤ b :=
  (Nat.add_le_add_right (h.spent chi) _).trans h.arrive

theorem Ticket.decrease (h : B.Ticket i x c b) (chi : B.Choice i x e) : B.time e < b :=
  lt_of_le_of_lt ((Nat.le_add_right _ _).trans (h.spent chi)) h.early

/-- Stored facts about any move already performed. -/
structure Used (B : Book I) (b : ℕ) (m : Move I) : Prop where
  choice : B.Choice m.slot m.pivot m.guard
  positive : 0 < m.charge
  last : b ≤ B.time m.guard
  spent : B.time m.guard + m.gap ≤ B.send m.pivot

theorem Used.sent (h : B.Used b m) : B.time m.guard ≤ B.send m.pivot :=
  (Nat.le_add_right _ _).trans h.spent

theorem Trace.used (h : B.Trace start L b) (m : Move I) (hm : m ∈ L) : B.Used b m := by
  induction h with
  | nil => simp at hm
  | @append L b a before pay reg chi ih =>
    rcases List.mem_append.mp hm with old | last
    · have u := ih old
      exact ⟨u.choice,u.positive,(pay.decrease chi).le.trans u.last,u.spent⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨chi,pay.positive,le_rfl,pay.spent chi⟩

/-- The telescoping charge includes the current guard's full remaining
time, all links used and all gap lengths simultaneously. -/
theorem Trace.budget (h : B.Trace start L b) : b + (L.map Move.cost).sum ≤ start := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    have sp : B.time m.guard + m.cost ≤ b := by
      rw [Move.cost,Move.gap,← Nat.add_assoc]
      exact pay.pay chi
    rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    omega

/-- One older move cannot damage any eligible cut at a new recorded source. -/
theorem Used.available (old : B.Used b m) (pay : B.Ticket i x c b)
    (tag : x ∈ B.tags i) : B.Available m i x := by
  have lt := pay.early.trans_le old.last
  have fresh : x ≠ m.pivot := by
    intro eq
    have hh := old.sent
    rw [← eq] at hh
    exact Nat.not_lt_of_ge hh lt
  refine ⟨lt,fresh,?_,?_⟩
  · by_cases hs : i = m.slot
    · subst i
      have time := pay.tagged tag
      rcases old.choice with ⟨_,guard⟩ | ⟨_,_,same⟩
      · have out := no_earlier_inside guard tag (time.trans_lt lt)
        have other : x ≠ m.guard := by
          intro eq
          exact (Nat.not_le_of_gt (time.trans_lt lt)) (le_of_eq (congrArg B.time eq.symm))
        omega
      · omega
    · have pos := inRange_of_mem tag
      have dis := pos.separate pos old.choice.inRange (inRange_of_mem old.choice.mem)
        (B.apart _ _ hs)
      omega
  · intro live e he
    by_cases hs : i = m.slot
    · subst i
      exact (Clock.intact (old.choice.chosen (Or.inl live)) fresh tag (pay.tagged tag) lt he).2
    · have dis := he.inRange.separate (inRange_of_mem (paid he).1) old.choice.inRange
        (inRange_of_mem old.choice.mem) (B.apart _ _ hs)
      omega

/-- The first pivot need not have a tag. All others are strictly outside
the old cuts; their live candidates always have intact edges. -/
theorem Trace.available (h : B.Trace start L b) (pay : B.Ticket i x c b)
    (reg : L ≠ [] → x ∈ B.tags i) (m : Move I) (hm : m ∈ L) : B.Available m i x :=
  (h.used m hm).available pay (reg (List.ne_nil_of_mem hm))

/-- A transmitting pivot and hence its off-circle tree cannot recur. -/
theorem Trace.nodup (h : B.Trace start L b) : (L.map Move.pivot).Nodup := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    rw [List.map_append,List.map_singleton,List.nodup_append_comm,List.singleton_append,
      List.nodup_cons]
    refine ⟨?_,ih⟩
    intro mem
    obtain ⟨n,hn,eq⟩ := List.mem_map.mp mem
    exact (before.available pay reg n hn).fresh eq.symm

/-- Versions useful when the trace has already been built. -/
theorem Trace.pairwise (h : B.Trace start L b) :
    L.Pairwise (fun a m => B.Available a m.slot m.pivot) := by
  induction h with
  | nil => simp
  | @append L b m before pay reg chi ih =>
    rw [List.pairwise_append]
    refine ⟨ih,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    exact before.available pay reg a ha

end LargeTransversals.Upper.Clock.Book

end
