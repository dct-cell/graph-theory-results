module

public import LPTLCT.Upper.Quantitative.Scale
public import LPTLCT.Upper.Rail.Theorems

@[expose] public section

/-!
# The initial intervals for the polylogarithmic bound

The scale grows with the allowed number of rounds. The original integer
bounds still fit as soon as the order times sixty powers of the
logarithm is below the cube of the transversal number. We use the
finite three-contact estimate at that very same logarithmic scale.
-/

namespace LargeTransversals.Upper.Poly
open Filter ArmNumbers Search SimpleGraph Finset

namespace Seed

variable {k n L scale l : ℕ}

/-- The depth budget allows the scale to grow with the binary logarithm. -/
theorem scale_room (large : 1000000 ≤ logK k) :
    40 * Schedule.scale (rounds k) ≤ logK k := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = (2*40*10000) * rounds k + (2*40*10000) := by unfold Schedule.scale; ring
    _ ≤ logK k + logK k := Nat.add_le_add
      ((Nat.mul_le_mul_right _ (by decide : 2*40*10000 ≤ 10^14)).trans
        (Nat.mul_div_le _ _)) ((by decide : 2*40*10000 ≤ 1000000).trans large)
    _ = _ := (two_mul _).symm

/-- The order hypothesis leaves more than sixty powers of the logarithm. -/
theorem order (hk : 1 < k) (large : 1000000 ≤ logK k)
    (size : (n : ℝ) ≤ (k : ℝ)^(3 - slack k)) :
    n * (logK k)^60 < k^3 := by
  have big : (1 : ℝ) < k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := zero_lt_one.trans big
  have dl : (1 : ℝ) < logK k := by exact_mod_cast (show 1 < logK k by omega)
  have pow : (k : ℝ)^(slack k) = (logK k : ℝ)^((10:ℝ)^8 * D) := by
    rw [Real.rpow_def_of_pos kp,Real.rpow_def_of_pos (zero_lt_one.trans dl),slack]
    congr 1
    rw [mul_div_cancel₀ _ (Real.log_pos big).ne',mul_comm]
  have margin : (logK k : ℝ)^60 < (k : ℝ)^(slack k) := by
    rw [pow,← Real.rpow_natCast]
    have high : 60 < 10^8 * D :=
      (by decide : 60 < 10^8 * 10^6).trans_le (Nat.mul_le_mul_left _ D_ge)
    exact Real.rpow_lt_rpow_of_exponent_lt dl (by exact_mod_cast high)
  have bound : (n : ℝ) * (logK k : ℝ)^60 < (k : ℝ)^3 := by
    calc
      _ ≤ (k : ℝ)^(3 - slack k) * (logK k : ℝ)^60 :=
        mul_le_mul_of_nonneg_right size (by positivity)
      _ < (k : ℝ)^(3 - slack k) * (k : ℝ)^(slack k) :=
        mul_lt_mul_of_pos_left margin (Real.rpow_pos_of_pos kp _)
      _ = _ := by rw [← Real.rpow_add kp,sub_add_cancel]; norm_num
  exact_mod_cast bound

/-- All finite inequalities are uniform in the order of the ambient graph. -/
theorem eventually_enough :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (k:ℝ)^(3 - slack k) →
      Enough k n (logK k) (Schedule.scale (rounds k)) := by
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_logK_ge 1000000,
    eventually_logK_pow 60] with k hk large room n size
  exact ⟨large,(by decide : 8 ≤ 10000).trans (Schedule.large_scale _),scale_room large,
    room,Nat.lt_pow_succ_log_self (by decide) k,order hk large size⟩

private theorem rail_loss (large : 1000000 ≤ L) :
    4 * L^31 * (10^7 * (3*L+2)^5) ≤ L^60 := by
  have pos : 0 < L := by omega
  have fixed : 4*10^7 ≤ L^2 := (by decide : 4*10^7 ≤ 1000000^2).trans
    (Nat.pow_le_pow_left large _)
  have side : 3*L+2 ≤ L^2 := by
    have h := Nat.mul_le_mul_right L large
    rw [sq]
    omega
  calc
    _ = L^31 * (4*10^7) * (3*L+2)^5 := by ring
    _ ≤ L^31 * L^2 * (L^2)^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ fixed) (Nat.pow_le_pow_left side 5)
    _ = L^(31+2+2*5) := by rw [pow_add,pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right pos (by decide)

/-- The finite detour exceeds the marked circumference cap. -/
theorem long (e : Enough k n L scale) (kn : k ≤ n)
    (gain : (k/L^14)*(k/L^15) ≤ 10^7 * (3*L+2)^5 * l) :
    2 ≤ l ∧ 4*n < k*l := by
  have large : 4*n < k*l := by
    by_contra! small
    apply e.order.not_ge
    calc
      k^3 = k * (k*k) := by ring
      _ ≤ k * ((L^15 * (k/L^14)) * (L^16 * (k/L^15))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (e.factor (m := 14) (by decide)) (e.factor (m := 15) (by decide)))
      _ = k * L^31 * ((k/L^14)*(k/L^15)) := by ring
      _ ≤ k * L^31 * (10^7 * (3*L+2)^5 * l) := Nat.mul_le_mul_left _ gain
      _ = (k*l) * (L^31 * (10^7 * (3*L+2)^5)) := by ring
      _ ≤ (4*n) * (L^31 * (10^7 * (3*L+2)^5)) := Nat.mul_le_mul_right _ small
      _ = n * (4*L^31 * (10^7 * (3*L+2)^5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (rail_loss e.many)
  refine ⟨?_,large⟩
  by_contra! small
  have := Nat.mul_le_mul_left k (show l ≤ 1 by omega)
  omega

variable {V : Type} [DecidableEq V] [Fintype V]
  {G : SimpleGraph V} {F : Set (Finset V)} {X P : Finset V}

/-- A bundle of expensive paths yields a cycle longer than permitted
in the missed block. The detour estimate uses exactly the ambient k. -/
theorem exclude (e : Enough (τ F) (Fintype.card V) (logK (τ F)) scale)
    (int : Intersecting F) (minX : Pairs.Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A 0)
    {x : V} {d : G.Walk x x} (hd : d.IsCycle)
    (marked : Marked G d.support.toFinset X (τ F/5000))
    (fp : P ∈ F) (miss : Disjoint d.support.toFinset P)
    {s : ForestFlow.Fan G d.support.toFinset P (τ F / logK (τ F)^14)}
    (B : ForestFlow.Bundle s (τ F / logK (τ F)^15)) : False := by
  let t := τ F / logK (τ F)^15
  have count : Fintype.card (Fin t) ≤ (τ F)^3 := by
    rw [Fintype.card_fin]
    exact (Nat.div_le_self _ _).trans (Nat.le_self_pow (by decide) _)
  have base := cycle_open hd
  obtain ⟨r,simple,allowed,gain⟩ := PolyRail.three_contacts.at_cube
    hd.isPath_tail count (B.detours d.tail base)
  rw [Fintype.card_fin] at gain
  obtain ⟨two,improve⟩ := long e (τ_le_univ int.empty_notMem) gain
  have edge := d.adj_snd hd.not_nil
  let q := r.append edge.toWalk
  have cyc : q.IsCycle := by
    apply close_cycle simple edge.isPath_toWalk (.inl two)
    intro z _ hz
    have hz' : z = x ∨ z = d.snd := by simpa using hz
    exact hz'.symm
  have ds := List.mem_toFinset.mpr d.tail.start_mem_support
  have dx := List.mem_toFinset.mpr d.tail.end_mem_support
  have both : ({x,d.snd} : Finset V) ⊆ d.support.toFinset := by
    rw [← base]
    exact insert_subset dx (singleton_subset_iff.mpr ds)
  have sub : edge.toWalk.support.toFinset ⊆ d.support.toFinset := by simpa using both
  have clear : Disjoint P q.support.toFinset := by
    have dr := (B.allowed_clear d.tail base miss).mono_left allowed
    rw [show q.support.toFinset = _ from vertices_append r edge.toWalk]
    exact (disjoint_union_left.mpr ⟨dr,miss.mono_left sub⟩).symm
  have common : 2 ≤ (d.support.toFinset ∩ q.support.toFinset).card := by
    have inQ : ({x,d.snd} : Finset V) ⊆ q.support.toFinset := by
      rw [show q.support.toFinset = _ from vertices_append r edge.toWalk]
      exact insert_subset (mem_union_left _ (List.mem_toFinset.mpr r.end_mem_support))
        (singleton_subset_iff.mpr (mem_union_left _ (List.mem_toFinset.mpr r.start_mem_support)))
    exact (card_pair edge.ne).symm.trans_le (card_le_card (subset_inter both inQ))
  have cap := (TwoOn.of_cycle hd).marked_extension fp miss.symm marked int minX deficit
    (fun A _ => (card_le_univ A).trans (Nat.le_succ _)) e.k_r e.small_volume
    cyc clear common (Nat.zero_le _)
  have le : r.length ≤ q.length := by rw [show q.length = _ from Walk.length_append _ _]; omega
  exact improve.not_ge ((Nat.mul_le_mul_left _ le).trans cap)

/-- The low-cost links at the integer parameters of the initial construction. -/
theorem low_cost_links (e : Enough (τ F) (Fintype.card V) (logK (τ F)) scale)
    (int : Intersecting F) (minX : Pairs.Minimum 1 (τ F) F X)
    (deficit : ∀ A ∈ F, Deficit G A 0)
    (x : V) (d : G.Walk x x) (hd : d.IsCycle)
    (marked : Marked G d.support.toFinset X (τ F/5000))
    (P : Finset V) (fp : P ∈ F) (miss : Disjoint d.support.toFinset P) :
    ∃ L : Linkage G d.support.toFinset P (τ F / logK (τ F)^14),
      ∀ i, h F ∅ (L.link i).verts ≤ τ F / logK (τ F)^12 := by
  have conn : ∀ A ∈ F, ConnectedOn G A := fun _ h => (deficit _ h).connectedOn
  obtain ⟨M⟩ := marked.member_links int conn minX fp
  obtain ⟨L,⟨W⟩⟩ := priced_linkage (M.marked.weaken e.half).linkage
  rcases ForestFlow.expensive_or_cheap F W (e.supply (m := 14) (by decide)) e.budget with
    cheap | ⟨s,heavy⟩
  · exact cheap
  obtain ⟨B⟩ := heavy.bundle int conn fp (e.supply (m := 15) (by decide)) e.narrow e.p_volume
  exact (exclude e int minX deficit hd marked fp miss B).elim

end Seed

/-- The variable-scale reduction. Only the exclusion of the initial arms
is supplied by the iteration. The rail bound is used in finite form. -/
theorem no_small (no : NoArms.{0}) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)), τ F = k → Intersecting F →
      (∀ A ∈ F, Deficit G A 0) → (Fintype.card V : ℝ) ≤ (k:ℝ)^(3-slack k) → False := by
  filter_upwards [no,Seed.eventually_enough] with k search enough
  intro V _ _ G F eq int defi order
  subst k
  obtain ⟨X,minX⟩ := τ_minimum int.empty_notMem
  have e := enough _ order
  obtain ⟨z⟩ := arms_of_links e.fits int defi minX.1 (Seed.low_cost_links e int minX defi)
  have len := z.length_upper (ℓ := Fintype.card V) e.fits int minX defi
    (fun A _ => (card_le_univ A).trans (Nat.le_succ _)) e.k_r e.small_volume
  exact search G F X _ rfl order int defi minX e.fits (standard _ _) z
    (len.trans (Nat.mul_le_mul_right _ (by decide)))

end LargeTransversals.Upper.Poly
