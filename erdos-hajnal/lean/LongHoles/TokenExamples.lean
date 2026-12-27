module

public import LongHoles.Tokens
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# Three tokens on a cycle

Three tokens can be permuted cyclically on every cycle of length at least seven. On the cycle of
length six no token can move at all.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

variable {V : Type*} {H : SimpleGraph V}

theorem apart_mk {u v w : V} (huv : u ≠ v ∧ ¬ H.Adj u v) (huw : u ≠ w ∧ ¬ H.Adj u w)
    (hvw : v ≠ w ∧ ¬ H.Adj v w) : Apart H ![u, v, w] := by
  have s : ∀ {a b : V}, (a ≠ b ∧ ¬ H.Adj a b) → b ≠ a ∧ ¬ H.Adj b a :=
    fun h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | exact huv | exact huw | exact hvw | exact s huv |
      exact s huw | exact s hvw

theorem move_first {u u' v w : V} (h : H.Adj u u') (ha : Apart H ![u', v, w]) :
    Move H ![u, v, w] ![u', v, w] := by
  refine ⟨ha, 0, h, fun j hj => ?_⟩
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

theorem move_second {u v v' w : V} (h : H.Adj v v') (ha : Apart H ![u, v', w]) :
    Move H ![u, v, w] ![u, v', w] := by
  refine ⟨ha, 1, h, fun j hj => ?_⟩
  fin_cases j
  · rfl
  · exact absurd rfl hj
  · rfl

theorem move_third {u v w w' : V} (h : H.Adj w w') (ha : Apart H ![u, v, w']) :
    Move H ![u, v, w] ![u, v, w'] := by
  refine ⟨ha, 2, h, fun j hj => ?_⟩
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

/-- Adjacency on a cycle in terms of representatives. -/
theorem cycle_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) : (cycleGraph n).Adj u v ↔
    u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) ∨
      (v.val = 0 ∧ u.val + 1 = n) := by
  have hu := u.isLt
  have hv := v.isLt
  have key : ∀ x y : Fin n, (x - y).val = if y.val ≤ x.val then x.val - y.val
      else n + x.val - y.val := by
    intro x y
    have hx := x.isLt
    have hy := y.isLt
    rw [Fin.sub_def]
    change (n - y.val + x.val) % n = _
    split_ifs with h
    · rw [show n - y.val + x.val = x.val - y.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', key, key]
  split_ifs <;> omega

/-- Three tokens can be permuted cyclically on every cycle of length at least seven. -/
theorem cycle_tokensRotate {n : ℕ} (hn : 7 ≤ n) : TokensRotate (cycleGraph n) := by
  have ne : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a ≠ b → a + 1 ≠ b → b + 1 ≠ a →
      ¬ (a = 0 ∧ b + 1 = n) → ¬ (b = 0 ∧ a + 1 = n) →
      (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ ∧ ¬ (cycleGraph n).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb h1 h2 h3 h4 h5
    refine ⟨fun h => h1 (congrArg Fin.val h), ?_⟩
    rw [cycle_adj_iff (by omega)]
    rintro (h | h | h | h)
    · exact h2 h
    · exact h3 h
    · exact h4 h
    · exact h5 h
  have adj : ∀ (a : ℕ) (ha : a < n) (hb : a + 1 < n),
      (cycleGraph n).Adj ⟨a, ha⟩ ⟨a + 1, hb⟩ := by
    intro a ha hb
    rw [cycle_adj_iff (by omega)]
    exact Or.inl rfl
  have ap : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n), a + 2 ≤ b → b + 2 ≤ c →
      c + 2 ≤ a + n → Apart (cycleGraph n) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact apart_mk (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
  have m1 : ∀ (a b c : ℕ) (ha : a + 1 < n) (hb : b < n) (hc : c < n), a + 3 ≤ b → b + 2 ≤ c →
      c + 1 ≤ a + n → Move (cycleGraph n) ![⟨a, by omega⟩, ⟨b, hb⟩, ⟨c, hc⟩]
        ![⟨a + 1, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact move_first (adj a _ ha) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have m2 : ∀ (a b c : ℕ) (ha : a < n) (hb : b + 1 < n) (hc : c < n), a + 1 ≤ b → b + 3 ≤ c →
      c + 2 ≤ a + n → Move (cycleGraph n) ![⟨a, ha⟩, ⟨b, by omega⟩, ⟨c, hc⟩]
        ![⟨a, ha⟩, ⟨b + 1, hb⟩, ⟨c, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact move_second (adj b _ hb) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have m3 : ∀ (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c + 1 < n), a + 2 ≤ b → b + 1 ≤ c →
      c + 3 ≤ a + n → Move (cycleGraph n) ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, by omega⟩]
        ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c + 1, hc⟩] := by
    intro a b c ha hb hc h1 h2 h3
    exact move_third (adj c _ hc) (ap _ _ _ _ _ _ (by omega) (by omega) (by omega))
  have run : ∀ c (hc : c < n), 6 ≤ c → Relation.ReflTransGen (Move (cycleGraph n))
      ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩]
      ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨c, hc⟩] := by
    intro c
    induction c with
    | zero => intro _ h; omega
    | succ c ih =>
      intro hc h
      rcases Nat.lt_or_ge c 6 with h' | h'
      · obtain rfl : c = 5 := by omega
        exact .refl
      · exact (ih (by omega) h').tail (m3 2 4 c _ _ hc (by omega) (by omega) (by omega))
  refine ⟨![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩],
    ap 0 2 4 _ _ _ (by omega) (by omega) (by omega), ?_⟩
  have fin : (fun i : Fin 3 => (![⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] :
      Fin 3 → Fin n) (i + 1)) = ![⟨2, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [fin]
  refine .head (m3 0 2 4 _ _ (by omega) (by omega) (by omega) (by omega)) ?_
  refine .head (m2 0 2 5 _ (by omega) _ (by omega) (by omega) (by omega)) ?_
  refine .head (m1 0 3 5 (by omega) _ _ (by omega) (by omega) (by omega)) ?_
  refine .head (m3 1 3 5 _ _ (by omega) (by omega) (by omega) (by omega)) ?_
  refine .head (m2 1 3 6 _ (by omega) _ (by omega) (by omega) (by omega)) ?_
  refine .head (m1 1 4 6 (by omega) _ _ (by omega) (by omega) (by omega)) ?_
  refine (run (n - 1) (by omega) (by omega)).tail ?_
  refine move_third ?_ ?_
  · rw [cycle_adj_iff (by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, by change n - 1 + 1 = n; omega⟩))
  · exact apart_mk (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (ne _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Adjacency on the cycle of length six as a Boolean function. -/
def near (x y : Fin 6) : Bool := (x - y).val == 1 || (y - x).val == 1

theorem near_iff (x y : Fin 6) : (cycleGraph 6).Adj x y ↔ near x y = true := by
  rw [cycleGraph_adj', near, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]

/-- On the cycle of length six no token can move, so three tokens cannot be permuted. -/
theorem not_tokensRotate_six : ¬ TokensRotate (cycleGraph 6) := by
  rintro ⟨t, ht, hr⟩
  have key : ∀ x x' y z : Fin 6, (x ≠ y ∧ ¬ (cycleGraph 6).Adj x y) →
      (x ≠ z ∧ ¬ (cycleGraph 6).Adj x z) → (y ≠ z ∧ ¬ (cycleGraph 6).Adj y z) →
      (cycleGraph 6).Adj x x' → (x' ≠ y ∧ ¬ (cycleGraph 6).Adj x' y) →
      ¬ (x' ≠ z ∧ ¬ (cycleGraph 6).Adj x' z) := by
    have table : ∀ x x' y z : Fin 6, ((x != y && !near x y) && (x != z && !near x z) &&
        (y != z && !near y z) && near x x' && (x' != y && !near x' y) &&
        (x' != z && !near x' z)) = false := by decide
    intro x x' y z h1 h2 h3 h4 h5 h6
    have h := table x x' y z
    simp only [near_iff] at h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6] at h
  have fix : ∀ u, Relation.ReflTransGen (Move (cycleGraph 6)) t u → u = t := by
    intro u hu
    induction hu with
    | refl => rfl
    | tail _ hm ih =>
      exfalso
      subst ih
      obtain ⟨hu', i, hi, hj⟩ := hm
      have k1 : i + 1 ≠ i := by fin_cases i <;> decide
      have k2 : i + 2 ≠ i := by fin_cases i <;> decide
      have k3 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
      have a1 := hu' _ _ k1.symm
      have a2 := hu' _ _ k2.symm
      rw [hj _ k1] at a1
      rw [hj _ k2] at a2
      exact key _ _ _ _ (ht _ _ k1.symm) (ht _ _ k2.symm) (ht _ _ k3) hi a1 a2
  have h := congrFun (fix _ hr) 0
  exact (ht 1 0 (by decide)).1 h

end LongHoles
