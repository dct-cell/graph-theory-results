module
public import Six.SampleExists
import Mathlib.Tactic.Linarith

/-!
# The six-cycle and the subdivided claw

All quantifiers over graph orders are eventual, with an explicit bound on
independence that is uniform in n for each fixed positive exponent.
-/

@[expose] public section
namespace Six
open Filter SimpleGraph

/-- An induced copy of a forbidden pattern stays induced under embedding. -/
theorem Avoids.pullback {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (h : Avoids G) (e : F ↪g G) : Avoids F :=
  fun H hH => ⟨fun f => (h H hH).false (e.comp f)⟩

theorem Outer.allOrders {ε : ℝ} (p : Outer ε) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      Avoids G ∧ G.indepNum ≤ 2^p.R ∧ (G.indepNum : ℝ) < (n : ℝ)^ε ∧
      (G.cliqueNum : ℝ) < (n : ℝ)^ε := by
  obtain ⟨b,hb,hg⟩ := p.sequence
  obtain ⟨m,hm⟩ := eventually_atTop.mp hg
  let K := 2 ^ p.R
  have hgap : ((3*p.h+2 : ℕ) : ℝ) < ε * p.a / 2 := by
    push_cast
    exact p.exponent
  refine (sample_bracket p.a b 1 (max m (2*(K+1))) p.a_pos hb (by decide)).mono ?_
  rintro n ⟨r,hr,_,hn,t,ht,ht2,hl,hu⟩
  obtain ⟨G,hf,hi,hc⟩ := hm r ((le_max_left ..).trans hr)
  let e := Fin.castLEEmb hn
  let H := G.comap e
  have hsmall : (((K+1)*(r^b)^(3*p.h+2) : ℕ) : ℝ) < (n:ℝ)^ε :=
    sample_power (by omega) hb he hgap ht2 ((le_max_right ..).trans ht) hu hl
  have hrpos : 0 < r := lt_of_lt_of_le (by omega : 0 < 2*(K+1)) ((le_max_right ..).trans hr)
  have hbound : H.indepNum ≤ K := (sample_pullback_indep e G).trans hi
  refine ⟨H,hf.pullback (SimpleGraph.Embedding.comap e G),hbound,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (hbound.trans ((Nat.le_succ K).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos hrpos)))))) hsmall
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (((sample_pullback_clique e G).trans hc.le).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) hsmall

theorem allOrders (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      Avoids G ∧ G.indepNum ≤ K ∧ (G.indepNum : ℝ) < (n : ℝ)^ε ∧
      (G.cliqueNum : ℝ) < (n : ℝ)^ε := by
  obtain ⟨p⟩ := outer_exists he
  exact ⟨2^p.R, p.allOrders he⟩

/-- The main theorem in standard graph notation, with no auxiliary assumptions. -/
theorem main_theorem (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      (∀ ℓ : ℕ, 6 ≤ ℓ → IsEmpty (cycleGraph ℓ ↪g G)) ∧
      IsEmpty (S222 ↪g G) ∧ G.indepNum ≤ K ∧
      (G.cliqueNum : ℝ) < (n : ℝ)^ε := by
  obtain ⟨K,h⟩ := allOrders ε he
  refine ⟨K,h.mono ?_⟩
  rintro n ⟨G,hf,hi,_,hc⟩
  exact ⟨G,fun ℓ hl => hf _ (.hole ℓ hl),hf _ .subdiv,hi,hc⟩

/-- The fixed forbidden graph is the six-cycle. -/
theorem six_cycle (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
      IsEmpty (cycleGraph 6 ↪g G) ∧
      (G.indepNum : ℝ) < (n : ℝ)^ε ∧ (G.cliqueNum : ℝ) < (n : ℝ)^ε := by
  obtain ⟨_,h⟩ := allOrders ε he
  refine h.mono ?_
  rintro n ⟨G,hf,_,hi,hc⟩
  exact ⟨G,hf _ (.hole 6 le_rfl),hi,hc⟩

/-- Exact negation of the eventual power bound for the single graph C₆. -/
theorem not_eh_C6 :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
        (¬ ∃ f : Fin 6 ↪ Fin n, cycleGraph 6 = G.comap f) →
        (G.indepNum : ℝ) ≥ (n : ℝ)^c ∨ (G.cliqueNum : ℝ) ≥ (n : ℝ)^c := by
  rintro ⟨c,hc,h⟩
  obtain ⟨n,hn,G,hf,hi,hk⟩ := (h.and (six_cycle c hc)).exists
  have no : ¬ ∃ f : Fin 6 ↪ Fin n, cycleGraph 6 = G.comap f := by
    rintro ⟨f,hf'⟩
    apply hf.false
    rw [hf']
    exact SimpleGraph.Embedding.comap f G
  exact (hn G no).elim (not_le.mpr hi) (not_le.mpr hk)

end Six
