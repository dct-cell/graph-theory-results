module

public import Six.GeometryIntervalsGuard

/-! A four-clique cannot have all two-element neighbourhood traces. -/

@[expose] public section
namespace Six.Intervals

open SimpleGraph Finset

variable {Ω V : Type} {G : SimpleGraph V} {D : PrismLabels Ω V}
  {X : Finset V} {s : PrismTag Ω} {c : V → Bool} {u v p q : V}

/-- The two positive and two negative positions are distinct. -/
def MissingPair (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ p ∈ X, ∃ q ∈ X, ∃ u ∈ X, ∃ v ∈ X, p ≠ q ∧ u ≠ v ∧
    p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧
    ∀ y, G.Adj p y → G.Adj q y → ¬G.Adj u y → ¬G.Adj v y → False

private theorem missing_pair_of_order (r : CornerRules G D)
    (hs : Split D X s c) (hX : G.IsClique X)
    (hp : p ∈ X) (hq : q ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hpq : p ≠ q) (huv : c u ≠ c v)
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (hle : D.tag p q = D.tag p v ∨ tagLT (D.tag p q) (D.tag p v)) :
    MissingPair G X := by
  refine ⟨p,hp,q,hq,u,hu,v,hv,hpq,fun e => huv (congrArg c e),hpu,hpv,hqu,hqv,?_⟩
  intro y hpy hqy huy hvy
  have hg := guard_of_cross r hs hX hu hv huv huy hvy
  have h := hg p hp hpy q hq hpq
  have lt : tagLT (D.tag p y) (D.tag p q) := by
    rcases trichotomy r (hX hp hq hpq) hpy hqy with hh|hh|hh
    · exact (h.1 hh.1.symm).elim
    · exact (h.2 hh.2).elim
    · exact hh.2
  have lt' : tagLT (D.tag p y) (D.tag p v) := by
    rcases hle with e|e
    · exact e ▸ lt
    · exact lt_trans lt e
  exact hvy (r.nested hpy (hX hp hv hpv) lt').symm

private theorem missing_pair_three (r : CornerRules G D)
    (hs : Split D X s c) (hX : G.IsClique X)
    (hp : p ∈ X) (hq : q ∈ X) (hu : u ∈ X) (hv : v ∈ X)
    (hpq : p ≠ q) (huv : c u ≠ c v)
    (hpv : p ≠ v) (hqv : q ≠ v)
    (hpc : c p = c v) (hqc : c q = c v) :
    MissingPair G X := by
  have hpu : p ≠ u := fun e => huv ((congrArg c e).symm.trans hpc)
  have hqu : q ≠ u := fun e => huv ((congrArg c e).symm.trans hqc)
  rcases trichotomy r (hX hp hq hpq) (hX hp hv hpv) (hX hq hv hqv) with h|h|h
  · exact missing_pair_of_order r hs hX hp hq hu hv hpq huv hpu hpv hqu hqv (.inl h.1)
  · exact missing_pair_of_order r hs hX hq hp hu hv hpq.symm huv hqu hqv hpu hpv
      (.inl ((r.symm q p).trans h.1))
  · exact missing_pair_of_order r hs hX hv hp hu hq hpv.symm
      (fun e => huv (e.trans hqc)) (fun e => huv (congrArg c e.symm))
      hqv.symm hpu hpq (.inl ((r.symm v p).trans (h.1.trans (r.symm q v))))

theorem missing_pair (r : CornerRules G D) (hX : G.IsClique X) (hc : 4 ≤ X.card) :
    MissingPair G X := by
  classical
  obtain ⟨s,c,hs⟩ := split r hX (by omega)
  obtain ⟨u,hu,hcu⟩ := hs.both true
  obtain ⟨v,hv,hcv⟩ := hs.both false
  have huv : c u ≠ c v := by simp [hcu,hcv]
  have hvu : v ≠ u := fun e => huv (congrArg c e.symm)
  have hv' := mem_erase.mpr ⟨hvu,hv⟩
  have hc' : 1 < ((X.erase u).erase v).card := by
    rw [card_erase_of_mem hv',card_erase_of_mem hu]
    omega
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp hc'
  obtain ⟨hpv,hp'⟩ := mem_erase.mp hp
  obtain ⟨hpu,hpX⟩ := mem_erase.mp hp'
  obtain ⟨hqv,hq'⟩ := mem_erase.mp hq
  obtain ⟨hqu,hqX⟩ := mem_erase.mp hq'
  by_cases he : c p = c q
  · cases hpc : c p
    · exact missing_pair_three r hs hX hpX hqX hu hv hpq huv hpv hqv
        (hpc.trans hcv.symm) (he.symm.trans (hpc.trans hcv.symm))
    · exact missing_pair_three r hs hX hpX hqX hv hu hpq (Ne.symm huv) hpu hqu
        (hpc.trans hcu.symm) (he.symm.trans (hpc.trans hcu.symm))
  · apply missing_pair_of_order r hs hX hpX hqX hu hv hpq huv hpu hpv hqu hqv
    rw [hs.diff hpX hqX he]
    by_cases h : c p = c v
    · exact .inr (hs.same hpX hv hpv h)
    · exact .inl (hs.diff hpX hv h).symm

end Six.Intervals
