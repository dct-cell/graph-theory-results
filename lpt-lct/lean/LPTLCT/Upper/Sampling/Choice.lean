module

public import LPTLCT.Upper.Sampling.Tickets
public import LPTLCT.Upper.Parallel.Columns
public import LPTLCT.Upper.Parallel.Renew

@[expose] public section

noncomputable section

/-! # The common reservation and the next panels

All banks are fixed before choosing the new panels. Charging the union
of the samples of all the tickets is what makes the subsequent choices
and the geometrical deletions independent of this cost estimate.
-/

namespace LargeTransversals.Upper.Poly

open Finset SimpleGraph Search Filter

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k j M Δ : ℕ} {u : Generation z (slack k) k M j}
    {B : Bucket u.rows Δ (Cube.width (slack k) k)}

def Assembler (k : ℕ) : Prop :=
  ∀ (U : Finset ℕ) (rank loJ hiJ : ℕ → ℕ),
    ParentOrder k U rank loJ hiJ → Nonempty (Book k U rank loJ hiJ)

theorem eventually_assembler : ∀ᶠ k : ℕ in atTop, Assembler k := deterministic

namespace Selection

/-- All lists may be sampled first. A ticket at a gate chooses its
own list and its own anchor, but the old panel is shared. -/
theorem from_banks (raw : Cube.Raw z B) (digits : 10 ≤ logK k)
    (space : raw.raw.card ≤ k^3) (length : z.t.p.length ≤ k^3)
    (book : u.Ledger) (f : Fin u.m → ℝ)
    (seq : Index k → Index k → Slate u.m)
    (ok : ∀ w s, Slate.Ok book (u.atlas w) u.pos raw.raw raw.parents z.t.p.length f (seq w s))
    (banks : ∀ w, Bank (u.atlas w) u.positions raw.raw z.t.p.length
      (Slate.locations u.pos raw.parents) (fun y s => (seq w s).draw book z.t.p.length y))
    (pay : let S : Index k × Index k → Finset (Fin u.m) :=
          fun p => (seq p.1 p.2).sample
        let U := univ.biUnion S
        (U.card : ℝ)*k ≤ raw.raw.card*(k:ℝ)^(0.8*η (slack k)) ∧
        (∑ i ∈ U, u.charge i)*u.m*k ≤
          (∑ i, u.charge i)*raw.raw.card*(k:ℝ)^(0.8*η (slack k))) :
    Nonempty (Selection u raw) := by
  let d := fun w y s => (seq w s).draw book z.t.p.length y
  have bounds : Bank.Bounds u.atlas raw.raw z.t.p.length d :=
    Bank.bounds_all u.old_reliable banks
  obtain ⟨π,t,fits⟩ := Ticket.renew digits length space bounds
  let S := fun e : Index k × Index k => (seq e.1 e.2).sample
  let supply := fun w y => (seq (π w) (t w y)).supply y
  let anchor := fun w y => (seq (π w) (t w y)).anchor y
  let A : Atlas k (j+1) := fun w =>
    newPanel (u.atlas (π w)) book z.t.p.length (supply w) (anchor w)
  have regular : Atlas.Regular A raw.raw z.t.p.length :=
    fits A (fun w y _ => newPanel_chain _ _ _ _ _ _)
  refine ⟨⟨univ.biUnion S,book,π,supply,anchor,?_,?_,?_,?_,?_,regular,pay.1,pay.2⟩⟩
  · exact fun w y hy => (ok (π w) (t w y)).source y hy
  · intro w y hy
    have sub : (seq (π w) (t w y)).sample ⊆ univ.biUnion S :=
      subset_biUnion_of_mem S (mem_univ (π w,t w y))
    exact ((ok (π w) (t w y)).chosen y hy).trans (image_subset_image sub)
  · exact fun w y hy => (ok (π w) (t w y)).card y hy
  · exact fun w y hy => (ok (π w) (t w y)).same y hy
  · exact fun w y hy => (ok (π w) (t w y)).good y hy

theorem build (c : Cube.First.Context z (slack k) k M)
    (reg : Regular k) (s : Cube.Sampling.Scale (slack k) k)
    (digits : 10 ≤ logK k) (booklet : Assembler k)
    (depth : j ≤ logK k) (raw : Cube.Raw z B)
    (mass : (u.m:ℝ)*(k:ℝ)^(1-η (slack k)/4) ≤ (Δ:ℝ)*B.gates.card)
    (degree : ∀ y ∈ B.gates, (B.parents y).card = Δ) :
    Nonempty (Selection u raw) := by
  have length := Generation.track_length z c
  have space : raw.raw.card ≤ k^3 :=
    raw.upper.trans ((card_le_card B.sub).trans ((card_le_univ _).trans c.global.cube_order))
  have hm : 0 < u.m :=
    Nat.cast_pos.mp ((Real.rpow_pos_of_pos c.thresholds.ret.positive _).trans_le u.level.mlo)
  have ord := u.order length
  obtain ⟨book⟩ := booklet u.positions u.fr.rank u.lo u.hi ord
  obtain ⟨f,hf,pay⟩ := Spread.aggregate reg digits hm raw.raw u.charge
    (Cube.Sampling.areaCharge_nonneg _ _ _ _)
  have data (w : Index k) := raw.samplingData c.global u.level mass degree
    ((u.atlas w).group ∘ u.pos) (u.few_at w)
  choose seq ok banks using fun w => Slate.produce (u.atlas w) u.pos book reg s ord
    (data w) depth digits u.band_high space length f hf
  exact from_banks raw digits space length book f seq ok banks
    (pay (fun p => (seq p.1 p.2).sample) (fun p => (ok p.1 p.2).cost))

end Selection

end LargeTransversals.Upper.Poly

end
