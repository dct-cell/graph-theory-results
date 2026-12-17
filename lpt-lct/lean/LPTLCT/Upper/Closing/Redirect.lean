module

public import LPTLCT.Upper.Closing.Exit

@[expose] public section

noncomputable section

/-!
# Redirecting the donor's touched lines

Select one short arc on the opened donor cycle, retaining a fixed
fraction of the admissible first contacts. These stems form the linkage
for the separation theorem. Its prescribed ends are exactly the new
exits of the redirected fan. The resulting shield has the whole donor
region and ear as its wall.
-/

namespace LargeTransversals.Upper.Cube

open Finset SimpleGraph Physical Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D P : Finset V} {m s L b T : ℕ}
    {R : Field G F D m s L} {A : LineFamily R b T} {C : Class A}
    {o : V}

theorem Redirect.from_turns (d : Donor C) (clean : CleanEar d)
    (hp : Avoids d P) (t : Track G P 0) (c : G.Walk o o) (cy : c.IsCycle)
    (sub : c.support.toFinset ⊆ d.H) (wide : 10000 ≤ c.length)
    (U : Finset V) (pick : ∀ y ∈ U, ∃ l : First d t c y, ∃ r : Turn l,
      c.length ≤ 2*l.index ∧ c.length ≤ 2*(t.p.length-l.index) ∧
        r.ray.verts.card ≤ T) :
    ∃ f : Fan R d.i T, Nonempty (Shield R C.rows d.i f.ends
      (CubeSeparate.limit (Fintype.card V) f.ends.card c.length)) ∧
      f.ends.card ≤ U.card ∧ U.card ≤ 1000 * f.ends.card := by
  choose l r valid using fun y : U => pick y.val y.property
  obtain ⟨q, e, lo, hi, inj, many, order, fits, width, located⟩ := Redirect.select l cy
  have ne {i j : Fin q} (neq : i ≠ j) : (e i).val ≠ (e j).val :=
    fun eq => neq (inj (Subtype.ext eq))
  let stems : Linkage G c.support.toFinset P q :=
    ⟨fun i => (l (e i)).stem, fun i j h => (l (e i)).apart (l (e j)) (ne h)⟩
  let a : CubeSeparate.Input t c q := {
    cycle := cy
    miss := hp.clear.symm.mono_left sub
    links := stems
    lo := lo
    hi := hi
    ordered := order
    inRange := fits
    pieceWidth := width
    locate := located
    rootPos := fun i => (l (e i)).index
    last := fun i => (r (e i)).last
    root_eq := fun i => (l (e i)).contact
    left := fun i => (valid (e i)).1
    right := fun i => (valid (e i)).2.1
    spaced := fun i j h => (l (e i)).spacing (l (e j)) hp cy sub (ne h)
    bounds := fun i => ⟨(r (e i)).after, (r (e i)).valid, (r (e i)).small⟩
  }
  have inside : a.links.verts ⊆ (R.row d.i).C := by
    intro v hv
    obtain ⟨j, hj⟩ := Linkage.mem_verts.mp hv
    exact (l (e j)).inside hj
  obtain ⟨f, ends, size⟩ := Redirect.fan_of_links (R := R) (i := d.i)
    (fun j => t.p.getVert (a.last j)) (fun j => (r (e j)).ray)
    (fun j => (r (e j)).terminal) (fun j => (r (e j)).via)
    (fun i j h => (r (e i)).disjoint (r (e j)) hp cy sub (ne h))
    (fun j => (valid (e j)).2.2)
  refine ⟨f, Redirect.shield_of_input clean hp sub wide a inside f ends size, ?_, ?_⟩
  · rw [size]
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective e inj
  · rwa [size]

/-- The number of original lines lost in redirection is controlled by the
volume of the donor row. Only its return row can be exceptional. -/
theorem redirect (d : Donor C) (clean : CleanEar d) (hp : Avoids d P)
    (t : Track G P 0) (c : G.Walk o o) (cy : c.IsCycle)
    (sub : c.support.toFinset ⊆ d.H) (inside : d.ear.I ⊆ c.support.toFinset)
    (wide : 10000 ≤ c.length) :
    ∃ f : Fan R d.i T, Nonempty (Shield R C.rows d.i f.ends
      (CubeSeparate.limit (Fintype.card V) f.ends.card c.length)) ∧
      f.ends.card ≤ (touched d P).card ∧
      (touched d P).card ≤ 2000*f.ends.card + 2 +
        (R.row d.i).C.card / (c.length/100) + (R.row d.i).C.card / T := by
  obtain ⟨U, smaller, pick, loss⟩ := turn_count d hp t c cy sub inside wide
  obtain ⟨f, shield, kept, many⟩ :=
    Redirect.from_turns d clean hp t c cy sub wide U pick
  exact ⟨f, shield, kept.trans (card_le_card smaller), by omega⟩

end LargeTransversals.Upper.Cube

end
