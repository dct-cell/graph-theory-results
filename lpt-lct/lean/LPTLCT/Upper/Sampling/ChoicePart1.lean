module

public import LPTLCT.Upper.Sampling.MenuPart1
public import LPTLCT.Upper.Sampling.Slate
public import LPTLCT.Upper.Parallel.ReturnPart1

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j Δ : ℕ}

namespace Generation

variable (u : Generation z ξ k M j)

def positions := univ.image u.pos

abbrev lo (x : ℕ) := (u.band x).lo
abbrev hi (x : ℕ) := (u.band x).hi
abbrev Ledger := Book k u.positions u.fr.rank u.lo u.hi

def charge := Cube.Sampling.areaCharge z.t (z.d.length/(100*b.scale)) k u.area

end Generation

/-- All gates retain one anchored list in each new panel. The panels
may refer to different old panels and use the same physical sample. -/
structure SelectionData (u : Generation z ξ k M j)
    {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Cube.Raw z B) (r b₀ : ℕ) where
  sample : Finset (Fin u.m)
  book : TableBook k r b₀ u.positions u.fr.rank u.lo u.hi
  prior : Index k → Index k
  supply : Index k → ℕ → Finset ℕ
  anchor : Index k → ℕ → ℕ
  source : ∀ w, ∀ y ∈ raw.raw, supply w y ⊆ (raw.parents y).image u.pos
  chosen : ∀ w, ∀ y ∈ raw.raw, supply w y ⊆ sample.image u.pos
  card : ∀ w, ∀ y ∈ raw.raw, (supply w y).card = logK k ^ 740
  same : ∀ w, ∀ y ∈ raw.raw, ∀ i ∈ supply w y, ∀ l ∈ supply w y,
    (u.atlas (prior w)).group i = (u.atlas (prior w)).group l
  good : ∀ w, ∀ y ∈ raw.raw, anchor w y ∈ book.good (supply w y)
  reliable : Atlas.Regular
    (fun w => newPanel (u.atlas (prior w)) book z.t.p.length (supply w) (anchor w))
    raw.raw z.t.p.length
  size : (sample.card : ℝ)*k ≤ raw.raw.card*(k:ℝ)^(0.8 * η ξ)
  cost : (∑ i ∈ sample, u.charge i)*u.m*k ≤
      (∑ i, u.charge i)*raw.raw.card*(k:ℝ)^(0.8 * η ξ)

abbrev Selection (u : Generation z ξ k M j)
    {B : Bucket u.rows Δ (Cube.width ξ k)} (raw : Cube.Raw z B) :=
  SelectionData u raw (logK k^288) (logK k^700)

namespace SelectionData

variable {u : Generation z ξ k M j} {B : Bucket u.rows Δ (Cube.width ξ k)}
    {raw : Cube.Raw z B} {r b₀ : ℕ} (s : SelectionData u raw r b₀)

def atlas : Atlas k (j+1) := fun w =>
  newPanel (u.atlas (s.prior w)) s.book z.t.p.length (s.supply w) (s.anchor w)

theorem stable : Atlas.Regular s.atlas raw.raw z.t.p.length := s.reliable

end SelectionData

end LargeTransversals.Upper.Poly

end

end

section

noncomputable section

/-! # One finite bank per old panel -/

namespace LargeTransversals.Upper.Poly
open Filter Finset Search
open scoped Classical

namespace Slate
variable {k N m Δ j : ℕ} {rank loJ hiJ : ℕ → ℕ} {Y : Finset ℕ}
  {P : ℕ → Finset (Fin m)}

theorem produce (A : Panel j) (pos : Fin m ↪ ℕ)
    (B : Book k (univ.image pos) rank loJ hiJ)
    (reg : Regular k) (scl : Cube.Sampling.Scale (slack k) k)
    (ord : ParentOrder k (univ.image pos) rank loJ hiJ)
    (data : Cube.Sampling.Data (slack k) k Δ Y P (A.group ∘ pos))
    (depth : j ≤ logK k) (digits : 10 ≤ logK k) (bound : ∀ p ∈ univ.image pos, hiJ p ≤ N)
    (space : Y.card ≤ k^3) (length : N ≤ k^3) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ seq : Index k → Slate m, (∀ s, Ok B A pos Y P N f (seq s)) ∧
      Bank A (univ.image pos) Y N (locations pos P) (fun y s => draw B N (seq s) y) := by
  have eq (y : ℕ) (hy : y ∈ Y) : (locations pos P y).card = Δ :=
    (card_image_of_injective _ pos.injective).trans (data.degree _ hy)
  obtain ⟨hp,low⟩ := Spread.degree reg scl data
  refine makeBank digits ?_ space length ?_ ?_ ?_ ?_ ?_ ?_
    (oracle A pos B reg scl ord data depth digits bound f hf)
  · rw [card_image_of_injective _ pos.injective,card_univ,Fintype.card_fin]
    exact data.rows
  · exact fun _ _ => image_subset_image (subset_univ _)
  · exact fun y hy => hp.trans_eq (eq y hy).symm
  · exact fun y hy => by rw [eq y hy]; exact low
  · exact fun i hi => (ord.high _ hi).trans (bound _ hi)
  · exact fun _ hs => hs.support
  · exact fun _ hs => hs.valid

end Slate

namespace Generation
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j Δ : ℕ} (u : Generation z ξ k M j)

theorem pos_sub : u.positions ⊆ u.fr.roots := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact u.roots i

theorem band_order (i : Fin u.m) :
    u.lo (u.pos i) ≤ u.pos i ∧ u.pos i ≤ u.hi (u.pos i) := by
  simpa only [u.root] using (u.band (u.pos i)).bounds

theorem band_high : ∀ p ∈ u.positions, u.hi p ≤ z.t.p.length := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact u.length i

theorem order (length : z.t.p.length ≤ k^3) :
    ParentOrder k u.positions u.fr.rank u.lo u.hi where
  track i hi := (u.fr.valid _ (u.pos_sub hi)).trans length
  bound i hi := u.rankCap _ (u.pos_sub hi)
  inj := u.fr.distinct.mono u.pos_sub
  low := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (u.band_order i).1
  high := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (u.band_order i).2
  apart := by
    intro x hx y hy lt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    have far := u.apart i l (fun e => lt.ne (congrArg u.pos e))
    have a := u.band_order i
    have b := u.band_order l
    have left : 50 * (u.hi (u.pos i) - u.lo (u.pos i)) ≤ z.d.length := u.narrow i
    have right : 50 * (u.hi (u.pos l) - u.lo (u.pos l)) ≤ z.d.length := u.narrow l
    unfold Nat.dist at far
    omega

theorem old_reliable : Atlas.Regular u.atlas u.positions z.t.p.length where
  point := fun _ hi => u.reliable.point _ (u.pos_sub hi)
  single := fun _ hi => u.reliable.single _ (u.pos_sub hi)
  pair := fun _ hi _ hj => u.reliable.pair _ (u.pos_sub hi) _ (u.pos_sub hj)

theorem few_at (w : Index k) :
    ((univ.image ((u.atlas w).group ∘ u.pos)).card:ℝ) * (k:ℝ)^(1-100*η ξ) ≤ u.m := by
  have sub : univ.image ((u.atlas w).group ∘ u.pos) ⊆
      u.fr.roots.image (u.atlas w).group := by
    rw [←image_image]
    exact image_subset_image u.pos_sub
  have size : (u.fr.roots.image (u.atlas w).group).card ≤ Atlas.size u.atlas u.fr.roots :=
    single_le_sum (f := fun s => (u.fr.roots.image (u.atlas s).group).card)
      (fun _ _ => Nat.zero_le _) (mem_univ w)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans size))
    (by positivity)).trans u.few

theorem track_length (z : Arms G F X 0 b)
    (c : Cube.First.Context z ξ k M) : z.t.p.length ≤ k^3 := by
  have h := card_le_univ z.P
  rw [z.t.card] at h
  exact (Nat.le_of_succ_le h).trans c.global.cube_order

end Generation
end LargeTransversals.Upper.Poly

end

end
