module

public import LPTLCT.Upper.Search.BackVolume

@[expose] public section

section

noncomputable section

/-!
# From a time slice to physical rows

The passage to disjoint spokes uses the actual vertex boundary of each
transmitting cell. It is independent of the cables in the search record.
-/

namespace LargeTransversals.Upper.Search

open Finset SimpleGraph Grow Filter
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {F : Set (Finset V)} {D Y E C H S P : Finset V} {u v : V}

/-- The prefix up to the first exit stays in C, apart from its last vertex. -/
theorem first_exit (p : G.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ y, y ∉ C ∧ (∃ x ∈ C, G.Adj x y) ∧
      ∃ q : G.Walk u y, q.support.toFinset ⊆ p.support.toFinset ∧
        q.support.toFinset ⊆ C ∪ {y} := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c e q ih =>
    by_cases hb : b ∈ C
    · obtain ⟨y,hy,hx,r,hr,hs⟩ := ih hb hv
      refine ⟨y,hy,hx,Walk.cons e r,?_,?_⟩
      · simp only [Walk.support_cons, List.toFinset_cons]
        exact insert_subset_insert a hr
      · rw [Walk.support_cons, List.toFinset_cons]
        exact insert_subset (mem_union_left _ hu) hs
    · refine ⟨b,hb,⟨a,hu,e⟩,Walk.cons e Walk.nil,?_,?_⟩
      · intro w hw
        rw [List.mem_toFinset, Walk.support_cons, List.mem_cons]
        rw [List.mem_toFinset, Walk.support_cons, List.mem_cons, Walk.support_nil,
          List.mem_singleton] at hw
        rcases hw with he|he
        · exact Or.inl he
        · rw [he]
          exact Or.inr q.start_mem_support
      · intro w hw
        simp only [Walk.support_cons, Walk.support_nil, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact mem_union_left _ hu
        · exact mem_union_right _ (mem_singleton_self _)

variable [Fintype V]

theorem cell_paths {I B : Finset V} {s : ℕ}
    (conn : ∀ A ∈ F, ConnectedOn G A)
    (cost : h F D I = s) (small : 10 * h F D B ≤ s)
    (iss : I \ B ⊆ C)
    (border : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∪ D ∪ B ∪ E)
    (leave : ∀ A ∈ F, ¬ A ⊆ C) :
    ∃ routes : Linkage G (I ∩ C) E (s / 2),
      ∀ i, (routes.link i).verts ⊆ C ∪ {(routes.link i).y} := by
  have large : s/2 ≤ h F (D ∪ B) I := by
    have := h_delete F D B I
    omega
  have sep : ∀ T, Separator G (I ∩ C) E ((C ∪ E)ᶜ ∪ T) → s / 2 ≤ T.card := by
    intro T cut
    by_contra! lt
    obtain ⟨A,ha,hd,meet,ht⟩ := exists_touching_of_lt (lt.trans_le large)
    obtain ⟨x,hx,hxi⟩ := not_disjoint_iff.mp meet
    have hxc : x ∈ C := iss (mem_sdiff.mpr
      ⟨hxi, fun h => Finset.disjoint_left.mp hd hx (mem_union_right _ h)⟩)
    obtain ⟨y,hy,hyc⟩ := not_subset.mp (leave _ ha)
    obtain ⟨p,hp⟩ := conn A ha x hx y hy
    obtain ⟨z,hz,⟨v,hv,adj⟩,q,hq,hc⟩ := first_exit p hxc hyc
    have hza := hp (hq (List.mem_toFinset.mpr q.end_mem_support))
    have hze : z ∈ E := by
      have := border v hv z adj
      simp only [mem_union] at this
      rcases this with ((h|h)|h)|h
      · exact (hz h).elim
      · exact (Finset.disjoint_left.mp hd hza (mem_union_left _ h)).elim
      · exact (Finset.disjoint_left.mp hd hza (mem_union_right _ h)).elim
      · exact h
    obtain ⟨w,hm,hw⟩ := cut (mem_inter.mpr ⟨hxi,hxc⟩) hze q
    have hw' := List.mem_toFinset.mpr hw
    rcases mem_union.mp hm with hno|hbad
    · exact mem_compl.mp hno ((union_subset_union_right
        (singleton_subset_iff.mpr hze)) (hc hw'))
    · exact Finset.disjoint_left.mp ht (hp (hq hw')) hbad
  obtain ⟨L,hl⟩ := linkage_avoiding sep
  refine ⟨L, fun i v hv => ?_⟩
  have hv' : v ∈ C ∪ E :=
    by_contra fun hn => Finset.disjoint_left.mp (hl i) hv (mem_compl.mpr hn)
  rcases mem_union.mp hv' with h|h
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_singleton.mpr ((L.link i).right _ h (Link.mem_verts.mp hv)))

variable {σ s L loss q volume : ℕ} {t : Track G P σ} {cfg : Config t}
  {A : State cfg} {r : Count.Rates}

/-- The initial data of a row. The fixed leading segment is privately
excluded and is also a stopping set for other labels. -/
structure Issuer (cfg : Config t) (F : Set (Finset V)) (s L i : ℕ) where
  last : V
  path : G.Walk (t.p.getVert i) last
  simple : path.IsPath
  inside : cfg.I i ⊆ path.support.toFinset
  prefixBan : path.support.toFinset \ cfg.I i ⊆ cfg.ban i
  prefixStop : path.support.toFinset \ cfg.I i ⊆ cfg.stop
  cost : h F cfg.D (cfg.I i) = s
  short : L^5 * h F cfg.D path.support.toFinset ≤ τ F
  away : Disjoint path.support.toFinset cfg.D

namespace Slice
variable (a : Count.Solution A F r q loss volume)
include a

def terminals (a : Count.Solution A F r q loss volume) (i : ℕ) : Finset V :=
  (a.pool.image t.p.getVert).filter fun v =>
    v ∉ a.cut i ∧ v ∉ cfg.D ∧ ∃ u ∈ A.cell i a.time, G.Adj u v

theorem near {i : ℕ} (hi : i ∈ a.keep) (u : V) (hu : u ∈ A.cell i a.time)
    (v : V) (hv : G.Adj u v) :
    v ∈ A.cell i a.time ∪ cfg.D ∪ a.cut i ∪ terminals a i := by
  rcases a.border i hi u hu v hv with h|⟨x,hx,_,rfl⟩
  · exact mem_union_left _ h
  by_cases hc : t.p.getVert x ∈ a.cut i
  · exact mem_union_left _ (mem_union_right _ hc)
  by_cases hd : t.p.getVert x ∈ cfg.D
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hd))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_image_of_mem _ hx,hc,hd,u,hu,hv⟩)

theorem dormant {i : ℕ} : Disjoint (a.pool.image t.p.getVert) (A.cell i a.time) := by
  apply Finset.disjoint_left.mpr
  rintro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  exact a.dormant x hx i

theorem record {i : ℕ} (hi : i ∈ a.keep) {y : V} (hy : y ∈ terminals a i) :
    ∃ x ∈ a.pool, A.Contact i a.time x ∧ t.p.getVert x = y := by
  obtain ⟨hmem,hn,hd,u,hu,hadj⟩ := mem_filter.mp hy
  rcases a.border i hi u hu y hadj with h|h
  · simp only [mem_union] at h
    exact (h.elim (fun h => h.elim (fun h => Finset.disjoint_left.mp (dormant a) hmem h) hd) hn).elim
  · exact h

def row (conn : ∀ U ∈ F, ConnectedOn G U) (tiny : 10*loss ≤ s)
    (small : L*loss ≤ τ F) (i : ℕ) (hi : i ∈ a.keep)
    (w : Issuer cfg F s L i) : Row G F cfg.D s L where
  base := t.p.getVert i
  last := w.last
  path := w.path
  simple := w.simple
  I := cfg.I i
  C := A.cell i a.time
  cut := a.cut i
  exits := terminals a i
  inside := w.inside
  own := by
    intro v hv
    obtain ⟨hc,hj⟩ := mem_inter.mp hv
    by_contra hn
    exact Finset.disjoint_left.mp (a.free i hi) hc
      (mem_union_right _ (a.exclusions i hi (w.prefixBan (mem_sdiff.mpr ⟨hj,hn⟩))))
  issue := a.issue i hi
  cost := w.cost
  short := w.short
  small := (Nat.mul_le_mul_left _ (a.small i hi)).trans small
  tiny := (Nat.mul_le_mul_left _ (a.small i hi)).trans tiny
  contact := fun _ h => (mem_filter.mp h).2.2.2
  away := w.away
  free := a.free i hi
  off := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have hv' := mem_filter.mp hv
    rcases mem_union.mp h with hj|hcut
    · by_cases hI : v ∈ cfg.I i
      · exact Finset.disjoint_left.mp (dormant a) hv'.1
          (a.issue i hi (mem_sdiff.mpr ⟨hI,hv'.2.1⟩))
      · exact hv'.2.1 (a.exclusions i hi (w.prefixBan (mem_sdiff.mpr ⟨hj,hI⟩)))
    · exact hv'.2.1 hcut
  border := near a hi
  leave := fun U hU _ => a.leave i hi U hU
  paths := cell_paths conn w.cost ((Nat.mul_le_mul_left _ (a.small i hi)).trans tiny)
    (a.issue i hi) (near a hi) (a.leave i hi)

end Slice
end LargeTransversals.Upper.Search

end

end

section

noncomputable section

/-!
# Sending the retained labels to the row argument

The transport is explicit. A terminal in the physical system has
a recorded offer in the very same row of the search. The actual spoke
found by Menger may be completely different from that offer.
-/

namespace LargeTransversals.Upper.Search
open SimpleGraph Finset Grow
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {P : Finset V} {σ s L q m loss volume : ℕ}
  {t : Track G P σ} {cfg : Config t} {A : State cfg} {r : Count.Rates}

namespace Slice

/-- Issuers may be indexed by any injection into the kept coordinates. -/
structure Pick (S : Count.Solution A F r q loss volume) (s L m : ℕ) where
  pos : Fin m ↪ ℕ
  kept : ∀ i, pos i ∈ S.keep
  record : A.Recorded
  conn : ∀ U ∈ F, ConnectedOn G U
  tiny : 10 * loss ≤ s
  small : L * loss ≤ τ F
  miss : Disjoint P cfg.D
  source : ∀ i : Fin m, Issuer cfg F s L (pos i)
  apart : Pairwise fun i j =>
    Disjoint (source i).path.support.toFinset (source j).path.support.toFinset

variable {S : Count.Solution A F r q loss volume}

theorem pool_range (S : Count.Solution A F r q loss volume)
    {x : ℕ} (hx : x ∈ S.pool) : x ≤ t.p.length := by
  obtain ⟨⟨i,x⟩,he,rfl⟩ := mem_image.mp (S.contacts hx)
  exact (State.mem_contacts.mp he).2.1

theorem pool_size (S : Count.Solution A F r q loss volume)
    {B : Count.Barriers} (hb : Count.Budget cfg F B r) :
    S.pool.card ≤ r.singles + r.first r.blocks := by
  have le : (S.pool.image cfg.block).card ≤ r.blocks :=
    (card_le_card (image_mono _ (show S.pool ⊆ Iic t.p.length from
      fun _ h => mem_Iic.mpr (pool_range S h)))).trans hb.blocks
  refine (S.sparse S.pool le_rfl).trans (Nat.add_le_add_left ?_ r.singles)
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left le _)

theorem subpool (S : Count.Solution A F r q loss volume)
    {X : Finset V} (hX : X ⊆ S.pool.image t.p.getVert) :
    X.image t.idx ⊆ S.pool ∧ X ⊆ P := by
  constructor
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hX hv)
    rwa [t.idx_getVert (pool_range S hx)]
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp (hX hv)
    exact t.mem x

theorem sparse (S : Count.Solution A F r q loss volume)
    {X : Finset V} (hX : X ⊆ S.pool.image t.p.getVert) :
    X.card ≤ r.singles + r.first ((X.image t.idx).image cfg.block).card := by
  have he := subpool S hX
  have hi : Set.InjOn t.idx (X : Set V) :=
    fun _ hx _ hy h => t.idx_inj (he.2 hx) (he.2 hy) h
  exact (card_image_of_injOn hi).symm.le.trans (S.sparse _ he.1)

namespace Pick
variable (p : Pick S s L m)

def rows (i : Fin m) : Row G F cfg.D s L :=
  row S p.conn p.tiny p.small (p.pos i) (p.kept i) (p.source i)

theorem selected (i : Fin m) : p.pos i ∈ cfg.labels :=
  (State.mem_active.mp (S.active (p.kept i))).1

theorem disjoint_rows (i j : Fin m) (ne : i ≠ j) :
    Disjoint (p.rows i).C ((p.rows j).C ∪ (p.rows j).J) := by
  apply Finset.disjoint_left.mpr
  intro v hv h
  obtain ⟨owned,e,_⟩ := State.mem_cell.mp
    (show v ∈ A.cell (p.pos i) S.time from hv)
  have live := (p.record.valid _ owned).2.1
  apply ne
  apply p.pos.injective
  apply e.symm.trans
  rcases mem_union.mp h with hc|hj
  · exact (State.mem_cell.mp (show v ∈ A.cell (p.pos j) S.time from hc)).2.1
  · by_cases hI : v ∈ cfg.I (p.pos j)
    · exact (p.record.start _ (p.selected j) _ hI live).2.1
    · exact (live ((p.source j).prefixStop (mem_sdiff.mpr ⟨hj,hI⟩))).elim

def build (back : BackReturns p.rows (S.pool.image t.p.getVert)) :
    Field G F cfg.D m s L where
  row := p.rows
  pool := S.pool.image t.p.getVert
  miss := p.miss.mono_left (subpool S (X:=S.pool.image t.p.getVert) le_rfl).2
  external := fun _ => dormant S
  sites := fun _ => filter_subset _ _
  starts := p.apart
  cells := fun _ _ h => p.disjoint_rows _ _ h
  returns := back

theorem level {ξ x phase : ℝ} {k c : ℕ} {B : Count.Barriers}
    (p : Pick S s (logK k) m)
    (back : BackReturns p.rows (S.pool.image t.p.getVert))
    (budget : Count.Budget cfg F B r)
    (data : ClockBill.Data ξ x phase k c s r) (bnd : ClockBill.Bounds ξ x phase k s r)
    (counts : (r.m:ℝ) ≤ (k:ℝ)^(1 + a ξ - x + η ξ/2000))
    (mode : phase = 0 ∨ κ ξ + 3*α₀ ξ ≤ phase)
    (low : phase < a ξ / 2 → m = Q ξ k)
    (high : a ξ / 2 ≤ phase →
      (k:ℝ)^(1 + phase - 2*η ξ) ≤ m ∧ (m:ℝ) ≤ (k:ℝ)^(1 + phase + η ξ))
    (small : logK k * s ≤ k)
    (vol : volume = ⌊(k:ℝ)^(1+a ξ-phase+4*η ξ)⌋₊) :
    Level ξ x phase k m s (p.build back) := by
  refine ⟨mode,data.hi,low,high,data.supply,small,?_,?_⟩
  · intro i
    refine le_trans (Nat.cast_le.mpr (S.size _ (p.kept i))) ?_
    rw [vol]
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  · refine le_trans (Nat.cast_le.mpr (card_image_le.trans (pool_size S budget))) ?_
    exact bnd.pool counts

theorem exit_record (back : BackReturns p.rows (S.pool.image t.p.getVert))
    {i : Fin m} {v : V} (hv : v ∈ ((p.build back).row i).exits) :
    t.idx v ∈ S.pool ∧ A.Contact (p.pos i) S.time (t.idx v) := by
  obtain ⟨x,hx,contact,rfl⟩ := Slice.record S (p.kept i) hv
  rw [t.idx_getVert (pool_range S hx)]
  exact ⟨hx,contact⟩

end Pick
end Slice
end LargeTransversals.Upper.Search

end

end
