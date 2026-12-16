module

public import LPTLCT.Upper.Search.GrowSafe

@[expose] public section

section

noncomputable section

/-!
# Finite accounting for a search

All budgets are natural numbers. The final estimate is multiplied by
the horizon, avoiding any convention about rounding the average.
The quantities `blocks` and `prefixBlocks` count receivers in the
stationary partition, before cutting at private obstacles.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

structure Rates where
  n : ℕ
  m : ℕ
  T : ℕ
  Z : ℕ
  blocks : ℕ
  singles : ℕ
  prefixBlocks : ℕ
  factor : ℕ
  obstacles : ℕ
  wall : ℕ
  banCost : ℕ
  prefixCost : ℕ

namespace Rates

variable (r : Rates)

/-- The estimate on first arrivals into any collection of receivers. -/
def first (b : ℕ) : ℕ := (r.m + b) * r.factor

def occupied : ℕ := r.first r.blocks

def log : ℕ := Nat.log 2 r.n + 1

/-- The loss at the additional slot boundaries is paid only once. -/
def slots : ℕ :=
  r.occupied + r.obstacles + 8 * (r.occupied + r.obstacles) * r.log

/-- Sum of all waiting times, plus one charge per newly reached point. -/
def waiting : ℕ := r.slots * (2 * r.T) + r.log * (4 * r.n) + r.n

/-- Uncovered contacts outside protected prefixes. -/
def ordinary : ℕ :=
  r.wall + 2 * r.slots +
    4 * (2 * r.occupied + (r.obstacles + 2 * r.slots)) * r.log

/-- Non-frontier costs, including the two charges for missing starts
and contacts stopped outside the track. -/
def fixed : ℕ :=
  r.banCost + r.wall + r.wall + (r.ordinary + r.first r.prefixBlocks * r.prefixCost)

/-- Horizon times an upper bound on the sum of the final private costs. -/
def bill : ℕ := r.T * r.fixed + 2 * r.waiting

/-- At most a sixth of all labels may fail each of the three numerical
tests. A further single label can contain an entire member. -/
structure Fits (q loss volume : ℕ) : Prop where
  time : 0 < r.T
  retire : 6 * r.occupied ≤ (r.Z + 1) * r.m
  costly : 6 * r.bill ≤ r.T * ((loss + 1) * r.m)
  bulky : 6 * r.n ≤ (volume + 1) * r.m
  enough : 2 * q + 2 ≤ r.m

end Rates

/-- Stationary singleton positions, protected receivers, and the
individual obstacles used for the two clearance estimates. -/
structure Barriers where
  single : Finset ℕ
  pref : Finset ℕ
  walls : ℕ → Finset ℕ

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {C : Config t}

/-- The entire block may be charged when a protected prefix is hit. -/
def blockSet (C : Config t) (b : ℕ) : Finset V :=
  ((Iic t.p.length).filter fun x => C.block x = b).image t.p.getVert

def stopped (C : Config t) (B : Barriers) : Finset ℕ :=
  (Iic t.p.length).filter fun x => t.p.getVert x ∈ C.stop ∧ C.block x ∉ B.pref

/-- Only *reached* exterior stops have a volume charge. In particular,
a forbidden root link need not be counted in the stopping budget. -/
def off (A : State C) (i d : ℕ) : Finset V := by
  classical
  exact C.stop.filter fun v => v ∉ P ∧ ∃ u, A.Offer i d u v

/-- Position distinctness and at most one selected incidence per
label and receiver. -/
def Independent (block : ℕ → ℕ) (M : Clear.Points) : Prop :=
  Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) ∧ Set.InjOn (fun e : ℕ × ℕ => (e.1, block e.2)) (M : Set (ℕ × ℕ))

variable [Fintype V]

/-- Data coming from the geometry of the stationary partition and
the numerical estimates for the initial exclusions. -/
structure Budget (C : Config t) (F : Set (Finset V)) (B : Barriers) (r : Rates) : Prop where
  setup : Setup C
  size : Fintype.card V ≤ r.n
  labels : C.labels.card = r.m
  horizon : C.T = r.T
  limit : C.Z = r.Z
  convex : Clear.Convex C.block t.p.length
  blocks : ((Iic t.p.length).image C.block).card ≤ r.blocks
  singles : B.single.card ≤ r.singles
  prefixes : B.pref.card ≤ r.prefixBlocks
  charged : ∀ b ∈ B.pref, h F C.D (blockSet C b) ≤ r.prefixCost
  forbidden : ∀ i ∈ C.labels, ∀ x ∈ B.walls i, t.p.getVert x ∈ C.ban i
  obstacles : ∑ i ∈ C.labels, (B.walls i).card ≤ r.obstacles
  walls : (stopped C B).card ≤ r.wall
  starts : (C.starts ∩ C.stop).card ≤ r.wall
  exclusions : ∑ i ∈ C.labels, h F C.D (C.ban i) ≤ r.banCost

/-- Conclusions of the obstruction and order tests on actual records.
All matching restrictions quantify over first arrivals, including
stopped arrivals for which no tag was ever taken in the receiver. -/
structure Tests (A : State C) (B : Barriers) (r : Rates) : Prop where
  safe : A.Safe B.walls
  split : Clear.Cuts A.points C.block C.slot (C.labels.biUnion B.walls)
  unoccupied : ∀ e ∈ A.occupied, e.2 ∉ B.pref
  occupied : A.occupied.card ≤ r.occupied
  arrival : ∀ d < C.T, ∀ M ⊆ A.contacts d,
    (∀ e ∈ M, e.2 ∉ B.single ∧ (e.1, C.block e.2) ∉ A.occupied) →
    Independent C.block M → M.card ≤ r.first (M.image fun e => C.block e.2).card
  exterior : ∀ d < C.T, (A.active.biUnion fun i => off A i d).card ≤ r.wall

/-- A common time, a sparse common set of terminals, and all rows
surviving the cost, size, retirement and containment tests. -/
structure Solution (A : State C) (F : Set (Finset V)) (r : Rates)
    (q loss volume : ℕ) where
  time : ℕ
  lower : C.T / 2 ≤ time
  upper : time < C.T
  pool : Finset ℕ
  contacts : pool ⊆ (A.contacts time).image Prod.snd
  sparse : ∀ X ⊆ pool, X.card ≤ r.singles + r.first (X.image C.block).card
  dormant : ∀ x ∈ pool, ∀ i, t.p.getVert x ∉ A.cell i time
  keep : Finset ℕ
  active : keep ⊆ A.active
  enough : q ≤ keep.card
  cut : ℕ → Finset V
  small : ∀ i ∈ keep, h F C.D (cut i) ≤ loss
  size : ∀ i ∈ keep, (A.cell i time).card ≤ volume
  exclusions : ∀ i ∈ keep, C.ban i ⊆ cut i
  issue : ∀ i ∈ keep, C.I i \ cut i ⊆ A.cell i time
  free : ∀ i ∈ keep, Disjoint (A.cell i time) (C.D ∪ cut i)
  border : ∀ i ∈ keep, ∀ u ∈ A.cell i time, ∀ v, G.Adj u v →
    v ∈ A.cell i time ∪ C.D ∪ cut i ∨
      ∃ x ∈ pool, A.Contact i time x ∧ t.p.getVert x = v
  leave : ∀ i ∈ keep, ∀ U ∈ F, ¬ U ⊆ A.cell i time

/-- The finite form of the time-slice and common-terminal argument. -/
def Goal (A : State C) (F : Set (Finset V)) (B : Barriers) (r : Rates)
    (q loss volume : ℕ) : Prop :=
  Intersecting F → Budget C F B r → Tests A B r → r.Fits q loss volume →
    Nonempty (Solution A F r q loss volume)

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# A common terminal set

Left vertices of the matching are (label, receiver) pairs. Right
vertices are positions. The matching is chosen just once, then
restricted to test either an arbitrary collection of positions or
the protected receivers.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {block : ℕ → ℕ} {M E : Clear.Points} {p : ℕ × ℕ}

theorem Independent.mono (ind : Independent block M) (sub : E ⊆ M) :
    Independent block E :=
  ⟨ind.1.mono sub, ind.2.mono sub⟩

theorem Independent.insert (ind : Independent block M) (hj : p.2 ∉ M.image Prod.snd)
    (hi : (p.1,block p.2) ∉ Clear.pairs M block) : Independent block (insert p M) := by
  have hp : p ∉ (M : Set (ℕ × ℕ)) := fun h => hj (mem_image_of_mem _ h)
  constructor
  · rw [coe_insert,Set.injOn_insert hp]
    exact ⟨ind.1,fun h => hj (mem_image.mpr h)⟩
  · rw [coe_insert,Set.injOn_insert hp]
    exact ⟨ind.2,fun h => hi (mem_image.mpr h)⟩

theorem matching (block : ℕ → ℕ) (E : Clear.Points) :
    ∃ M ⊆ E, Independent block M ∧
      ∀ p ∈ E, p.2 ∉ M.image Prod.snd → (p.1,block p.2) ∈ Clear.pairs M block := by
  classical
  let U := E.powerset.filter (Independent block)
  have ne : U.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    simp [Independent]
  obtain ⟨M,hm,optimal⟩ := U.exists_max_image card ne
  obtain ⟨he,ind⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp he,ind,?_⟩
  intro p hp hu
  by_contra hb
  have h : insert p M ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp (mem_powerset.mp he)),ind.insert hu hb⟩
  have hm' := optimal _ h
  rw [card_insert_of_notMem (fun h => hu (mem_image_of_mem _ h))] at hm'
  omega

def others (Q : Clear.Points) (block : ℕ → ℕ) (B : Barriers) (pool : Finset ℕ) :=
  Q.filter fun e => e.2 ∉ pool ∧ block e.2 ∉ B.pref

def protectedHits (Q : Clear.Points) (block : ℕ → ℕ) (B : Barriers) (pool : Finset ℕ) :=
  Q.filter fun e => e.2 ∉ pool ∧ block e.2 ∈ B.pref

structure Capture (Q : Clear.Points) (block : ℕ → ℕ) (B : Barriers) (r : Rates)
    (pool : Finset ℕ) : Prop where
  contacts : pool ⊆ Q.image Prod.snd
  sparse : ∀ X ⊆ pool, X.card ≤ r.singles + r.first (X.image block).card
  others : (Clear.pairs (others Q block B pool) block).card ≤ 2 * r.occupied
  protectedHits :
    (Clear.pairs (protectedHits Q block B pool) block).card ≤ r.first r.prefixBlocks

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {d : ℕ}

theorem Rates.first_mono {a b : ℕ} (h : a ≤ b) : r.first a ≤ r.first b :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)

theorem capture (budget : Budget C F B r) (test : Tests A B r) (hd : d < C.T) :
    ∃ pool, Capture (A.contacts d) C.block B r pool := by
  let Q := A.contacts d
  let E := Q.filter fun e => e.2 ∉ B.single ∧ (e.1,C.block e.2) ∉ A.occupied
  obtain ⟨M,sub,ind,cover⟩ := matching C.block E
  let pool := (Q.image Prod.snd ∩ B.single) ∪ M.image Prod.snd
  have subQ : M ⊆ Q := sub.trans (filter_subset _ _)
  have bound : ∀ R ⊆ M, ∀ b, (R.image (fun e => C.block e.2)).card ≤ b →
      R.card ≤ r.first b := by
    intro R hR b hb
    exact (test.arrival d hd R (hR.trans subQ) (fun _ he => (mem_filter.mp (sub (hR he))).2)
      (ind.mono hR)).trans (Rates.first_mono hb)
  have whole : M.card ≤ r.occupied := by
    refine bound M (Subset.refl _) r.blocks ((card_le_card ?_).trans budget.blocks)
    intro b hb
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem C.block (mem_Iic.mpr (State.mem_contacts.mp (subQ h)).2.1)
  have covered : ∀ e ∈ Q, e.2 ∉ pool →
      (e.1,C.block e.2) ∈ A.occupied ∪ Clear.pairs M C.block := by
    intro e he hn
    by_cases h : (e.1,C.block e.2) ∈ A.occupied
    · exact mem_union.mpr (Or.inl h)
    have hs : e.2 ∉ B.single :=
      fun a => hn (mem_union.mpr (Or.inl (mem_inter.mpr ⟨mem_image_of_mem _ he,a⟩)))
    exact mem_union.mpr (Or.inr (cover e (mem_filter.mpr ⟨he,hs,h⟩)
      (fun a => hn (mem_union.mpr (Or.inr a)))))
  refine ⟨pool,union_subset inter_subset_left (image_mono _ subQ),?_,?_,?_⟩
  · intro X hX
    let R := M.filter fun e => e.2 ∈ X
    have h : X ⊆ B.single ∪ R.image Prod.snd := by
      intro x hx
      rcases mem_union.mp (hX hx) with ho | ho
      · exact mem_union.mpr (Or.inl (mem_inter.mp ho).2)
      obtain ⟨e,he,rfl⟩ := mem_image.mp ho
      exact mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_filter.mpr ⟨he,hx⟩)))
    refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add budget.singles
      (card_image_le.trans (bound R (filter_subset _ _) _ (card_le_card ?_)))))
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem _ (mem_filter.mp he).2
  · have h : Clear.pairs (others Q C.block B pool) C.block ⊆
        A.occupied ∪ Clear.pairs M C.block := by
      intro b hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact covered _ (mem_filter.mp he).1 (mem_filter.mp he).2.1
    rw [two_mul]
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add test.occupied
      (card_image_le.trans whole)))
  · let R := M.filter fun e => C.block e.2 ∈ B.pref
    have h : Clear.pairs (protectedHits Q C.block B pool) C.block ⊆
        Clear.pairs R C.block := by
      rintro ⟨i,b⟩ hb
      obtain ⟨x,hx,rfl⟩ := Clear.mem_pairs.mp hb
      obtain ⟨he,hn,hp⟩ := mem_filter.mp hx
      have hx' := (mem_union.mp (covered (i,x) he hn)).resolve_left
        (fun ho => test.unoccupied _ ho hp)
      obtain ⟨y,hy,ey⟩ := Clear.mem_pairs.mp hx'
      exact Clear.mem_pairs.mpr ⟨y,mem_filter.mpr ⟨hy,ey ▸ hp⟩,ey⟩
    refine (card_le_card h).trans (card_image_le.trans
      (bound R (filter_subset _ _) _ ((card_le_card ?_).trans budget.prefixes)))
    intro b hb
    obtain ⟨e,he,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp he).2

end LargeTransversals.Upper.Search.Count

end

end

section

noncomputable section

/-!
# Reduction to first arrivals

A first tag is tested at the transmission preceding its acceptance.
Even ties among first tags cannot put a tag into that block before
the transmission. A rejected offer is used only when its label never
obtained a tag in the corresponding block.
-/

namespace LargeTransversals.Upper.Search.Count
open Finset SimpleGraph Grow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Config t} {A : State C} {F : Set (Finset V)}
    {B : Barriers} {r : Rates} {i x : ℕ}

def Earliest (A : State C) (e : ℕ × ℕ) : Prop :=
  e ∈ A.points ∧
    ∀ y ∈ A.coords e.1, C.block y = C.block e.2 → A.stamp e.2 ≤ A.stamp y

def First (A : State C) (B : Barriers) (e : ℕ × ℕ) : Prop :=
  Earliest A e ∨
    ∃ d < C.T, e ∈ A.contacts d ∧ e.2 ∉ B.single ∧ (e.1,C.block e.2) ∉ A.occupied

def Bound (A : State C) (B : Barriers) (r : Rates) : Prop :=
  ∀ M : Clear.Points, (∀ e ∈ M, First A B e) → Independent C.block M →
    M.card ≤ r.first (M.image fun e => C.block e.2).card

theorem First.label (he : First A B (i,x)) : i ∈ C.labels := by
  rcases he with h | ⟨_,_,h,_⟩
  · exact (State.mem_points.mp h.1).1
  · exact (State.mem_active.mp (State.mem_contacts.mp h).1).1

theorem First.length (he : First A B (i,x)) : x ≤ t.p.length := by
  rcases he with h | ⟨_,_,h,_⟩
  · exact (State.mem_coords.mp (State.mem_points.mp h.1).2).1
  · exact (State.mem_contacts.mp h).2.1

theorem First.offer (he : First A B (i,x)) (record : A.Recorded) :
    ∃ u, A.Offer i (A.send u) u (t.p.getVert x) ∧ A.send u < C.T ∧
      ∀ y ∈ A.coords i, C.block y = C.block x → A.send u < A.stamp y := by
  rcases he with h | ⟨d,hd,h,_,none⟩
  · have hx := (State.mem_points.mp h.1).2
    obtain ⟨_,own,nstart,e⟩ := State.mem_coords.mp hx
    have offer := record.toOffer own nstart
    rw [e] at offer
    have lt : A.send (A.prev (t.p.getVert x)) < A.stamp x :=
      Nat.lt_of_succ_le (record.pred _ own nstart).2.2.2.le
    exact ⟨_,offer,lt.trans_le (record.coord_at hx),
      fun y hy eq => lt.trans_le (h.2 y hy eq)⟩
  · obtain ⟨hi,_,⟨u,offer⟩,_⟩ := State.mem_contacts.mp h
    refine ⟨u,offer.tight,offer.2.2.1.trans_lt hd,?_⟩
    exact fun y hy eq => False.elim (none (State.mem_occupied.mpr
      ⟨(State.mem_active.mp hi).1,State.mem_occ.mpr ⟨y,hy,eq⟩⟩))

theorem first_tags (A : State C) :
    ∃ M : Clear.Points, (∀ e ∈ M, Earliest A e) ∧ Independent C.block M ∧
      A.occupied ⊆ Clear.pairs M C.block := by
  classical
  let E := A.points.filter (Earliest A)
  obtain ⟨M,hM,ind,maxi⟩ := matching C.block E
  refine ⟨M,fun _ h => (mem_filter.mp (hM h)).2,ind,?_⟩
  rintro ⟨i,b⟩ hb
  obtain ⟨hi,hb⟩ := State.mem_occupied.mp hb
  obtain ⟨x,hx,eq⟩ := State.mem_occ.mp hb
  let U := (A.coords i).filter fun z => C.block z = b
  obtain ⟨y,hy,opt⟩ := U.exists_min_image A.stamp ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
  obtain ⟨h,ey⟩ := mem_filter.mp hy
  have point := State.mem_points.mpr ⟨hi,h⟩
  have earliest : Earliest A (i,y) :=
    ⟨point,fun _ hg eg => opt _ (mem_filter.mpr ⟨hg,eg.trans ey⟩)⟩
  by_cases ym : y ∈ M.image Prod.snd
  · obtain ⟨⟨j,z⟩,hm,rfl⟩ := mem_image.mp ym
    have ei := State.points_unique (mem_filter.mp (hM hm)).1 point
    exact Clear.mem_pairs.mpr ⟨z,ei ▸ hm,ey⟩
  · rw [← ey]
    exact maxi (i,y) (mem_filter.mpr ⟨point,earliest⟩) ym

variable [Fintype V]

theorem first_points_bound (budget : Budget C F B r) (bound : Bound A B r) :
    A.occupied.card ≤ r.occupied := by
  obtain ⟨M,earliest,ind,cover⟩ := first_tags A
  have first : ∀ e ∈ M, First A B e := fun e h => Or.inl (earliest e h)
  refine (card_le_card cover).trans (card_image_le.trans
    ((bound _ first ind).trans (Rates.first_mono ((card_le_card ?_).trans budget.blocks))))
  rintro b hb
  obtain ⟨⟨i,x⟩,he,rfl⟩ := mem_image.mp hb
  exact mem_image_of_mem _ (mem_Iic.mpr (First.length (first _ he)))

theorem tests_of_bound (budget : Budget C F B r) (safe : A.Safe B.walls)
    (split : Clear.Cuts A.points C.block C.slot (C.labels.biUnion B.walls))
    (none : ∀ e ∈ A.occupied, e.2 ∉ B.pref)
    (bound : Bound A B r)
    (exterior : ∀ d < C.T, (A.active.biUnion fun i => off A i d).card ≤ r.wall) :
    Tests A B r := by
  refine ⟨safe,split,none,first_points_bound budget bound,?_,exterior⟩
  exact fun d hd M sub other => bound M fun e he => Or.inr ⟨d,hd,sub he,other _ he⟩

end LargeTransversals.Upper.Search.Count

end

end
