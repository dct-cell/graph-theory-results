module

public import LPTLCT.Upper.Search.NextRates

@[expose] public section

section

/-!
# A marker as a temporary two-edge cable

These arguments reuse the concrete endpoint turn and insertion. They also
check the old terminal separately: if it is on the rail, its incidents
cannot be removed except when it is itself the chosen guard.
-/

namespace LargeTransversals.Upper.Clock.Bracket

open SimpleGraph Finset Search.Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t a b m : V}
  {r : G.Walk s t} {x y z w : ℕ} {p : G.Walk a b}

/-- The first cable is a path of length two through a fresh marker. -/
def markerCable (hy : y ≤ r.length) (hmr : m ∉ r.support)
    (h₁ : G.Adj (r.getVert y) m) (h₂ : G.Adj m b) (ne : b ≠ r.getVert y) : Cable r b where
  pivot := y
  path := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
  bound := hy
  exterior := by
    constructor
    · simp [Walk.isPath_def,h₁.ne,h₂.ne,ne.symm]
    · intro v hv inr
      simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with e | rfl | e
      · exact Or.inl e
      · exact (hmr (List.mem_toFinset.mp inr)).elim
      · exact Or.inr e
  positive := by simp

variable {hy : y ≤ r.length} {hmr : m ∉ r.support} {h₁ : G.Adj (r.getVert y) m}
    {h₂ : G.Adj m b} {ne : b ≠ r.getVert y}

theorem marker_mem {v : V} :
    v ∈ (markerCable hy hmr h₁ h₂ ne).path.support ↔ v = r.getVert y ∨ v = m ∨ v = b := by
  simp only [markerCable,Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false]

theorem marker_clear (off : m ∉ p.support) :
    Disjoint (markerCable hy hmr h₁ h₂ ne).inside p.support.toFinset := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨mem,hx,hb⟩ := (Cable.mem_inside _ _).mp hv
  have eq := ((marker_mem.mp mem).resolve_left hx).resolve_right hb
  exact off (eq ▸ List.mem_toFinset.mp hv')

theorem marker_length : (markerCable hy hmr h₁ h₂ ne).path.length = 2 := rfl

/-- The cable contains the old terminal. Restore its soundness even
though the general cable estimate exempts all cable vertices. -/
theorem result {keep : V → Bool} {word : List V} {q : G.Walk a (r.getVert w)}
    (hr : r.IsPath) (xy : x < y) (yz : y < z) (hz : z ≤ r.length)
    (side : w = x ∨ w = z)
    (step : Step r p (markerCable hy hmr h₁ h₂ ne) w q)
    (same : q.support.filter keep = word)
    (len : p.length + 2 ≤ q.length + (z-x))
    (endpt : ∀ j, Between y w j → r.getVert j = b → j = w) :
    BracketResult r x y z w p m keep word q := by
  have hw : w ≤ r.length := by omega
  have sub : ∀ v ∈ q.support, v ∈ p.support ∨ v = m ∨
      ∃ i, Between y w i ∧ r.getVert i = v := by
    intro v hv
    rcases step.support v hv with old | inside | ⟨i,hi,eq⟩
    · exact Or.inl old
    · rcases marker_mem.mp inside with h | h | h
      · exact Or.inr (Or.inr ⟨y,by unfold Between; omega,h.symm⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (by rw [h]; exact p.end_mem_support)
    · exact Or.inr (Or.inr ⟨i,hi,eq⟩)
  have strong : ∀ j, j ≤ r.length → j ≠ y → j ≠ w → Sound r p j → Sound r q j := by
    intro j hj jy jw old
    have away : r.getVert j ≠ r.getVert w :=
      fun h => jw (hr.getVert_injOn hj hw h)
    by_cases eq : r.getVert j = b
    · intro _ i hi near
      apply step.keep _ (old (by rw [eq]; exact p.end_mem_support) i hi near)
      intro k hk e
      change Cross y w k at hk
      have hk' := hk.2.trans_le (max_le hy hw)
      have ki := edge_injective hr hk' hi e
      exact jw (endpt j (by unfold Between; unfold Cross at hk; omega) eq)
    · apply step.sound j hj _ away old
      intro mem
      rcases marker_mem.mp mem with h | h | h
      · exact jy (hr.getVert_injOn hj hy h)
      · exact hmr (h ▸ r.getVert_mem_support _)
      · exact eq h
  refine ⟨step.simple,same,?_,?_,?_,?_,len,?_,strong,sub⟩
  · apply step.cable
    rw [Sym2.eq_swap]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · apply step.cable
    rw [Sym2.eq_swap]
    exact List.mem_cons_self
  · intro e he ok
    exact step.keep e he (fun i hi => (ok i hi).symm)
  · intro v hv
    rcases sub v hv with h | h | ⟨i,hi,eq⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · unfold Between at hi
      exact Or.inr (Or.inr ⟨i,by omega,by omega,eq⟩)
  · intro j hj jx jy jz
    exact strong j hj jy (by omega)

end LargeTransversals.Upper.Clock.Bracket

end

section

/-!
# A synchronized first bracket, including complete erasure

The representative path determines which side to use whenever the
bracket survives. Keeping the three distinguished positions suffices
to transfer that choice. If the bracket is absent, all compatible paths
can use its left side as the initial restoration.
-/

namespace LargeTransversals.Upper.Clock

open SimpleGraph Search.Restore

variable {V : Type*} {G : SimpleGraph V} {s t a b m : V}
  {r : G.Walk s t} {x y z w : ℕ} {p : G.Walk a b} {keep : V → Bool}

namespace Bracket

theorem intact_mem (xy : x < y) (yz : y < z) (h : Search.Restore.Intact r p x z) :
    r.getVert y ∈ p.support :=
  p.fst_mem_support_of_mem_edges (h y xy.le yz)

theorem same_mem {q : G.Walk a b} {v : V}
    (same : p.support.filter keep = q.support.filter keep) (kv : keep v = true) :
    v ∈ p.support ↔ v ∈ q.support := by
  have eq := congrArg (fun l => v ∈ l) same
  simpa only [List.mem_filter,kv,and_true,eq_iff_iff] using eq

theorem live (hr : r.IsPath) (xy : x < y) (yz : y < z) (hz : z ≤ r.length)
    (hp : p.IsPath) (hmr : m ∉ r.support) (h₁ : G.Adj (r.getVert y) m)
    (h₂ : G.Adj m b) (ne : b ≠ r.getVert y)
    (ky : keep (r.getVert y) = true) (kw : keep (r.getVert w) = true)
    (side : w = x ∨ w = z) {g : G.Walk (r.getVert y) (r.getVert w)}
    (seg : Arc r y w g) (sub : g.IsSubwalk p) :
    BracketStep r x y z p m keep := by
  classical
  let cable := markerCable seg.start hmr h₁ h₂ ne
  have here := sub.support_subset g.start_mem_support
  obtain ⟨l,d,rfl⟩ := sub
  refine ⟨w,side,(rotateEnd l cable.path d).support.filter keep,?_⟩
  intro p' hp' hg' off same
  have present := (same_mem same ky).mpr here
  have active := hg'.resolve_right fun absent => absent _ xy.le yz.le present
  have edges : g.edges ⊆ p'.edges := seg.intact fun i lo hi =>
    active i (by omega) (by omega)
  obtain ⟨l',d',rfl,left,right⟩ := filter_transfer hp hp' same.symm ky kw edges
  have step := step_turn (c:=cable) hr seg (by change y ≠ w; omega)
    hp' (marker_clear off)
  refine ⟨_,result hr xy yz hz side step ?_ ?_ ?_⟩
  · exact filter_turn_pair left.symm right.symm cable.path
  · change ((l'.append g).append d').length + 2 ≤
      ((l'.append (Walk.cons h₁ (Walk.cons h₂ Walk.nil))).append d'.reverse).length + (z-x)
    simp only [Walk.length_append,Walk.length_reverse,Walk.length_cons,Walk.length_nil,
      seg.length,Nat.dist]
    omega
  · intro j hj eq
    have hg : b ∈ g.support := (seg.vertices b).mpr ⟨j,hj,eq⟩
    have ew := join_unique hp' (Walk.support_subset_support_append_right l' g hg) d'.end_mem_support
    have hj' : j ≤ r.length := hj.2.trans (max_le seg.start seg.finish)
    exact hr.getVert_injOn hj' seg.finish (eq.trans ew)

theorem missing (hr : r.IsPath) (xy : x < y) (yz : y < z) (hz : z ≤ r.length)
    (absent : Absent r p x z) (hmr : m ∉ r.support) (h₁ : G.Adj (r.getVert y) m)
    (h₂ : G.Adj m b) (ne : b ≠ r.getVert y)
    (ky : keep (r.getVert y) = true) :
    BracketStep r x y z p m keep := by
  classical
  obtain ⟨g,seg⟩ := arc (x:=y) (z:=x) hr (by omega) (by omega)
  let cable := markerCable seg.start hmr h₁ h₂ ne
  refine ⟨x,Or.inl rfl,(reinsert p cable g).support.filter keep,?_⟩
  intro p' hp' hg' off same
  have gone : Absent r p' x z := hg'.resolve_left fun act =>
    absent y xy.le yz.le ((same_mem same ky).mp (intact_mem xy yz act))
  have sub : Absent r p' (min y x) (max y x) := fun i lo hi =>
    gone i (by omega) (by omega)
  have step := step_insert (c:=cable) hr seg hp' (marker_clear off) sub
  refine ⟨_,result hr xy yz hz (Or.inl rfl) step ?_ ?_ ?_⟩
  · exact filter_append_pair (filter_append_pair same rfl) rfl
  · change p'.length + 2 ≤
      ((p'.append (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).reverse).append g).length + (z-x)
    simp only [Walk.length_append,Walk.length_reverse,Walk.length_cons,Walk.length_nil]
    omega
  · intro j hj eq
    exact (sub j hj.1 hj.2 (by rw [eq]; exact p'.end_mem_support)).elim

end Bracket

/-- The endpoints and pivot alone suffice as kept rail markers. -/
theorem bracketStep_of_three (hr : r.IsPath) (xy : x < y) (yz : y < z) (hz : z ≤ r.length)
    (hp : p.IsPath) (hg : Search.Restore.Intact r p x z ∨ Absent r p x z)
    (hmr : m ∉ r.support) (h₁ : G.Adj (r.getVert y) m) (h₂ : G.Adj m b)
    (ne : b ≠ r.getVert y) (kx : keep (r.getVert x) = true)
    (ky : keep (r.getVert y) = true) (kz : keep (r.getVert z) = true) :
    BracketStep r x y z p m keep := by
  rcases hg with act | absent
  · have hy : y ≤ r.length := by omega
    have hx : x ≤ r.length := by omega
    obtain ⟨l,gl⟩ := arc hr hy hx
    obtain ⟨d,gd⟩ := arc hr hy hz
    have nl : r.getVert y ≠ r.getVert x := fun h => xy.ne (hr.getVert_injOn hx hy h.symm)
    have nd : r.getVert y ≠ r.getVert z := fun h => yz.ne (hr.getVert_injOn hy hz h)
    have le : l.edges ⊆ p.edges := gl.intact fun i lo hi => act i (by omega) (by omega)
    have de : d.edges ⊆ p.edges := gd.intact fun i lo hi => act i (by omega) (by omega)
    rcases toward_end hp gl.simple gd.simple nl nd (Arc.snd_ne hr gl gd xy yz) le de with h | h
    · exact Bracket.live hr xy yz hz hp hmr h₁ h₂ ne ky kx (Or.inl rfl) gl h
    · exact Bracket.live hr xy yz hz hp hmr h₁ h₂ ne ky kz (Or.inr rfl) gd h
  · exact Bracket.missing hr xy yz hz absent hmr h₁ h₂ ne ky

/-- Full compatibility interface for a protected bracket in the two
parallel replays. In the absent case the result includes the restored
subinterval. In the intact case only one side is ever deleted. -/
theorem bracketStep (hr : r.IsPath) (xy : x < y) (yz : y < z) (hz : z ≤ r.length)
    (hp : p.IsPath) (hg : Search.Restore.Intact r p x z ∨ Absent r p x z)
    (_hmp : m ∉ p.support) (hmr : m ∉ r.support)
    (h₁ : G.Adj (r.getVert y) m) (h₂ : G.Adj m b) (ne : b ≠ r.getVert y)
    (hk : ∀ i, x ≤ i → i ≤ z → keep (r.getVert i) = true)
    (_hkb : keep b = true) (_hkm : keep m = true) :
    BracketStep r x y z p m keep :=
  bracketStep_of_three hr xy yz hz hp hg hmr h₁ h₂ ne (hk x le_rfl (xy.trans yz).le)
    (hk y xy.le yz.le) (hk z (xy.trans yz).le le_rfl)

end LargeTransversals.Upper.Clock

end

section

noncomputable section

/-!
# Counting a positive generation before and after selecting a level
-/

namespace LargeTransversals.Upper.Search.ClockBill

open Finset SimpleGraph Real

variable {ξ x p : ℝ} {k c d scale J C e n s N Y O W : ℕ}

theorem Supply.wall (h : Supply ξ x p k n d Y O W) (g : Scale ξ k c)
    (pins : (N:ℝ) ≤ (k:ℝ)^(1+a ξ-x+η ξ/2000)) :
    (W:ℝ) + N ≤ (k:ℝ)^(1+a ξ+p+15*η ξ) := by
  let u := 1+a ξ+p+12*η ξ
  have pin : (N:ℝ) ≤ (k:ℝ)^u :=
    pins.trans (g.large.mono (by unfold u; linarith only [h.xlo,h.plo,g.large.eta_pos]))
  have res : (W:ℝ) ≤ (k:ℝ)^u := h.reserve
  refine (show (W:ℝ) + N ≤ 2 * (k:ℝ)^u by linarith only [pin,res]).trans ?_
  exact g.large.jump (by norm_num) (by unfold u margin; linarith only [g.large.eta_pos])

theorem prefix_count (pick : PickScale ξ k J C) (arm : ArmScale ξ k J e)
    {m w g : ℕ} (hn : n ≤ k^3) (few : N ≤ 36 * (Nat.log 2 n + 1)^3 * m)
    (hc : 6 ≤ c) (width : w / g ≤ 200) :
    N * (2*(w/g)+3+2*(3*J)) ≤ m * logK k ^ c := by
  have coeff : 2*(w/g)+3+2*(3*J) ≤ logK k ^ 2 := by
    have big := pick.log
    have dep := arm.depth
    nlinarith only [big,dep,width]
  exact pick.pool_blocks hn few (Nat.mul_comm _ _).le (by omega)
    (coeff.trans (Nat.pow_le_pow_right (ArmScale.log_pos k) (by omega)))

theorem ban_count (pick : PickScale ξ k J C)
    {m pre : ℕ} (hn : n ≤ k^3) (supply : (k:ℝ)^(1-η ξ/1000) ≤ s)
    (cost : pre * logK k^(3*c+3) ≤ s) :
    m * (pickBudget ξ k * logK n) + m * pre ≤ m * s / 1000 := by
  have first : 2000 * (pickBudget ξ k * logK n) ≤ s :=
    pick.private_cost hn le_rfl le_rfl supply
  have unit : 2000 ≤ logK k^(3*c+3) :=
    pick.log.trans ((pow_one _).symm.le.trans
      (Nat.pow_le_pow_right (ArmScale.log_pos k) (by omega)))
  have second := (Nat.mul_le_mul_left pre unit).trans cost
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
  rw [← Nat.mul_add,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  linarith only [first,second]

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
  {good old : Finset ℕ} {w g : ℕ} {sz : ℕ → ℕ}

theorem Supply.density (q : Next.Setup t F D R good old d w g J sz)
    (h : Supply ξ x p k (Fintype.card V) d good.card old.card R.card)
    (rates : Density.Rates ξ k scale J) :
    Density.Bounds ξ x p k scale t.p.length d good q.fixed := by
  have track : t.p.length ≤ Fintype.card V := by
    have := t.card
    have := card_le_univ P
    omega
  refine rates ⟨h.xlo,by linarith only [h.plo,h.hi],h.plo,h.hi,
    (Nat.cast_le.mpr track).trans h.order,h.low,?_,?_,h.upper,?_⟩
  · intro i hi
    exact mem_Iic.mpr ((Nat.le_add_right i w).trans (q.toInput.bound hi))
  · intro i hi j hj ne
    have := q.spaced i hi j hj ne
    omega
  · have raw : (q.fixed.card:ℝ) ≤ (old.card:ℝ) + 3 * J * good.card := by
      exact_mod_cast q.fixed_card
    let t := (k:ℝ)^(p+1/10)
    have carry : (old.card:ℝ) ≤ t := h.old
    have pos : 0 ≤ t := rpow_nonneg (by positivity) _
    have nj : (0:ℝ) ≤ J := Nat.cast_nonneg _
    have ny : (0:ℝ) ≤ good.card := Nat.cast_nonneg _
    change (q.fixed.card:ℝ) ≤ 12*((J:ℝ)+1) * (1+(good.card:ℝ)+t)
    linarith only [raw,carry,pos,nj,ny,mul_nonneg nj ny,mul_nonneg nj pos]

end LargeTransversals.Upper.Search.ClockBill

end

end

section

noncomputable section

/-!
# Numerical conclusion for a selected positive generation

The retained rows, occupied blocks, private obstacles, and protected
prefixes are all measured on the concrete `Next.Setup.rates` data.
-/

namespace LargeTransversals.Upper.Search.ClockBill

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {P D R : Finset V} {F : Set (Finset V)} {σ : ℕ} {t : Track G P σ}
    {good old : Finset ℕ} {ξ x p : ℝ} {k c d scale J C e factor : ℕ}
    {sector : ℕ → ℕ}

theorem Scale.next (g : Scale ξ k c)
    (q : Next.Setup t F D R good old d (d/scale) (d/(100*scale)) J (levelCost k J e))
    (sel : q.Pick sector (Fintype.card V) (pickRadix ξ k) (horizon ξ p k) (pickBudget ξ k))
    (source : Supply ξ x p k (Fintype.card V) d good.card old.card R.card)
    (pick : PickScale ξ k J C) (arm : ArmScale ξ k J e)
    (density : Density.Rates ξ k scale J) (hscale : 0 < scale)
    (hc : 6 ≤ c) (he : 3*c+4 ≤ e) (hfactor : factor ≤ logK k^c) :
    Report ξ x p k c (levelCost k J e sel.j) (q.rates sel (limit ξ x p k) factor) := by
  have hn := g.cube source.order
  have hd := source.density q density
  have width := Density.short_width hscale hd.wide rfl
  have keys : ((sel.Y.card * (pickBudget ξ k * logK (Fintype.card V)) : ℕ):ℝ) ≤
      (sel.Y.card:ℝ) * (k:ℝ)^(1 - α₀ ξ/2) :=
    pick.total_obstacles hn le_rfl le_rfl
  have pref := arm.prefix_budget he sel.level.1 sel.level.2
  have lab : (sel.Y.card:ℝ) ≤ good.card :=
    Nat.cast_le.mpr (card_le_card (sel.sub.trans sel.inside))
  refine report g ?_ (lab.trans hd.labels) hd.sparse
  refine ⟨source.xlo,source.plo,source.hi,source.order,rfl,rfl,
    g.next_rows hn sel.many source.mass,lab.trans source.upper,arm.supply sel.j,
    hd.blocks,hd.stations,hfactor,keys,?_,ban_count pick hn (arm.supply sel.j) pref,
    prefix_count pick arm hn sel.few hc width,pref⟩
  change ((R.card + q.fixed.card + sel.Y.card * (pickBudget ξ k * logK (Fintype.card V)) : ℕ):ℝ)
    ≤ (k:ℝ)^(1 + a ξ + p + 15*η ξ) + (sel.Y.card:ℝ) * (k:ℝ)^(1 - α₀ ξ/2)
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (source.wall g hd.stations) keys

/-- All inputs to the finite slicing theorem, excluding the geometric
search and the arrival-count estimate themselves. -/
theorem Scale.next_packet (g : Scale ξ k c)
    (q : Next.Setup t F D R good old d (d/scale) (d/(100*scale)) J (levelCost k J e))
    (sel : q.Pick sector (Fintype.card V) (pickRadix ξ k) (horizon ξ p k) (pickBudget ξ k))
    (source : Supply ξ x p k (Fintype.card V) d good.card old.card R.card)
    (pick : PickScale ξ k J C) (arm : ArmScale ξ k J e)
    (density : Density.Rates ξ k scale J) (hscale : 0 < scale)
    (hc : 6 ≤ c) (he : 3*c+4 ≤ e) (hfactor : factor ≤ logK k^c) :
    let Z := limit ξ x p k
    let r := q.rates sel Z factor
    Report ξ x p k c (levelCost k J e sel.j) r ∧
      (q.data sel Z).Fits F r (d/scale) (3*J) ∧ (q.data sel Z).Outer r ∧
      Count.Budget (q.data sel Z).cfg F (q.data sel Z).barriers r :=
  ⟨g.next q sel source pick arm density hscale hc he hfactor,
    q.fits sel _ _ le_rfl,q.outer sel _ _,q.budget sel _ _ le_rfl⟩

end LargeTransversals.Upper.Search.ClockBill

end

end
