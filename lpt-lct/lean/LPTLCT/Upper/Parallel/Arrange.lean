module

public import LPTLCT.Upper.Parallel.Panels
public import LPTLCT.Upper.Sectors.Conflict
public import LPTLCT.Upper.Sectors.LandingPart2

@[expose] public section

section

noncomputable section

/-!
# Recovering the sites of actual ancestor choices

All columns at a layer belong to a fixed group of one partition.
The chain construction
chooses the parent used in each slot after the child permutation is
known. Containment in the fixed local family then proves the required
physical order on the base cycle.
-/

namespace LargeTransversals.Upper.Poly.Arrange
open Search Wiring Cube.Hull Cube.Arrange Finset Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
  {L : Ladder z M cap j fr group} {hj : 0 < j}
  {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
  {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
  {E : Finset V} {T : Top t} {top : Bool → Fin t → ℕ} {g h : Fin t → ℕ}

variable (P : Plan (Family.polyLocal L hj grp Y sub ne) T)

theorem choose (valid : ∀ b i, top b i ∈ Y b) (few : E.card ≤ 100) :
    Nonempty (L.Chains Y P.ix top P.π E) := by
  have roots (b i) : top b i ∈ fr.roots := by
    have mem := sub b (valid b i)
    rw [L.fiber_top] at mem
    exact (mem_filter.mp mem).1
  exact L.chains Y _ _ _ roots valid few P.le_three

variable (c : L.Chains Y P.ix top P.π E)

theorem chain_slots : P.Slots z.t.p.length c.lo c.hi (L.frame j).rank := by
  constructor
  · intro l b i
    obtain ⟨_,lt,hi,hn⟩ := c.range l b i
    exact ⟨lt,hi.trans hn⟩
  · intro l b i
    obtain ⟨a,_,d,_⟩ := c.range l b i
    obtain ⟨left,right⟩ := Family.poly_cover_local L hj grp Y sub ne (c.mem l b i)
    exact ⟨left.trans a,d.trans right⟩
  · intro l hl b i
    rw [c.bottom_lo l hl]
    exact Family.poly_rank_local L hj grp Y sub ne hl (c.mem l b i)

theorem chain_order (g : Fin t → ℕ) :
    StrictMono (fun m => (L.frame j).rank (Wiring.pos (low top g c.lo) P.r m)) :=
  P.mono top g (chain_slots P c)

theorem short (pos : 0 < cap) (small : ∀ i, T.has i = true → h i - g i ≤ cap) :
    ∀ x, Index.active P.O.has x → high top h c.hi x - low top g c.lo x ≤ cap := by
  intro x active
  cases x with
  | gate b i =>
    rw [low_gate P.depth,high_gate P.depth]
    omega
  | gap i =>
    rw [P.has] at active
    exact small i active
  | slot l b i =>
    have sub : (c.band l b i).hi - (c.band l b i).lo ≤ cap :=
      (L.layer l).short _ (c.eligible l b i)
    have h₁ := c.range l b i
    rw [low_slot,high_slot]
    omega

theorem fit
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E) :
    Cube.Replay.Fit z.t fr E P.O (low top g c.lo) (high top h c.hi) := by
  constructor
  · intro b i
    rw [low_gate P.depth,high_gate P.depth]
    exact gate b i
  · intro i hi
    rw [P.has] at hi
    exact gap i hi

end LargeTransversals.Upper.Poly.Arrange

end

end

section

noncomputable section

/-!
# Physical tests on one fixed-width ladder

Choose the two roles in one partition before selecting the actual
ancestor chains and their surviving jobs. Once the current, free
letters have been resolved, replay of all older jobs contradicts
the length of the original member.
-/

namespace LargeTransversals.Upper.Cube.Arrange
open Search Wiring Hull Finset Inherit

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {M cap j t : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
  {L : Poly.Ladder z M cap j fr group} {hj : 0 < j}
  {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
  {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
  {E : Finset V}

theorem PairPlan.polyExclude {T : Top t} {top : Bool → Fin t → ℕ} {g h : Fin t → ℕ}
    (P : PairPlan (Family.polyLocal L hj grp Y sub ne) T)
    (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap)
    (fits : T.Fits z.t.p.length top g h)
    (valid : ∀ b i, top b i ∈ Y b)
    (few : E.card ≤ 100)
    (short : ∀ i, T.has i = true → h i - g i ≤ cap)
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E)
    (run : ∀ s u : Fin j → Bool → Fin t → ℕ,
      let lo := low top g s
      let hi := high top h u
      ∀ (R : Replay.Data z lo hi P.π P.r fr E cap),
        FreePorts (cuts P.O lo hi P.w) P.O lo hi P.f →
        ∀ {v : V ⊕ ℕ} {p : (Splice.Over G).Walk v v},
          Opening.Circuit R P.O P.w p → Opening.Replayed R p) : False := by
  obtain ⟨c⟩ := Poly.Arrange.choose P.toPlan valid few
  obtain ⟨wired,parents,free,marks⟩ := P.closed fits (Poly.Arrange.chain_slots P.toPlan c)
  let R := c.replay P.r g h (Poly.Arrange.chain_order P.toPlan c g)
  exact R.exclude_top P.toPlan.pos P.toPlan.le_three (Poly.Arrange.fit P.toPlan c gate gap)
    wired parents marks depth charge pos (Poly.Arrange.short P.toPlan c pos short)
    (fun trial => run c.lo c.hi R free trial)

theorem TerminalPlan.polyExclude {T : Top 2} {top : Bool → Fin 2 → ℕ} {g h : Fin 2 → ℕ}
    (P : TerminalPlan (Family.polyLocal L hj grp Y sub ne) T)
    (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap)
    (fits : T.Fits z.t.p.length top g h)
    (valid : ∀ b i, top b i ∈ Y b)
    (few : E.card ≤ 100)
    (short : ∀ i, T.has i = true → h i - g i ≤ cap)
    (gate : ∀ b i, z.t.p.getVert (top b i - 1) ∉ region fr E ∧
      z.t.p.getVert (top b i) ∉ region fr E)
    (gap : ∀ i, T.has i = true → z.t.p.getVert (g i) ∉ region fr E ∧
      z.t.p.getVert (h i) ∉ region fr E)
    (run : ∀ s u : Fin j → Bool → Fin 2 → ℕ,
      let lo := low top g s
      let hi := high top h u
      ∀ (R : Replay.Data z lo hi P.π P.r fr E cap),
        TerminalPorts (cuts P.O lo hi P.w) lo hi P.a →
        ∀ {v : V ⊕ ℕ} {p : (Splice.Over G).Walk v v},
          Opening.Circuit R P.O P.w p → Opening.Replayed R p) : False := by
  obtain ⟨c⟩ := Poly.Arrange.choose P.toPlan valid few
  obtain ⟨wired,parents,free,marks⟩ := P.closed fits (Poly.Arrange.chain_slots P.toPlan c)
  let R := c.replay P.r g h (Poly.Arrange.chain_order P.toPlan c g)
  exact R.exclude_top P.toPlan.pos P.toPlan.le_three (Poly.Arrange.fit P.toPlan c gate gap)
    wired parents marks depth charge pos (Poly.Arrange.short P.toPlan c pos short)
    (fun trial => run c.lo c.hi R free trial)

end LargeTransversals.Upper.Cube.Arrange

end

end

section

noncomputable section

/-!
# Physical sites of a three-pair test within one partition

Take the ancestor hulls of just the six proposed gates. Each endpoint
of such a hull is an endpoint of an actual ancestor band. The obstacle
at a current gate consists of its two unreserved positions.
-/

namespace LargeTransversals.Upper.Cube.Conflict.Stage
open Search Inherit Hull Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {group : ℕ → ℕ}
    {q : Joint.Data z.t.reverse} (c : Stage z fr group q cap)
    (L : Poly.Ladder z M cap j fr group) (C : Three q) (hj : 0 < j)

include c in
theorem polyCovered (b : Bool) : labels C b ⊆ L.fiber 0 (role C b) := by
  rw [L.fiber_top]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  have m := C.pick_mem b i
  exact mem_filter.mpr ⟨c.roots _ m,(c.groups _ m).symm.trans (C.pick_group b i 0)⟩

def polySlots (c : Stage z fr group q cap) (L : Poly.Ladder z M cap j fr group)
    (C : Three q) (hj : 0 < j) : Family j (Poly.slotCount M) :=
  Family.polyLocal L hj (role C) (labels C) (c.polyCovered L C) (active C)

theorem polyThin :
    Thin (c.polySlots L C hj) (C.top c.valid z.t.p.length (reflected z)).obstacles := by
  apply thin_of_endpoints
  intro o ho l b i
  have any (p : ℕ) (hp : p ∈ L.localOptions l (labels C b) i) :
      ((L.layer l).band p).span z.t ⊆ fr.reserve := by
    have eligible := L.eligible (L.local_sub l (c.polyCovered L C b) i hp)
    have inc := L.reserve_sub (Nat.zero_le _) l.isLt.le
    rw [L.top] at inc
    exact ((L.layer l).held p eligible).trans (((L.layer l).enlarge p eligible).trans inc)
  obtain ⟨p,hp,ep⟩ :=
    Family.poly_lo_local L hj (role C) (labels C) (c.polyCovered L C) (active C) l b i
  obtain ⟨u,hu,eu⟩ :=
    Family.poly_hi_local L hj (role C) (labels C) (c.polyCovered L C) (active C) l b i
  have le (b : Band) : b.lo ≤ b.hi := (min_le_left _ _).trans (le_max_left _ _)
  unfold polySlots
  rw [ep,eu]
  exact ⟨c.off_obstacle C o ho _ (any p hp (z.t.mem_span.mpr ⟨_,le_rfl,le _,rfl⟩)),
    c.off_obstacle C o ho _ (any u hu (z.t.mem_span.mpr ⟨_,le _,le_rfl,rfl⟩))⟩

/-- Any admissible choice of strips for these six gates rules out the
encounters. Compatibility is used only to produce such strips. -/
theorem polyReject (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pick : Pick (c.polySlots L C hj) (C.top c.valid z.t.p.length (reflected z)).obstacles) :
    False := by
  obtain ⟨n,s,⟨plan⟩⟩ := Arrange.parity _ hj pick
  have fits := C.top_fits c.valid z.t.p.length (reflected z) s (fun _ => 0) (fun _ => 0)
  have pos : 0 < cap := by have := c.time; omega
  have limit : C.exceptions.card ≤ 100 := C.few.trans (by decide)
  unfold polySlots at plan
  apply plan.polyExclude depth charge pos fits (fun b i => top_mem C b (s i)) limit
    (fun _ _ => Nat.zero_le _) (c.gate C s) (fun _ bad => (Bool.false_ne_true bad).elim)
  intro lower upper lo hi R ports v p circuit
  apply Opening.direct circuit (s := s) (C := C) _ ports
  refine ⟨c.valid,c.cycle,c.free,c.width,c.time,c.reserved,C.cover,hj,?_,?_,?_⟩
  · intro i
    rw [plan.has]
    rfl
  · intro b i
    dsimp only [lo]
    rw [Arrange.low_gate hj]
    change z.t.p.length - C.pick b (s i) - 1 = z.t.p.length - (C.pick b (s i) + 1)
    exact Nat.sub_sub _ _ _
  · intro b i
    dsimp only [hi]
    rw [Arrange.high_gate hj]
    rfl

end LargeTransversals.Upper.Cube.Conflict.Stage

end

end

section

noncomputable section

/-!
# Direct comparisons for two compatible groups

Compatibility is only requested for the two groups appearing in the
three witnesses. The same partition is used for all the earlier layers.
-/

namespace LargeTransversals.Upper.Cube.Conflict
open Search Inherit Hull Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M cap j : ℕ} {fr : Frame z.t} {A : Poly.Panel j}
    {q : Joint.Data z.t.reverse}

theorem Stage.polyProhibit (c : Stage z fr A.group q cap)
    (L : Poly.Ladder z M cap j fr A.group) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (zn : Poly.Zoned A L) (C : Three q)
    (ok : A.Compatible (q.group (C.left 0)) (q.group (C.right 0))) : False := by
  let T := C.top c.valid z.t.p.length (Stage.reflected z)
  obtain ⟨p⟩ := zn.pick_local hj (Stage.role C) (Stage.labels C)
    (c.polyCovered L C) (Stage.active C) ok T.obstacles T.small (c.polyThin L C hj)
  exact c.polyReject L C hj depth charge p

theorem polyNoThree (L : Poly.Ladder z M cap j fr A.group)
    (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (valid : q.Valid) (cyc : q.D = z.d.support.toFinset)
    (roots : ∀ i ∈ q.labels, z.t.p.length - i ∈ fr.roots)
    (groups : ∀ i ∈ q.labels, q.group i = A.group (z.t.p.length-i))
    (free : ∀ i ∈ q.labels, Disjoint (q.I i) fr.reserve)
    (width : ∀ i ∈ q.labels, (q.W i).width ≤ cap)
    (time : 2*q.g + 10 ≤ cap) (reserved : fr.reserve ⊆ q.wall)
    (zn : Poly.Zoned A L) (C : Three q)
    (ok : A.Compatible (q.group (C.left 0)) (q.group (C.right 0))) : False :=
  Stage.polyProhibit ⟨valid,cyc,roots,groups,free,width,time,reserved⟩ L hj depth charge zn C ok

end LargeTransversals.Upper.Cube.Conflict

end

end

section

noncomputable section

/-!
# The three reversible contacts of an assigned pair of groups

Each raw group in this partition has a fixed ladder of ancestor
columns. Their endpoints are stationary, so the actual top starts and
the full span of each pair of possible contacts are admissible obstacles.
-/

namespace LargeTransversals.Upper.Cube.Land.Three

open SimpleGraph Finset Search Inherit Wiring Terminal Hull

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t}
    {E : Table} {group role target left : ℕ → ℕ} {g : ℕ}
    (C : Three E group target left z.t.p.length g)

theorem polyGroupSub (L : Poly.Ladder z M cap j fr role) (roots : labels E ⊆ fr.roots)
    (agree : ∀ y ∈ labels E, group y = role y) (b) :
    C.people b ⊆ L.fiber 0 (C.familyName role b) := by
  rw [L.fiber_top]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨roots (C.valid b i),
    ((agree _ (C.valid b i)).symm.trans (C.grouped _ _ 0)).trans (agree _ (C.valid b 0))⟩

private theorem anchor (L : Poly.Ladder z M cap j fr role) {l : Fin j} {b : ℕ}
    {Y : Finset ℕ} {i : Fin (Poly.slotCount M)} {p : ℕ} (sub : Y ⊆ L.fiber 0 b)
    (hp : p ∈ L.localOptions l Y i) : (L.layer l).band p ∈ fr.anchors := by
  have incl := L.fixed_sub (Nat.zero_le _) l.isLt.le
  rw [L.top] at incl
  exact incl ((L.layer l).fixed _ (L.eligible (L.local_sub l sub i hp)))

theorem polyThin (L : Poly.Ladder z M cap j fr role) (hj : 0 < j)
    (r : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (r.band y).points = Icc (left y) y)
    (ord : Monotone target) (pinned : Reserve.Anchored fr)
    (anchors : ∀ B ∈ fr.anchors, ∀ v ∈ B.cuts, ∀ x ∈ points E, target x ≠ target v)
    {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
    (sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)) (ne : ∀ b, (Y b).Nonempty) :
    Thin (Family.polyLocal L hj grp Y sub ne) C.top.obstacles := by
  apply thin_of_endpoints
  intro o ho l b i
  obtain ⟨p,hp,lp⟩ := Family.poly_lo_local L hj grp Y sub ne l b i
  obtain ⟨q,hq,hq'⟩ := Family.poly_hi_local L hj grp Y sub ne l b i
  rw [lp,hq']
  have free (B) (hB : B ∈ fr.anchors) (x : ℕ) (hx : x ∈ B.cuts) : ¬ o.Has x :=
    C.avoids ord (anchors B hB x hx)
      (fun _ hy => r.old_outside eq hy (pinned B hB x hx).2) o ho
  exact ⟨free _ (anchor L (sub b) hp) _ (Forbid.Arena.endpoints _).1,
    free _ (anchor L (sub b) hq) _ (Forbid.Arena.endpoints _).2⟩

/-- The landing marks are specified only after the assignments have been
chosen. The parents can avoid all of these marks simultaneously. -/
theorem polyReject (L : Poly.Ladder z M cap j fr role) (hj : 0 < j)
    (R : Resources z j cap fr E)
    (eq : ∀ y ∈ labels E, (R.band y).points = Icc (left y) y)
    (depth : j ≤ M) (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : g ≤ cap)
    {grp : Bool → ℕ} {Y : Bool → Finset ℕ}
    {sub : ∀ b, Y b ⊆ L.fiber 0 (grp b)} {ne : ∀ b, (Y b).Nonempty}
    (pick : Pick (Family.polyLocal L hj grp Y sub ne) C.top.obstacles)
    (live : ∀ b i, C.gate b i ∈ Y b) : False := by
  obtain ⟨t,s,⟨P⟩⟩ := Arrange.parity C.top hj pick
  have ft := C.fits s P.f
  have full (i) : P.O.has i = true := by rw [P.has]; exact C.all (s i)
  have le : t ≤ 3 := P.toPlan.le_three
  apply P.polyExclude depth charge pos ft (fun b i => live b (s i)) (C.few s P.f le)
    (fun i _ => (C.width (s i) (P.f i)).trans short)
    (fun b i => R.uncut hj (C.valid b (s i)) _)
    (fun i _ => C.clear s P.f fr i)
  intro u v
  dsimp only
  intro h ports w p circuit
  apply Opening.gaps circuit (C.landings s P.f R eq le full u v) hj ports
  exact C.incident s P.f full (fun _ => rfl) (fun _ => rfl)

end LargeTransversals.Upper.Cube.Land.Three

end

end

section

noncomputable section

/-!
# Reversible landing tests for two compatible groups

Only the pair of groups selected in this partition has to be compatible.
The rank comparison and the choice of a smaller test are entirely
internal to the two roles of this triple.
-/

namespace LargeTransversals.Upper.Cube.Land
open Search Inherit Terminal Hull Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {z : Arms G F X 0 a} {M j cap : ℕ} {fr : Frame z.t} {A : Poly.Panel j}
    {E : Table} {group target left : ℕ → ℕ} {g : ℕ}

theorem Three.polyExclude (C : Three E group target left z.t.p.length g)
    (r : Resources z j cap fr E)
    (L : Poly.Ladder z M cap j fr A.group) (hj : 0 < j) (depth : j ≤ M)
    (charge : 4*((z.hi-z.lo)+12*M*cap+12*cap) < z.d.length)
    (pos : 0 < cap) (short : g ≤ cap)
    (agree : ∀ y ∈ labels E, group y = A.group y)
    (eq : ∀ y ∈ labels E, (r.band y).points = Icc (left y) y)
    (ord : Monotone target) (pinned : Reserve.Anchored fr)
    (anchors : ∀ B ∈ fr.anchors, ∀ v ∈ B.cuts, ∀ x ∈ points E, target x ≠ target v)
    (zn : Poly.Zoned A L)
    (ok : A.Compatible (group (C.gate false 0)) (group (C.gate true 0))) : False := by
  have compatible : A.Compatible (C.familyName A.group false) (C.familyName A.group true) := by
    rw [agree _ (C.valid false 0),agree _ (C.valid true 0)] at ok
    exact ok
  have cover := C.polyGroupSub L r.roots agree
  have thin := C.polyThin L hj r eq ord pinned anchors cover C.people_ne
  obtain ⟨p⟩ := zn.pick_local hj (C.familyName A.group) C.people cover C.people_ne
    compatible C.top.obstacles C.top.small thin
  exact C.polyReject L hj r eq depth charge pos short p C.people_mem

end LargeTransversals.Upper.Cube.Land

end

end
