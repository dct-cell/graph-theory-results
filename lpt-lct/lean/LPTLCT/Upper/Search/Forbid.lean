module

public import LPTLCT.Upper.Search.RestoreFoot
public import LPTLCT.Upper.Search.PatternPacket

@[expose] public section

section

noncomputable section

/-!
# The two cuts at the common gate

In the direction of the new arms the order is y,a,b. At y only the
single edge between consecutive intervals is removed. Both intervals
are available for the histories, with opposite ends as ports.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ}

namespace Arena
variable (c : Arena t D)

structure Neighbor (j y a b : ℕ) (M : Mask V) : Prop where
  hy : y ∈ c.good
  ha : a ∈ c.good
  hb : b ∈ c.good
  ya : y < a
  ab : a < b
  hj : 2 ≤ j
  ub : j ≤ c.J
  prefixes : ∀ v ∈ [y,a,b], ∀ i, v ≤ i → i < (c.win j v).lo → i ∉ M.body

namespace Neighbor

variable {c : Arena t D} {j y a b T g : ℕ} {M : Mask V}
  (n : c.Neighbor j y a b M)

include n

theorem now : 1 ≤ j := by have := n.hj; omega
theorem before : 1 ≤ j-1 := by have := n.hj; omega
theorem past : j-1 ≤ c.J := (Nat.sub_le j 1).trans n.ub

theorem last_y : (c.win j y).hi < a :=
  c.land.separate y n.hy a n.ha n.ya j n.now n.ub

theorem last_a : (c.win j a).hi < b :=
  c.land.separate a n.ha b n.hb n.ab j n.now n.ub

theorem moving : b ∉ M.track (c.win j a) (c.win j y) := by
  rw [Mask.mem_track]
  rintro (h | h | h)
  · exact n.last_a.not_ge h.2
  · exact (n.last_y.trans n.ab).not_ge h.2
  · exact n.prefixes b (by simp) b le_rfl (c.limits n.hb n.now n.ub).1 h

theorem current_gaps :
    (c.win j a).avoids (c.threeNew j y a b) ∧ (c.win j y).avoids (c.threeNew j y a b) := by
  have := c.limits n.hy n.now n.ub
  have := c.limits n.ha n.now n.ub
  have := n.last_y
  have := n.last_a
  constructor <;> intro e he <;>
    simp only [threeNew,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> dsimp only [gateGap,faceGap] <;> omega

theorem old_gaps :
    (c.win (j-1) b).avoids (c.threeNew j y a b) ∧
    (c.win (j-1) y).avoids (c.threeNew j y a b) := by
  have := c.limits n.hy n.now n.ub
  have := c.limits n.ha n.now n.ub
  have := c.limits n.hb n.before n.past
  have := n.last_y
  have := n.last_a
  have := c.land.adjacent y n.hy j n.hj n.ub
  constructor <;> intro e he <;>
    simp only [threeNew,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> dsimp only [gateGap,faceGap] <;> omega

theorem guards :
    (∀ i, (c.win (j-1) b).contains i → i ∉ M.track (c.win j a) (c.win j y)) ∧
    (∀ i, (c.win (j-1) y).contains i → i ∉ M.track (c.win j a) (c.win j y)) := by
  have := c.limits n.hy n.before n.past
  have := c.limits n.hb n.before n.past
  have := c.limits n.ha n.now n.ub
  have := c.limits n.hy n.now n.ub
  have := c.land.adjacent y n.hy j n.hj n.ub
  have := c.land.adjacent b n.hb j n.hj n.ub
  have := n.last_y
  have := n.last_a
  constructor
  · intro i hi
    unfold Window.contains at hi
    rw [Mask.mem_track,Window.contains,Window.contains]
    rintro (h | h | h)
    · omega
    · omega
    · exact n.prefixes b (by simp) _ (by omega) (by omega) h
  · intro i hi
    unfold Window.contains at hi
    rw [Mask.mem_track,Window.contains,Window.contains]
    rintro (h | h | h)
    · omega
    · omega
    · exact n.prefixes y (by simp) _ (by omega) (by omega) h

theorem free : ∀ i ∈ M.body, ∀ e ∈ c.threeNew j y a b, i < e.1 ∨ e.2 ≤ i := by
  intro i hi e he
  have nothing (v : ℕ) (hv : v ∈ [y,a,b]) : i < v ∨ (c.win j v).lo ≤ i := by
    by_contra! ne
    exact n.prefixes _ hv _ ne.1 ne.2 hi
  simp only [threeNew,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · have := nothing y (by simp)
    have := c.limits n.hy n.before n.past
    dsimp only [faceGap]
    omega
  · exact nothing a (by simp)
  · have := nothing b (by simp)
    have := c.limits n.hb n.before n.past
    have := c.land.adjacent b n.hb j n.hj n.ub
    dsimp only [gateGap]
    omega

theorem visible {H : Finset V} {walls : ℕ → Prop}
    {u : V ⊕ ℕ} {p : (Over G).Walk u u}
    {U : Finset ℕ} {history : ℕ → Finset ℕ} {v : ℕ}
    (panel : Panel c.line D H walls c.fixed (c.threeNew j y a b) c.cap p)
    (test : c.Contact j a y M T g)
    (guard : Guard c.line H walls (c.win j a) (c.win j y) M)
    (load : Loaded c.line (c.win j a) (c.win j y) M T g
      (c.win j a).lo (c.win j y).lo 2 p)
    (delim : Delimited walls c.line.p.length
      (c.limitsFor history U a (c.win (j-1) y).hi v)) :
    Visible (rail c.line) (M.track (c.win j a) (c.win j y))
      (c.limitsFor history U a (c.win (j-1) y).hi v) b p := by
  refine panel.visible test.test.valid guard load delim n.current_gaps n.free ?_ n.moving
  intro e he
  simp only [threeNew,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl (mem_insert_of_mem (mem_insert_self _ _))
  · exact Or.inl (mem_insert_self _ _)
  · exact Or.inr rfl

end Neighbor
end Arena
end LargeTransversals.Upper.Search.Forbid

end

end

section

noncomputable section

/-!
# A direct connection in two different sectors

Opening the one current marker exposes the two issuing intervals. After
its resolution only immediate-parent and ancestor markers are left.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena

open SimpleGraph Finset Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {params : ArmParams}
  {z : Arms G F X 0 params} {c : Arena z.t z.d.support.toFinset}
  {m depth j T g Z B a y u v : ℕ} {history : ℕ → Finset ℕ}
  {M : Mask V} {E : Finset V} {uses : List Gate} {pos : Fin 2 → ℕ}

abbrev twoCuts {P D : Finset V} {σ : ℕ} {t : Track G P σ}
    (c : Arena t D) (j y a u v : ℕ) :=
  Direct.two c.gatesFirst (c.gateGap j y) (c.gateGap j a) (c.parentGap u) (c.parentGap v)

abbrev threeCuts {P D : Finset V} {σ : ℕ} {t : Track G P σ}
    (c : Arena t D) (j y a b u v : ℕ) (oldFirst : Bool) :=
  Direct.three c.gatesFirst oldFirst (c.faceGap j y) (c.gateGap j a)
    (c.gateGap (j-1) b) (c.parentGap u) (c.parentGap v)

/-- This is the two-root specialization of the ancestor theorem. -/
def Runs (z : Arms G F X 0 params) (c : Arena z.t z.d.support.toFinset)
    (m : ℕ) (history : ℕ → Finset ℕ) : Prop :=
  ∀ {L : List Direct.Gap} {cs : List Splice.Cut} {uses : List Gate} {pos : Fin 2 → ℕ}
    {E : Finset V}, c.Packet z.d.length L cs uses pos E →
    ∃ (selected : Finset Band) (s : V ⊕ ℕ) (p : (Over G).Walk s s),
      Trial z m c.cap c.prev pos (flipSites c.rev z.t.p.length cs) E
        (univ.biUnion fun i => history (pos i)) selected p

theorem runs_of_realization (real : Realization z m c.cap depth c.prev) :
    ∃ history : ℕ → Finset ℕ,
      (∀ x ∈ c.prev.roots, (history x).card ≤ footprintBound m depth) ∧ Runs z c m history := by
  obtain ⟨history,small,all⟩ := real
  exact ⟨history,small,fun pack => all pack.test⟩

theorem direct_false (run : Runs z c m history)
    (budget : Budget m c.cap T g Z B z.d.length (z.hi-z.lo) c.S.pool.card)
    (test : c.Contact j a y M T g) (ya : y < a)
    (pack : c.Packet z.d.length (c.twoNew j y a) (c.twoCuts j y a u v) uses pos E)
    (sub : c.fence M ⊆ E) (pair : ∀ w ∈ uses, w.parent = u ∨ w.parent = v)
    (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool)
    (first : Disjoint (c.S.area u) (c.fence M))
    (second : Disjoint (c.S.area v) (c.fence M)) : False := by
  obtain ⟨selected,s,p,trial⟩ := run pack
  have panel := pack.panel trial budget
  have guard := test.guard pack trial.sites (Subset.refl _) sub pair hu hv first second
  obtain ⟨aw,bw⟩ := test.widths
  obtain ⟨ag,bg⟩ := test.direct ya
  have l : port (c.twoCuts j y a u v) 0 (c.win j a).lo :=
    Direct.two_zero.mpr (Or.inr rfl)
  have r : port (c.twoCuts j y a u v) 0 (c.win j y).lo :=
    Direct.two_zero.mpr (Or.inl rfl)
  have loaded := panel.load test.test.valid test.allowed guard budget.time
    (Or.inl rfl) (Or.inl rfl) aw bw ag bg
    (trial.oriented_current (show 0 < 12 by decide) l)
    (trial.oriented_current (show 0 < 12 by decide) r)
  obtain ⟨_,_,_,act⟩ := test.test.apply_direct loaded
  have save := act.saved guard (by decide) (by decide) aw bw budget.time
  refine pack.exclude trial budget save (by omega) ?_
  intro i hi x cut mem
  have eq := Direct.two_wires hi cut
  subst i
  exact (act.markers _ mem).1 rfl

end LargeTransversals.Upper.Search.Forbid.Arena

end

end

section

noncomputable section

/-!
# Resolving both connections in the three-gate test

Resolve marker 2 using the plan fixed before the earlier partner was
chosen. The first resolution avoids the old issuing intervals. Its
actual sites are covered by W, which the old certificate avoids. Thus
marker 1 can next be resolved with all its requirements still valid.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena

open SimpleGraph Finset Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {params : ArmParams}
  {z : Arms G F X 0 params} {c : Arena z.t z.d.support.toFinset}
  {m j T g Z B a b y u v : ℕ} {history : ℕ → Finset ℕ}
  {M O : Mask V} {E W : Finset V} {uses : List Gate} {pos : Fin 2 → ℕ}
  {first : Bool} {U : Finset ℕ}

theorem triple_false (run : Runs z c m history)
    (budget : Budget m c.cap T g Z B z.d.length (z.hi-z.lo) c.S.pool.card)
    (now : c.Contact j a y M T g) (old : c.Contact (j-1) b y O T g)
    (n : c.Neighbor j y a b M)
    (plan : Protected c.line (c.win j a) (c.win j y) M T g
      (c.win j a).lo (c.win j y).lo 2 c.block c.S.pool
      (c.limitsFor history U a (c.win (j-1) y).hi) W)
    (free : Disjoint (O.used c.line.p) W)
    (pack : c.Packet z.d.length (c.threeNew j y a b) (c.threeCuts j y a b u v first) uses pos E)
    (sub : c.fence M ∪ c.fence O ⊆ E)
    (pair : ∀ w ∈ uses, w.parent = u ∨ w.parent = v)
    (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool) (mem : v ∈ U)
    (left : Disjoint (c.S.area u) (c.fence M ∪ c.fence O))
    (right : Disjoint (c.S.area v) (c.fence M ∪ c.fence O)) : False := by
  obtain ⟨selected,s,p,trial⟩ := run pack
  have panel := pack.panel trial budget
  have cur := now.guard pack trial.sites subset_union_left sub pair hu hv left right
  have prior := old.guard pack trial.sites subset_union_right sub pair hu hv left right
  obtain ⟨aw,yw⟩ := now.widths
  obtain ⟨bw,zw⟩ := old.widths
  obtain ⟨ag,yg⟩ := n.current_gaps
  obtain ⟨bg,zg⟩ := n.old_gaps
  have la : port (c.threeCuts j y a b u v first) 1 (c.win j a).lo :=
    Direct.three_one.mpr (Or.inr rfl)
  have ly : port (c.threeCuts j y a b u v first) 1 (c.win j y).lo :=
    Direct.three_one.mpr (Or.inl rfl)
  have lb : port (c.threeCuts j y a b u v first) 0 (c.win (j-1) b).lo :=
    Direct.three_zero.mpr (Or.inr rfl)
  have lz : port (c.threeCuts j y a b u v first) 0 (c.win (j-1) y).hi :=
    Direct.three_zero.mpr (Or.inl rfl)
  have current := panel.load now.test.valid now.allowed cur budget.time
    (Or.inl rfl) (Or.inl rfl) aw yw ag yg
    (trial.oriented_current (show 1 < 12 by decide) la)
    (trial.oriented_current (show 1 < 12 by decide) ly)
  have previous := panel.load old.test.valid old.allowed prior budget.time
    (Or.inl rfl) (Or.inr rfl) bw zw bg zg
    (trial.oriented_current (show 0 < 12 by decide) lb)
    (trial.oriented_current (show 0 < 12 by decide) lz)
  have borders := c.limitsFor_delimited history U a (c.win (j-1) y).hi pack pair mem trial.sites
  have seen := n.visible panel now cur current borders
  have fixed := c.land.station b (c.land.root _ n.hb)
    ((c.base_le n.hb n.now n.ub).trans c.length.ge)
  obtain ⟨sites,clear,_,q,one⟩ :=
    plan u hu b fixed n.last_a (n.last_y.trans n.ab) current seen
  have saved := one.saved cur (by decide) (by decide) aw yw budget.time
  have avail := previous.after one (by decide) old.test.valid (free.mono_right clear)
    n.guards.1 n.guards.2 (by
      have := panel.long
      have := saved.cost
      have := budget.time
      omega)
  obtain ⟨_,_,_,two⟩ := old.test.apply_direct avail
  have saved' := two.saved prior (by decide) (by decide) bw zw budget.time
  refine pack.exclude trial budget (saved.trans saved') (by omega) ?_
  intro i hi x cut xmem
  rcases Direct.three_wires hi cut with rfl | rfl
  · exact (two.markers _ xmem).1 rfl
  exact (one.markers _ (two.markers _ xmem).2).1 rfl

end LargeTransversals.Upper.Search.Forbid.Arena

end

end

section

noncomputable section

/-!
# Excluding a connection from the chosen level

A fixed list of twenty alternatives is chosen for the new partner.
The simultaneous obstacle bound is established before the old partner
and its history are selected. Only then are the two actual parents
chosen, avoiding all exceptional owners.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena
open SimpleGraph Finset Inherit Pattern

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {params : ArmParams}
  {z : Arms G F X 0 params} {c : Arena z.t z.d.support.toFinset}
  {m depth j T g Z B a y n growth : ℕ} {history : ℕ → Finset ℕ}
  {M : Mask V}

theorem across (run : Runs z c m history)
    (budget : Budget m c.cap T g Z B z.d.length (z.hi-z.lo) c.S.pool.card)
    (test : c.Contact j a y M T g) (ya : y < a) (diff : c.sector a ≠ c.sector y) :
    False := by
  have few : (c.fence M).card ≤ 6 := test.few.trans (by decide)
  obtain ⟨u,hu,v,hv,ne,left,right⟩ := two_parents c.S (Subset.refl _)
    (c.sec.choices _ test.right) (c.sec.choices _ test.left) few
  obtain ⟨uses,pos,E,sub,pair,pack⟩ := c.two_packet test.right test.left ya diff
    test.level test.limit hu hv ne few budget.narrow
  exact direct_false run budget test ya pack sub pair
    (c.S.options _ hu) (c.S.options _ hv) left right

theorem within (run : Runs z c m history)
    (depth_le : depth ≤ m)
    (small : ∀ x ∈ c.prev.roots, (history x).card ≤ footprintBound m depth)
    (budget : Budget m c.cap T g Z B z.d.length (z.hi-z.lo) c.S.pool.card)
    (sel : Selection c.good c.sector (c.cert T g) n growth c.J B)
    (ha : a ∈ sel.Y) (hy : y ∈ sel.Y)
    (test : c.Contact sel.j a y M T g) (ya : y < a) (same : c.sector a = c.sector y)
    (clear : Disjoint (M.used c.line.p) (sel.S a ∪ sel.S y))
    (size : (M.body.image c.block).card ≤ 2*(Z+1)+1)
    (out : AvoidPrefixes (c.win sel.j) sel.pool a y M) :
    False := by
  have common : c.cert T g sel.j a y (sel.S y) :=
    ⟨M,test.test,test.allowed,clear.mono_right subset_union_right⟩
  obtain ⟨step,robust⟩ := sel.resolve _ ha _ hy ya same common
  obtain ⟨U,sub,few⟩ := exists_subset_card_eq (c.sec.choices _ test.left)
  have U_pool := sub.trans (c.S.options _)
  let h := (c.win (sel.j-1) y).hi
  obtain ⟨W,card,plan⟩ := test.test.protect c.land.convex size
    (c.win sel.j a).lo (c.win sel.j y).lo 2 c.S.pool (c.limitsFor history U a h)
    (maxFixed m) (c.limitsFor_size history U a h depth_le small U_pool few)
  obtain ⟨e,ea,ey,safe⟩ := out
  obtain ⟨b,hb,ab,sb,ne,O,cable,admissible,free⟩ :=
    robust W (card.trans budget.branch) e
  have earlier : c.Contact (sel.j-1) b y O T g :=
    ⟨sel.inside hb,test.right,by omega,(Nat.sub_le _ _).trans test.limit,cable,admissible⟩
  have shape : c.Neighbor sel.j y a b M := by
    refine ⟨test.right,test.left,sel.inside hb,ya,ab,step,test.limit,?_⟩
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact safe _ (sel.sub hy) ey.symm
    · exact safe _ (sel.sub ha) ea.symm
    · exact safe _ hb ne
  have bound : (c.fence M ∪ c.fence O).card ≤ 6 :=
    (card_union_le _ _).trans (Nat.add_le_add test.few earlier.few)
  obtain ⟨v,hv,u,hu,vu,right,left⟩ := two_parents c.S sub few.ge
    (c.sec.choices _ earlier.left) bound
  obtain ⟨first,uses,pos,E,good,pair,pack⟩ := c.three_packet test.right test.left
    earlier.left ya ab same sb step test.limit hu (sub hv) vu.symm bound budget.narrow
  exact triple_false run budget test earlier shape plan free pack good pair
    (c.S.options _ hu) (U_pool hv) hv left right

theorem exclude (real : Realization z m c.cap depth c.prev)
    (depth_le : depth ≤ m)
    (budget : Budget m c.cap T g Z B z.d.length (z.hi-z.lo) c.S.pool.card)
    (sel : Selection c.good c.sector (c.cert T g) n growth c.J B) :
    Exclusion c.line sel.Y (c.win sel.j) sel.pool sel.S z.d.support.toFinset c.R
      c.fixed c.block T g Z 3 := by
  obtain ⟨history,small,run⟩ := runs_of_realization (c:=c) real
  have forbid {a y : ℕ} (ha : a ∈ sel.Y) (hy : y ∈ sel.Y) (ya : y < a)
      (M : Mask V) (event : Forbid.Test c.line.p (c.win sel.j a) (c.win sel.j y) M T g)
      (allowed : Allowed c.line.p z.d.support.toFinset c.R c.fixed c.block 3 M)
      (clear : Disjoint (M.used c.line.p) (sel.S a ∪ sel.S y))
      (size : (M.body.image c.block).card ≤ 2*(Z+1)+1)
      (out : AvoidPrefixes (c.win sel.j) sel.pool a y M) : False := by
    have hit : c.Contact sel.j a y M T g :=
      ⟨sel.inside (sel.sub ha),sel.inside (sel.sub hy),sel.level.1,sel.level.2,event,allowed⟩
    by_cases same : c.sector a = c.sector y
    · exact within run depth_le small budget sel ha hy hit ya same clear size out
    exact across run budget hit ya same
  intro a ha y hy ne M event allowed clear size out
  rcases lt_or_gt_of_ne ne with h | h
  · rw [union_comm] at clear
    exact forbid hy ha h M event.swap allowed clear size out.swap
  exact forbid ha hy h M event allowed clear size out

end LargeTransversals.Upper.Search.Forbid.Arena

end

end

section

/-!
# Robust exclusion of connections at every later search

The only input about earlier generations is their realization theorem.
After fixing the simultaneous obstacle set for the current conflict,
an older certificate can be selected against that one set and a single
excluded partner. Its history is used exactly once.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {M cap j J T g Z B n growth : ℕ} {rev gatesFirst : Bool}
  {R : Finset V} {good fixed : Finset ℕ} {win : ℕ → ℕ → Window}
  {block sector : ℕ → ℕ}

theorem exclusion (z : Arms G F X 0 a) (A : Frame z.t)
    (S : Supply z.t A z.d.support.toFinset cap)
    (real : Realization z M cap j A) (depth : j ≤ M)
    (land : Land (oriented z.t rev) R good fixed win block cap J)
    (sec : Sector S rev gatesFirst R good fixed sector)
    (budget : Budget M cap T g Z B z.d.length (z.hi-z.lo) S.pool.card)
    (sel : Selection good sector
      (certificates (oriented z.t rev) win z.d.support.toFinset R fixed block T g) n growth J B) :
    Exclusion (oriented z.t rev) sel.Y (win sel.j) sel.pool sel.S z.d.support.toFinset R
      fixed block T g Z 3 := by
  let scene : Arena z.t z.d.support.toFinset :=
    ⟨cap,A,S,rev,gatesFirst,R,good,fixed,sector,win,block,J,land,sec⟩
  exact Arena.exclude (c:=scene) real depth budget sel

theorem prohibition : Prohibition := by
  intro V inst fint G F X a M cap j J T g Z B n growth rev gatesFirst R good fixed
    win block sector z A S real depth land sec budget sel
  exact exclusion z A S real depth land sec budget sel

end LargeTransversals.Upper.Search.Forbid

end
