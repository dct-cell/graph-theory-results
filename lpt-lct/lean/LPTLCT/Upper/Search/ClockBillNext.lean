module

public import LPTLCT.Upper.Search.RestoreCables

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
