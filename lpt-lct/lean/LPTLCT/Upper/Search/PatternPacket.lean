module

public import LPTLCT.Upper.Search.ForbidContact

@[expose] public section

section

noncomputable section

/-!
# Separating full parent and gate cuts

The hypotheses on sectors compare only the roots. An intervening
overlap of two cuts would place a vertex in disjoint parent regions,
or in both a new issuing interval and the previous reservation.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena
open Inherit Pattern Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ} (c : Arena t D) {a y b u v j : ℕ}

theorem parent_before (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool) (lt : c.pos u < c.pos v) :
    (c.parentGap u).2 < (c.parentGap v).1 := by
  have ne : u ≠ v := fun e => lt.ne (congrArg c.pos e)
  by_contra! le
  exact disjoint_left.mp (c.S.separate _ hu _ hv ne)
    (c.parent_region hu (c.parent_valid hu).1.le le_rfl) (c.parent_region hv le lt.le)

theorem gate_before (hy : y ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J)
    (hu : u ∈ c.S.pool) (lt : y < c.pos u) :
    (c.gateGap j y).2 < (c.parentGap u).1 := by
  by_contra! le
  have hm : max y (c.parentGap u).1 ≤ (c.parentGap u).2 :=
    max_le lt.le (c.parent_valid hu).1.le
  have lim := c.limits hy hj ub
  have hw : max y (c.parentGap u).1 ≤ (c.win j y).hi :=
    max_le (lim.1.le.trans lim.2.1) (le.trans lim.2.1)
  exact c.land.off _ hy j hj ub _ (le_max_left _ _) hw
    (c.parent_old hu (le_max_right _ _) hm)

theorem parent_back (hu : u ∈ c.S.pool) :
    c.pos (c.parentGap u).2 = u := c.pos_pos (c.source_le hu)

theorem port_back (hu : u ∈ c.S.pool) :
    (c.S.band (c.pos (c.parentGap u).2)).port = c.pos (c.parentGap u).1 := by
  rw [c.parent_back hu]
  exact (c.pos_pos (c.port_le hu)).symm

theorem two_layout (hy : y ∈ c.good) (ha : a ∈ c.good) (ya : y < a)
    (diff : c.sector a ≠ c.sector y) (hj : 1 ≤ j) (ub : j ≤ c.J)
    (hu : u ∈ c.choices y) (hv : v ∈ c.choices a) :
    Splice.Layout t.p.length (Direct.two c.gatesFirst (c.gateGap j y) (c.gateGap j a)
      (c.parentGap u) (c.parentGap v)) := by
  have up := c.S.options _ hu
  have vp := c.S.options _ hv
  have ord := c.sec.apart y hy a ha ya diff.symm u hu v hv
  apply Direct.two_layout (c.gate_valid hy hj ub) (c.gate_valid ha hj ub)
    (c.parent_valid up) (c.parent_valid vp)
  split
  · rename_i h
    rw [ite_eq_left h] at ord
    exact ⟨c.gate_before hy hj ub up ord.1,ord.2.1,c.gate_before ha hj ub vp ord.2.2⟩
  · rename_i h
    rw [ite_eq_right h] at ord
    exact ⟨ord.1,c.gate_before hy hj ub vp ord.2.1,ord.2.2⟩

theorem three_layout (hy : y ∈ c.good) (ha : a ∈ c.good) (hb : b ∈ c.good)
    (ya : y < a) (ab : a < b) (same : c.sector a = c.sector y)
    (sb : c.sector b = c.sector y) (hj : 2 ≤ j) (ub : j ≤ c.J)
    (hu : u ∈ c.choices b) (hv : v ∈ c.choices a) (ne : u ≠ v) :
    ∃ oldFirst : Bool, Splice.Layout t.p.length
      (Direct.three c.gatesFirst oldFirst (c.faceGap j y) (c.gateGap j a)
        (c.gateGap (j-1) b) (c.parentGap u) (c.parentGap v)) := by
  have up := c.S.options _ hu
  have vp := c.S.options _ hv
  have different : c.pos u ≠ c.pos v := fun h =>
    ne ((c.pos_pos (c.source_le up)).symm.trans
      ((congrArg c.pos h).trans (c.pos_pos (c.source_le vp))))
  have order : ∃ oldFirst : Bool,
      if oldFirst then (c.parentGap u).2 < (c.parentGap v).1
      else (c.parentGap v).2 < (c.parentGap u).1 := by
    rcases lt_or_gt_of_ne different with h | h
    · exact ⟨true,c.parent_before up vp h⟩
    · exact ⟨false,c.parent_before vp up h⟩
  obtain ⟨oldFirst,ord⟩ := order
  have one : 1 ≤ j := by omega
  have prev : 1 ≤ j-1 := by omega
  have less : j-1 ≤ c.J := by omega
  refine ⟨oldFirst,Direct.three_layout (c.face_valid hy hj ub) (c.gate_valid ha one ub)
    (c.gate_valid hb prev less) (c.parent_valid up) (c.parent_valid vp) ?_ ord ?_⟩
  · exact ⟨(c.limits hy one ub).2.1.trans_lt (c.land.separate y hy a ha ya j one ub),
      (c.limits ha one ub).2.1.trans_lt (c.land.separate a ha b hb ab j one ub)⟩
  · split
    · rename_i h
      have first := c.sec.same b hb b hb rfl u hu
      have second := c.sec.same a ha b hb (same.trans sb.symm) v hv
      rw [ite_eq_left h] at first second
      exact ⟨c.gate_before hb prev less up first,c.gate_before hb prev less vp second⟩
    · rename_i h
      have first := c.sec.same b hb y hy sb u hu
      have second := c.sec.same a ha y hy same v hv
      rw [ite_eq_right h] at first second
      have lower := c.limits hy prev less
      have lt : y < (c.faceGap j y).1 := lower.1.trans_le lower.2.1
      exact ⟨first.trans lt,second.trans lt⟩

end LargeTransversals.Upper.Search.Forbid.Arena

end

end

section

noncomputable section

/-!
# Common construction of a packet with two distinct parents

All new cut endpoints lie outside the old reservation. The disjointness
of the parent regions then gives the complete list of immediate jobs.
The only other endpoints used in the exceptional set are the endpoints
of the actual cuts.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena
open Inherit Pattern Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ} (c : Arena t D) {u v j a d : ℕ} {E : Finset V}

/-- The literal new cuts in a packet. -/
structure Young (g : Direct.Gap) : Prop where
  small : g.2 - g.1 ≤ c.cap
  pins : g.1 ∈ c.fixed ∧ g.2 ∈ c.fixed
  away : c.line.p.getVert g.1 ∉ c.R ∧ c.line.p.getVert g.2 ∉ c.R

theorem young_gate (ha : a ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    c.Young (c.gateGap j a) :=
  ⟨c.gate_width ha hj ub,c.gate_fixed ha hj ub,c.gate_free ha hj ub⟩

theorem young_face (ha : a ∈ c.good) (hj : 2 ≤ j) (ub : j ≤ c.J) :
    c.Young (c.faceGap j a) :=
  ⟨c.face_width ha hj ub,c.face_fixed ha hj ub,c.face_free ha hj ub⟩

variable {L : List Direct.Gap} {cs : List Splice.Cut}

theorem clear_young (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool)
    (young : ∀ g ∈ L, c.Young g) :
    Direct.Free c.S c.rev L (c.parentGap u) (c.parentGap v) := by
  intro g hg q hq
  change q ∈ [c.pos (c.parentGap u).2,c.pos (c.parentGap v).2] at hq
  rw [c.parent_back hu,c.parent_back hv] at hq
  have qp : q ∈ c.S.pool := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hu
    · exact hv
  have avoid := (young _ hg).away
  exact ⟨fun h => avoid.1 (c.sec.held q qp h),fun h => avoid.2 (c.sec.held q qp h)⟩

theorem build_packet (x y : Direct.Gap) (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool)
    (ne : u ≠ v) (few : E.card ≤ 6) (len : 50*c.cap ≤ d)
    (layout : Splice.Layout t.p.length cs)
    (small : cs.length ≤ 5)
    (young : ∀ g ∈ L, c.Young g)
    (part : ∀ e ∈ cs, (e.lo,e.hi) ∈ L ∨ (e.lo,e.hi) = c.parentGap u ∨
      (e.lo,e.hi) = c.parentGap v)
    (exposed : ∀ q, Direct.Pos q (c.parentGap u).2 (c.parentGap v).2 →
      Splice.Exposed cs q 12)
    (gate : ∀ q, Direct.Pos q (c.parentGap u).2 (c.parentGap v).2 →
      Direct.Free c.S c.rev L (c.parentGap u) (c.parentGap v) →
      GateList c.S (fun i => c.pos (q i)) (flipSites c.rev t.p.length cs)
        (Direct.jobs c.rev t.p.length x y (c.parentGap u) (c.parentGap v))) :
    ∃ (uses : List Gate) (pos : Fin 2 → ℕ) (E' : Finset V),
      E ⊆ E' ∧ (∀ w ∈ uses, w.parent = u ∨ w.parent = v) ∧ c.Packet d L cs uses pos E' := by
  let left : Gate := ⟨6,u,c.pos x.1⟩
  let right : Gate := ⟨7,v,c.pos y.1⟩
  let uses := [left,right]
  have jobs_eq : Direct.jobs c.rev t.p.length x y (c.parentGap u) (c.parentGap v) = uses := by
    change [Gate.mk 6 (c.pos (c.parentGap u).2) (c.pos x.1),
      Gate.mk 7 (c.pos (c.parentGap v).2) (c.pos y.1)] = uses
    rw [c.parent_back hu,c.parent_back hv]
  have bound (e : Splice.Cut) (he : e ∈ cs) :
      e.hi-e.lo ≤ c.cap ∧ e.lo ∈ c.fixed ∧ e.hi ∈ c.fixed := by
    rcases part e he with early | ep | eq
    · exact ⟨(young _ early).small,(young _ early).pins⟩
    · obtain ⟨elo,ehi⟩ := Prod.mk.inj ep
      rw [elo,ehi]
      exact ⟨c.parent_width hu,c.parent_fixed hu⟩
    · obtain ⟨elo,ehi⟩ := Prod.mk.inj eq
      rw [elo,ehi]
      exact ⟨c.parent_width hv,c.parent_fixed hv⟩
  have diff : c.prev.rank (c.pos (c.parentGap u).2) ≠ c.prev.rank (c.pos (c.parentGap v).2) := by
    rw [c.parent_back hu,c.parent_back hv]
    exact fun h => ne (c.prev.distinct (c.S.sampled hu) (c.S.sampled hv) h)
  obtain ⟨q,order,rank⟩ := Direct.exists_pos (s := (c.parentGap u).2)
    (t := (c.parentGap v).2) (fun i => c.prev.rank (c.pos i)) diff
  have parent (i : Fin 2) : c.pos (q i) = u ∨ c.pos (q i) = v := by
    rcases order.either i with e | e
    · rw [e]
      exact Or.inl (c.parent_back hu)
    · rw [e]
      exact Or.inr (c.parent_back hv)
  have older := gate q order (c.clear_young hu hv young)
  rw [jobs_eq] at older
  let points := edgeSet t (flipSites c.rev t.p.length cs)
  have paid : (points ∪ E).card ≤ 100 := by
    have h : points.card ≤ 2*cs.length := by
      unfold points
      exact (edgeSet_card_le _ _).trans (by rw [flip_length])
    exact (card_union_le _ _).trans (by omega)
  have short (e : Splice.Cut) (he : e ∈ cs) := (bound e he).1
  have test := toTestWith (A := c.prev) c.rev layout (exposed _ order)
    (Or.inl rfl) (fun i => c.S.sampled (older.prior i)) rank
    (by omega) (fun e he => (Nat.mul_le_mul_left _ (short e he)).trans len)
    paid subset_union_left
  have first : left ∈ uses := List.mem_cons_self
  have last : right ∈ uses := List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨uses,fun i => c.pos (q i),points ∪ E,subset_union_right,?_,
    layout,test,older,rfl,?_,(fun e he => (bound e he).2),?_,?_⟩
  · intro w hw
    simp only [uses,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro i
    rcases parent i with h | h
    · exact ⟨_,first,h⟩
    · exact ⟨_,last,h⟩
  · intro e he
    rcases part e he with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨_,first,h⟩
    · exact Or.inr ⟨_,last,h⟩
  · exact (Splice.loss_le short).trans (Nat.mul_le_mul_right _ small)

end LargeTransversals.Upper.Search.Forbid.Arena

end

end

section

noncomputable section

/-!
# Physical packets for direct comparisons

In the three-gate test the parent of the older partner is assigned
the first parent letter. The shared gate has no parent in this test.
The cut there runs between the two facing ends of its two intervals.
-/

namespace LargeTransversals.Upper.Search.Forbid.Arena
open Inherit Pattern Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ} (c : Arena t D) {a y b u v j d : ℕ} {E : Finset V}

theorem two_packet (hy : y ∈ c.good) (ha : a ∈ c.good) (ya : y < a)
    (diff : c.sector a ≠ c.sector y) (hj : 1 ≤ j) (ub : j ≤ c.J)
    (hu : u ∈ c.choices y) (hv : v ∈ c.choices a)
    (ne : u ≠ v) (few : E.card ≤ 6) (len : 50*c.cap ≤ d) :
    ∃ (uses : List Gate) (pos : Fin 2 → ℕ) (E' : Finset V),
      E ⊆ E' ∧ (∀ w ∈ uses, w.parent = u ∨ w.parent = v) ∧
      c.Packet d [c.gateGap j y,c.gateGap j a]
        (Direct.two c.gatesFirst (c.gateGap j y) (c.gateGap j a)
          (c.parentGap u) (c.parentGap v)) uses pos E' := by
  have up := c.S.options _ hu
  have vp := c.S.options _ hv
  have layout := c.two_layout hy ha ya diff hj ub hu hv
  refine c.build_packet (c.gateGap j y) (c.gateGap j a) up vp ne few len layout (by simp)
    ?_ ?_ (fun _ h => Direct.two_exposed layout h) ?_
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · exact c.young_gate hy hj ub
    · exact c.young_gate ha hj ub
  · intro e he
    have parts := Direct.two_mem_gap he
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact or_assoc.mpr parts
  · intro q order free
    have hu' : c.pos (c.parentGap u).2 ∈ c.choices y := (c.parent_back up).symm ▸ hu
    have hv' : c.pos (c.parentGap v).2 ∈ c.choices a := (c.parent_back vp).symm ▸ hv
    exact Direct.two_gates c.S c.rev layout order hu' hv' (c.port_back up) (c.port_back vp) free

theorem three_packet (hy : y ∈ c.good) (ha : a ∈ c.good) (hb : b ∈ c.good)
    (ya : y < a) (ab : a < b) (same : c.sector a = c.sector y)
    (sb : c.sector b = c.sector y) (hj : 2 ≤ j) (ub : j ≤ c.J)
    (hu : u ∈ c.choices b) (hv : v ∈ c.choices a)
    (ne : u ≠ v) (few : E.card ≤ 6) (len : 50*c.cap ≤ d) :
    ∃ (oldFirst : Bool) (uses : List Gate) (pos : Fin 2 → ℕ) (E' : Finset V),
      E ⊆ E' ∧ (∀ w ∈ uses, w.parent = u ∨ w.parent = v) ∧
      c.Packet d [c.faceGap j y,c.gateGap j a,c.gateGap (j-1) b]
        (Direct.three c.gatesFirst oldFirst (c.faceGap j y) (c.gateGap j a)
          (c.gateGap (j-1) b) (c.parentGap u) (c.parentGap v)) uses pos E' := by
  have up := c.S.options _ hu
  have vp := c.S.options _ hv
  obtain ⟨oldFirst,layout⟩ := c.three_layout hy ha hb ya ab same sb hj ub hu hv ne
  refine ⟨oldFirst,c.build_packet (c.gateGap (j-1) b) (c.gateGap j a)
    up vp ne few len layout (by simp) ?_ ?_ (fun _ h => Direct.three_exposed layout h) ?_⟩
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact c.young_face hy hj ub
    · exact c.young_gate ha (by omega) ub
    · exact c.young_gate hb (by omega) (by omega)
  · intro e he
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using Direct.three_mem_gap he
  · intro q order free
    have hu' : c.pos (c.parentGap u).2 ∈ c.choices b := (c.parent_back up).symm ▸ hu
    have hv' : c.pos (c.parentGap v).2 ∈ c.choices a := (c.parent_back vp).symm ▸ hv
    exact Direct.three_gates c.S c.rev layout order hu' hv' (c.port_back up) (c.port_back vp) free

end LargeTransversals.Upper.Search.Forbid.Arena

end

end
