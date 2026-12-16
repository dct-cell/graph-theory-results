module

public import LPTLCT.Upper.Physical.Groups
public import LPTLCT.Upper.Physical.Walks

@[expose] public section

section

noncomputable section

/-! # Generating the rays at a level when no group can finish cheaply -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T u g cap : ℕ}
    {R : Search.Field G F D m s L} {P : LineFamily R b T} {i : Fin m} {S : Finset V}

lemma equal_Q {A E X : Finset V} {l : Link G A E} {r r' : ℕ}
    (p : RaySlice l F X r) (p' : RaySlice l F X r') (eq : r = r') : p.Q = p'.Q := by
  subst r'
  have e : p.start = p'.start :=
    le_antisymm (p'.start_anti p le_rfl) (p.start_anti p' le_rfl)
  rw [RaySlice.Q,RaySlice.Q,e]

namespace Bed

variable (B : Bed P i S u)

/-- Records for a single label. Cheap labels emit no rays. The bound on
the number of cheap labels is imposed separately on each group. -/
structure Output (B : Bed P i S u) (g : ℕ) (j : Fin b) where
  rays : Finset (Finset V)
  margin : Finset V
  degree : rays.card ≤ u*g
  full : j ∈ B.available → 4*(u*g) < h F (account P i S) (line P i j) → rays.card = u*g
  disjoint : (rays : Set (Finset V)).PairwiseDisjoint id
  heavy : ∀ H ∈ rays, u*g ≤ 4 * ∑ x ∈ H, P.rayWeights i x
  widen : ∀ H ∈ rays, B.frame.D j ⊆ margin ∧ margin ⊆ B.frame.line j ∧
    margin ⊆ B.frame.region ∧ ConnectedOn G margin ∧ h F (account P i S) margin ≤ 2*(u*g)
  trace : ∀ H ∈ rays, H ⊆ B.frame.region ∧ ConnectedOn G H ∧ H.card ≤ 2*(u*g) ∧
    ¬Disjoint H margin ∧ (g = 1 → ¬Disjoint H (B.frame.Q j))

lemma emit (conn : ∀ A ∈ F, ConnectedOn G A) (hg : 1 ≤ g) (j : Fin b) :
    Nonempty (B.Output g j) := by
  by_cases ready : j ∈ B.available ∧ 4*(u*g) < h F (account P i S) (line P i j)
  · obtain ⟨d⟩ := RaySlice.exists_of_expensive (Nat.mul_pos B.scale hg) ready.2
    obtain ⟨out⟩ := P.rays i j conn (S:=P.terminals i ∪ S) subset_union_left d
    refine ⟨⟨out.sets,d.D,out.card.le,fun _ _ => out.card,out.disjoint,out.heavy,?_,?_⟩⟩
    · intro _ _
      refine ⟨?_,d.D_subset,B.cut_subset ready.1 d,d.D_connected,d.D_cost⟩
      rw [B.portion_eq j ready.1]
      exact (B.cut j ready.1).D_mono d (by simpa using Nat.mul_le_mul_left u hg)
    · intro H hH
      refine ⟨?_,out.connected _ hH,out.short _ hH,?_,?_⟩
      · intro v hv
        obtain ⟨inC,away⟩ := mem_sdiff.mp (out.via _ hH hv)
        exact mem_sdiff.mpr ⟨inC,fun h => away (mem_union_right _ h)⟩
      · exact fun no => out.start _ hH (Disjoint.mono_right d.Q_subset_D no)
      · intro single
        rw [B.inner_eq j ready.1,equal_Q (B.cut j ready.1) d (by rw [single,mul_one])]
        exact out.start _ hH
  · refine ⟨⟨∅,∅,by simp,fun h e => False.elim (ready ⟨h,e⟩),?_,?_,?_,?_⟩⟩ <;> simp

def cheap (N : Node B.frame F (account P i S) g cap) : Finset (Fin b) :=
  N.labels.filter fun y => h F (account P i S) (line P i y) ≤ 4*(u*g)

lemma enough_rays (N : Node B.frame F (account P i S) g cap)
    (out : ∀ i, B.Output g i) (range : g = 1 ∨ 3 ≤ g) (few : (B.cheap N).card < 3) :
    g*(u*g) ≤ 3 * ∑ y ∈ N.labels, (out y).rays.card := by
  let R := N.labels.filter fun y => ¬h F (account P i S) (line P i y) ≤ 4*(u*g)
  have cnt : (B.cheap N).card + R.card = g :=
    (card_filter_add_card_filter_not (s:=N.labels)
      (fun y => h F (account P i S) (line P i y) ≤ 4*(u*g))).trans N.size
  have needed : g ≤ 3*R.card := by
    rcases range with eq|large
    · have empty : B.cheap N = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨h,k⟩ := mem_filter.mp hy
        rw [eq,mul_one] at k
        exact not_le.mpr (B.expensive _ (N.active h)) k
      rw [empty,card_empty] at cnt
      omega
    · omega
  have total : R.card * (u*g) ≤ ∑ y ∈ N.labels, (out y).rays.card := by
    have numbers : (∑ y ∈ R, (out y).rays.card) = ∑ _y ∈ R, u*g := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨h,cost⟩ := mem_filter.mp hy
      exact (out y).full (N.active h) (lt_of_not_ge cost)
    rw [sum_const,smul_eq_mul] at numbers
    exact numbers.ge.trans (sum_le_sum_of_subset (filter_subset _ _))
  exact (Nat.mul_le_mul_right (u*g) needed).trans
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 total)

theorem wave (conn : ∀ A ∈ F, ConnectedOn G A) (range : g = 1 ∨ 3 ≤ g)
    (N : Layer B.frame F (account P i S) g cap)
    (few : ∀ k, (B.cheap (N.node k)).card < 3) :
    Nonempty (Wave N (P.rayWeights i) (u*g)) := by
  let out := fun j => Classical.choice (B.emit conn (g:=g) (by omega) j)
  refine ⟨⟨fun j => (out j).rays,fun j => (out j).margin,?_,?_,?_⟩⟩
  · exact {
      size := fun j => (N.node j).size
      separate := fun _ _ ne => N.disjoint ne
      lines := fun _ _ _ _ _ _ ne => B.frame.privateLines ne
      degree := fun _ y _ => (out y).degree
      disjoint := fun _ y _ => (out y).disjoint
      heavy := fun _ y _ => (out y).heavy
      many := fun j => B.enough_rays (N.node j) out range (few j) }
  · exact fun _ y _ => (out y).widen
  · exact fun _ y _ => (out y).trace

end Bed

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Paying for a completed group and its three anchoring lines -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T g cap j weight t : ℕ}
    {R : Search.Field G F D m s L} {P : LineFamily R b T}
    {i : Fin m} {S₀ Prev : Finset V} {p : Plan} {E : Finset (Fin b)}

namespace Bed

variable (B : Bed P i (S₀ ∪ Prev) p.u)
    (N : Node B.frame F (account P i (S₀ ∪ Prev)) g cap)

theorem select (sub : B.available ⊆ E) (limit : g ≤ p.limit)
    (budget : cap ≤ p.M*g) {A : Finset (Fin b)} (chosen : A ⊆ N.labels)
    (three : A.card = 3)
    (pay : ∀ k ∈ A, h F (account P i (S₀ ∪ Prev)) (line P i k) + 1 ≤ p.M*g) :
    Nonempty (Pick P i E S₀ Prev p) := by
  let U := N.body ∪ A.biUnion (stem P i)
  have mass_old : mass F (account P i (S₀ ∪ Prev)) (line P i) N.body ≤ p.M*g :=
    N.bill.trans budget
  have mass_new : mass F (account P i (S₀ ∪ Prev)) (line P i) (A.biUnion (stem P i)) ≤
      3 * (p.M*g) := by
    rw [← three]
    exact mass_many (fun k hk => (stem_mass P i _ _).trans (pay _ hk))
  have total : mass F (account P i S₀ ∪ Prev) (line P i) U ≤ 4*p.M*N.labels.card := by
    rw [← account_assoc,N.size,Nat.mul_assoc]
    exact (mass_union _ _ _ _ _).trans ((Nat.add_le_add mass_old mass_new).trans (by omega))
  have lo : 1 ≤ g := by have := (card_le_card chosen).trans_eq N.size; omega
  have old : N.body ⊆ U := subset_union_left
  have whole : ∀ k ∈ A, stem P i k ⊆ U :=
    fun k hk _ h => mem_union_right _ (mem_biUnion.mpr ⟨k,hk,h⟩)
  obtain ⟨x,cover⟩ := N.root lo old
  have service := B.service N chosen three old whole cover
  refine ⟨⟨N.labels,part G U x,N.active.trans sub,N.size.le.trans limit,?_,?_,?_,service,
    (mass_mono _ _ _ part_sub).trans total⟩⟩
  · intro k hk
    exact Disjoint.mono_right subset_union_right (B.clear k (N.active hk))
  · intro v hv
    rcases mem_union.mp (part_sub hv) with h|h
    · obtain ⟨atC,off⟩ := mem_sdiff.mp (N.inside h)
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp atC).1,off⟩
    · obtain ⟨k,hk,hs⟩ := mem_biUnion.mp h
      exact mem_sdiff.mpr ⟨stem_inside P i k hs,
        Finset.disjoint_left.mp (B.clear k (N.active (chosen hk))) (stem_sub P i k hs)⟩
  · intro v hv
    obtain ⟨inside,atA⟩ := mem_inter.mp hv
    rcases mem_union.mp (part_sub inside) with h|h
    · exact False.elim ((mem_sdiff.mp (mem_sdiff.mp (N.inside h)).1).2 atA)
    · obtain ⟨k,hk,hs⟩ := mem_biUnion.mp h
      exact mem_image.mpr ⟨k,sub (N.active (chosen hk)),(stem_anchor P i hs atA).symm⟩

theorem cheap_group (sub : B.available ⊆ E)
    (fit : p.Fits (Fintype.card V) b E.card weight t) (hj : j ≤ p.J)
    (N : Node B.frame F (account P i (S₀ ∪ Prev)) (p.width j) (p.budget j))
    (many : 3 ≤ (B.cheap N).card) : Nonempty (Pick P i E S₀ Prev p) := by
  obtain ⟨A,inA,three⟩ := exists_subset_card_eq many
  have labels : A ⊆ N.labels := inA.trans (filter_subset _ _)
  have pay : p.budget j ≤ p.M*p.width j := by
    rw [Plan.budget,Nat.mul_comm p.M]
    exact Nat.mul_le_mul_left _ (fit.rate_ok hj)
  apply B.select N sub (fit.width_limit hj) pay labels three
  intro k hk
  have low : h F (account P i (S₀ ∪ Prev)) (line P i k) ≤ 4*p.radius j :=
    (mem_filter.mp (inA hk)).2
  exact (Nat.succ_le_succ low).trans (fit.cheap_ok j)

theorem final_group (sub : B.available ⊆ E)
    (fit : p.Fits (Fintype.card V) b E.card weight t)
    (short : ∀ k ∈ E, (P.path i k).verts.card ≤ t)
    (N : Node B.frame F (account P i (S₀ ∪ Prev)) (p.width p.J) (p.budget p.J)) :
    Nonempty (Pick P i E S₀ Prev p) := by
  by_cases zero : p.J = 0
  · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < N.labels.card by
      rw [N.size]
      exact fit.width_pos _)
    have active := N.active hk
    have limit : p.limit = 1 := by rw [Plan.limit,zero,pow_zero]
    apply direct_pick k (sub active) (B.clear _ active) limit.ge
    have cnt := fit.whole
    rw [limit,mul_one] at cnt
    apply le_trans _ cnt
    exact Nat.succ_le_succ ((h_le_card _ _ _).trans (short k (sub active)))
  have atLeast : 3 ≤ N.labels.card := by
    rw [N.size]
    exact fit.width_large (by omega)
  obtain ⟨A,labels,three⟩ := exists_subset_card_eq atLeast
  have pay : p.budget p.J ≤ p.M*p.width p.J := by
    rw [Plan.budget,Nat.mul_comm p.M]
    exact Nat.mul_le_mul_left _ (fit.rate_ok le_rfl)
  apply B.select N sub (fit.width_limit le_rfl) pay labels three
  intro k hk
  exact (Nat.succ_le_succ ((h_le_card _ _ _).trans
    (short k (sub (N.active (labels hk)))))).trans fit.whole

end Bed

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-! # Iteration of the grouping lemma on one available set of expensive lines -/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T j count t : ℕ}
    {R : Search.Field G F D m s L} {P : LineFamily R b T} {i : Fin m}
    {S S₀ Prev : Finset V} {p : Plan} {E : Finset (Fin b)}

namespace Bed

/-- A level for which fewer than three lines are cheap in every group
can be refined. The loss is a factor of at most 64 in label count. -/
theorem improve (B : Bed P i S p.u) (conn : ∀ A ∈ F, ConnectedOn G A)
    (fit : p.Fits (Fintype.card V) b count ((R.row i).C.card+b*T) t)
    (hj : j ≤ p.J)
    (N : Stage B.frame F (account P i S) p j) (plenty : p.Plenty count j N.count)
    (few : ∀ k, (B.cheap (N.node k)).card < 3) :
    ∃ M : Stage B.frame F (account P i S) p (j+1), p.Plenty count (j+1) M.count := by
  have range : p.width j = 1 ∨ 3 ≤ p.width j := by
    rcases Nat.eq_zero_or_pos j with eq|pos
    · exact .inl (by rw [eq,p.width_zero])
    · exact .inr (fit.width_large pos)
  obtain ⟨W⟩ := B.wave conn range N few
  have supply : N.count * p.width j ≤ b :=
    N.total.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have size : Fintype.card N.Idx * p.width j * p.radius j ≤ 2^p.L := by
    rw [Fintype.card_fin]
    exact fit.occurrence_bound hj supply
  have weights : 100*p.batch j*(∑ v, P.rayWeights i v) ≤
      Fintype.card N.Idx * p.width j * (p.radius j)^2 := by
    rw [Fintype.card_fin]
    exact fit.weight_bound hj plenty (P.rayWeights_bound i)
  obtain ⟨parts,sep,many,large⟩ :=
    Cluster.parts N.labels B.frame.line W.rays (P.rayWeights i) W.form fit.log size
      fit.volume (fit.sizes j) (fit.radius_large j) (fit.batch_large j) weights
  obtain ⟨M,number⟩ := promote fit N W parts sep many large
  exact ⟨M,p.growth plenty number⟩

/-- A cheap group stops the recursion. Otherwise every level is reached,
and any node in the last one has enough budget for three whole lines. -/
theorem complete (B : Bed P i (S₀ ∪ Prev) p.u) (conn : ∀ A ∈ F, ConnectedOn G A)
    (fit : p.Fits (Fintype.card V) b E.card ((R.row i).C.card+b*T) t)
    (short : ∀ k ∈ E, (P.path i k).verts.card ≤ t)
    (available : E.card ≤ 2*B.available.card) (sub : B.available ⊆ E) :
    Nonempty (Pick P i E S₀ Prev p) := by
  by_contra stop
  have levels : ∀ j ≤ p.J,
      ∃ N : Stage B.frame F (account P i (S₀ ∪ Prev)) p j, p.Plenty E.card j N.count := by
    intro j hj
    induction j with
    | zero =>
      have room : 3*p.u ≤ p.budget 0 := by
        rw [Plan.budget,p.width_zero,one_mul,Plan.rate,pow_one]
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by have := p.factor; omega)
      obtain ⟨N,hn⟩ := B.initial room
      refine ⟨N,?_⟩
      simpa only [Plan.Plenty,hn,p.width_zero,pow_zero,mul_one] using available
    | succ j ih =>
      have bound : j ≤ p.J := by omega
      obtain ⟨N,plenty⟩ := ih bound
      apply B.improve conn fit bound N plenty
      intro k
      exact lt_of_not_ge (fun many => stop (B.cheap_group sub fit bound (N.node k) many))
  obtain ⟨N,plenty⟩ := levels p.J le_rfl
  have pos : 0 < N.count := by
    by_contra! h
    have := fit.eligible_pos
    simp only [Plan.Plenty,Nat.eq_zero_of_le_zero h,zero_mul,mul_zero] at plenty
    omega
  exact stop (B.final_group sub fit short (N.node ⟨0,pos⟩))

end Bed

end LargeTransversals.Upper.Physical.Network

end

end

section

noncomputable section

/-!
# Adding a permanent group

Only the body of a retained group is kept at this point. The leaves are
recorded separately. In the last group an arbitrary nonempty subset of
the labels can be retained while using the same body and paying its full
price.
-/

namespace LargeTransversals.Upper.Physical.Network

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A E : Finset V} {b : ℕ}

theorem Service.restrict {lines : Linkage G A E b} {B C : Finset (Fin b)} {H : Finset V}
    (s : Service lines B H) (sub : C ⊆ B) (live : C.Nonempty) : Service lines C H := by
  refine ⟨live, s.connected, fun j hj => s.meets j (sub hj), ?_,
    fun X hx => s.three X (hx.trans sub)⟩
  rcases s.kind with ⟨one, direct⟩ | channels
  · exact Or.inl ⟨le_antisymm ((card_le_card sub).trans_eq one) (card_pos.mpr live),
      fun j hj => direct j (sub hj)⟩
  · exact Or.inr fun j hj => channels j (sub hj)

private theorem pairwise_adjoin {ι β : Type*} [DecidableEq ι]
    {s : Finset ι} {x : ι} {f g : ι → Finset β}
    (old : (s : Set ι).PairwiseDisjoint f)
    (same : ∀ y ∈ s, g y = f y)
    (dis : ∀ y ∈ s, Disjoint (g x) (f y)) :
    ((insert x s : Finset ι) : Set ι).PairwiseDisjoint g := by
  intro i hi j hj ne
  change Disjoint (g i) (g j)
  rcases mem_insert.mp hi with rfl | si <;> rcases mem_insert.mp hj with rfl | sj
  · exact (ne rfl).elim
  · rw [same _ sj]
    exact dis _ sj
  · rw [same _ si]
    exact (dis _ si).symm
  · rw [same _ si, same _ sj]
    exact old si sj ne

variable [Fintype V] {F : Set (Finset V)} {D : Finset V} {m s L T : ℕ}
    {R : Search.Field G F D m s L}

/-- An intermediate collection without a prescribed total number of labels. -/
structure Batch (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Plan) where
  W : Finset (Fin b)
  sub : W ⊆ eligible
  groups : Finset (Finset (Fin b))
  cover : groups.biUnion id = W
  separate : (groups : Set (Finset (Fin b))).PairwiseDisjoint id
  small : ∀ C ∈ groups, C.card ≤ a.limit
  body : Finset (Fin b) → Finset V
  disjoint : (groups : Set (Finset (Fin b))).PairwiseDisjoint body
  inside : ∀ C ∈ groups, body C ⊆ (R.row i).C \ S₀
  starts : ∀ C ∈ groups, body C ∩ (R.row i).A ⊆ eligible.image (fun j => (P.path i j).x)
  serves : ∀ C ∈ groups, Service (P.lines i) C (body C)

namespace Batch

variable {P : LineFamily R b T} {i : Fin m} {eligible : Finset (Fin b)}
    {S₀ : Finset V} {a : Plan} (c : Batch P i eligible S₀ a)

def used : Finset V := c.groups.biUnion c.body

def debit : ℕ := mass F (account P i S₀) (line P i) c.used

def empty (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Plan) : Batch P i eligible S₀ a where
  W := ∅
  sub := empty_subset _
  groups := ∅
  cover := by simp
  separate := by simp
  small := by simp
  body _ := ∅
  disjoint := by simp
  inside := by simp
  starts := by simp
  serves := by simp

theorem group_sub {B : Finset (Fin b)} (hb : B ∈ c.groups) : B ⊆ c.W := by
  rw [← c.cover]
  exact fun _ h => mem_biUnion.mpr ⟨B, hb, h⟩

theorem support_sub {B : Finset (Fin b)} (hb : B ∈ c.groups) : c.body B ⊆ c.used :=
  fun _ h => mem_biUnion.mpr ⟨B, hb, h⟩

variable (q : Pick P i eligible S₀ c.used a)

theorem fresh : Disjoint q.labels c.W := by
  apply disjoint_left.mpr
  intro y hy hw
  rw [← c.cover] at hw
  obtain ⟨B,hb,yb⟩ := mem_biUnion.mp hw
  exact (c.serves B hb).meets y yb ((q.free y hy).mono_right (c.support_sub hb))

theorem fresh_body : Disjoint q.body c.used := by
  apply disjoint_left.mpr
  intro v hv h
  exact (mem_sdiff.mp (q.inside hv)).2 (mem_union_right _ h)

/-- Add any nonempty part of the new label set. The charge uses the
original size of the new group. -/
theorem extend {C : Finset (Fin b)} (sub : C ⊆ q.labels) (live : C.Nonempty) :
    ∃ next : Batch P i eligible S₀ a,
      next.W.card = c.W.card + C.card ∧
      next.debit ≤ c.debit + 4*a.M*q.labels.card := by
  have dis : Disjoint C c.W := (c.fresh q).mono_left sub
  have new : C ∉ c.groups := by
    intro h
    obtain ⟨x,hx⟩ := live
    exact disjoint_left.mp dis hx (c.group_sub h hx)
  let body := fun B => if B = C then q.body else c.body B
  have same (B) (hb : B ∈ c.groups) : body B = c.body B :=
    ite_eq_right (fun e : B = C => new (e ▸ hb))
  have added : body C = q.body := ite_eq_left rfl
  have enlarged : (insert C c.groups).biUnion body = c.used ∪ q.body := by
    rw [biUnion_insert, added, biUnion_congr rfl same, union_comm]
    rfl
  refine ⟨{
    W := c.W ∪ C
    sub := union_subset c.sub (sub.trans q.sub)
    groups := insert C c.groups
    cover := by rw [biUnion_insert, c.cover, union_comm]; rfl
    separate := pairwise_adjoin c.separate (fun _ _ => rfl)
      (fun _ hb => dis.mono_right (c.group_sub hb))
    small := ?_
    body := body
    disjoint := pairwise_adjoin c.disjoint same (fun _ hb => by
      rw [added]; exact (c.fresh_body q).mono_right (c.support_sub hb))
    inside := ?_
    starts := ?_
    serves := ?_
  }, card_union_of_disjoint dis.symm, ?_⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl | h
    · exact (card_le_card sub).trans q.small
    · exact c.small B h
  · intro B hb
    rcases mem_insert.mp hb with rfl | h
    · rw [added]
      exact q.inside.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
    · rw [same B h]
      exact c.inside B h
  · intro B hb
    rcases mem_insert.mp hb with rfl | h
    · rw [added]; exact q.starts
    · rw [same B h]; exact c.starts B h
  · intro B hb
    rcases mem_insert.mp hb with rfl | h
    · rw [added]; exact q.service.restrict sub live
    · rw [same B h]; exact c.serves B h
  · change mass F (account P i S₀) (line P i) ((insert C c.groups).biUnion body) ≤ _
    rw [enlarged]
    exact (mass_split _ _ _ _ _).trans (Nat.add_le_add (le_refl _) q.bill)

end Batch
end LargeTransversals.Upper.Physical.Network

end

end

section

/-!
# Selecting the full quota of terminals

Choose a collection of maximum label count among those that fit the
exact per-label budget and have not yet exceeded the quota. If that
collection is short, the next group reaches the quota, since otherwise
it could be retained in full. Charge its whole body but only the
necessary number of terminal labels.
-/

namespace LargeTransversals.Upper.Physical.Network

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

private theorem Batch.finish {P : LineFamily R b T} {i : Fin m} {eligible : Finset (Fin b)}
    {S₀ : Finset V} {a : Plan} (c : Batch P i eligible S₀ a)
    (full : c.W.card = a.K) (budget : c.debit ≤ 4*a.M*(a.K+a.limit)) :
    Nonempty (Package P i eligible S₀ a) := by
  refine ⟨⟨c.W, c.sub, full, c.groups, c.cover, c.separate, c.small, c.body,
    c.disjoint, c.inside, c.starts, c.serves, ?_⟩⟩
  have base : (P.terminals i ∪ S₀).card ≤ S₀.card + b := by
    rw [union_comm]
    exact (card_union_le _ _).trans_eq (by rw [P.terminal_card])
  have reduced : h F (account P i S₀) c.used ≤ c.debit := Nat.le_add_right _ _
  exact (h_delete F (avoid (R.row i)) (P.terminals i ∪ S₀) c.used).trans
    (Nat.add_le_add ((h_le_card _ _ _).trans base) (reduced.trans budget))

/-- Greedy repetition with a restricted cost and a count of spoiled
original lines. -/
theorem accumulate (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Plan)
    (choose : ∀ Prev : Finset V,
      mass F (account P i S₀) (line P i) Prev ≤ 4*a.M*a.K →
      Nonempty (Pick P i eligible S₀ Prev a)) :
    Nonempty (Package P i eligible S₀ a) := by
  classical
  let sizes := (range (a.K+1)).filter (fun n =>
    ∃ c : Batch P i eligible S₀ a, c.W.card = n ∧ c.debit ≤ 4*a.M*n)
  have live : sizes.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨by simp, Batch.empty P i eligible S₀ a, rfl, ?_⟩⟩
    simp [Batch.empty, Batch.debit, Batch.used]
  obtain ⟨n, mem, maximal⟩ := exists_max_image sizes id live
  obtain ⟨small, c, count, bill⟩ := mem_filter.mp mem
  have le : n ≤ a.K := Nat.le_of_lt_succ (mem_range.mp small)
  rcases le.eq_or_lt with eq | less
  · exact c.finish (count.trans eq) (bill.trans
      (Nat.mul_le_mul_left _ (by omega : n ≤ a.K + a.limit)))
  obtain ⟨q⟩ := choose c.used (bill.trans (Nat.mul_le_mul_left _ le))
  have large : a.K - n ≤ q.labels.card := by
    by_contra! short
    obtain ⟨more, add, cost⟩ := c.extend q (Subset.refl _) q.service.live
    have bigger : n + q.labels.card ∈ sizes := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), more, by rwa [count] at add, ?_⟩
      rw [Nat.mul_add]
      exact cost.trans (Nat.add_le_add bill le_rfl)
    have impossible : n + q.labels.card ≤ n := maximal _ bigger
    have positive := card_pos.mpr q.service.live
    omega
  obtain ⟨C, sub, card⟩ := exists_subset_card_eq large
  have pos : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨final, tally, cost⟩ := c.extend q sub pos
  apply final.finish (by omega)
  rw [Nat.mul_add]
  exact cost.trans (Nat.add_le_add (bill.trans (Nat.mul_le_mul_left _ le))
    (Nat.mul_le_mul_left _ q.small))

end LargeTransversals.Upper.Physical.Network

end

section

noncomputable section

/-! # A small network on a collection of lines -/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
    {R : Search.Field G F D m s L}

namespace Network

/-- A support made permanent in an earlier iteration can prevent a line
from being selected again. Its charge counts these lines separately
from the transversal cost, so at least half of the labels remain. -/
lemma one_pick (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Plan) (t₁ : ℕ)
    (conn : ∀ U ∈ F, ConnectedOn G U)
    (short : ∀ j ∈ eligible, (P.path i j).verts.card ≤ t₁)
    (free : ∀ j ∈ eligible, Disjoint (P.path i j).verts S₀)
    (fit : a.Fits (Fintype.card V) b eligible.card ((R.row i).C.card+b*T) t₁)
    (Prev : Finset V) (used : mass F (account P i S₀) (line P i) Prev ≤ 4*a.M*a.K) :
    Nonempty (Pick P i eligible S₀ Prev a) := by
  let blocked := touched (line P i) Prev
  let A := eligible \ blocked
  have inside : A ⊆ eligible := sdiff_subset
  have survive : eligible.card ≤ 2*A.card := by
    have loss : blocked.card ≤ 4*a.M*a.K := (Nat.le_add_left _ _).trans used
    have count : eligible.card ≤ A.card + blocked.card := card_le_card_sdiff_add_card
    linarith only [count,loss,fit.enough]
  have clear (j) (hj : j ∈ A) : Disjoint (line P i j) (S₀ ∪ Prev) := by
    apply Finset.disjoint_union_right.mpr
    exact ⟨free j (inside hj),
      of_not_not (fun h => (mem_sdiff.mp hj).2 (mem_touched.mpr h))⟩
  by_cases early : ∃ j ∈ A, h F (account P i (S₀ ∪ Prev)) (line P i j) ≤ 4*a.u
  · obtain ⟨j,hj,cheap⟩ := early
    exact direct_pick _ (inside hj) (clear _ hj) (fit.width_pos a.J)
      ((Nat.succ_le_succ cheap).trans fit.cheap)
  push Not at early
  let B : Bed P i (S₀ ∪ Prev) a.u := ⟨A,clear,fit.u_pos,early⟩
  exact B.complete conn fit short survive inside

end Network

/-- Selecting groups of terminals, Section 10. Each group carries a
network independent of those of all other groups. The final partial
group keeps its full network and discards only unused leaves. -/
theorem LineFamily.network (P : LineFamily R b T) (i : Fin m) (eligible : Finset (Fin b))
    (S₀ : Finset V) (a : Network.Plan) (t₁ : ℕ)
    (conn : ∀ U ∈ F, ConnectedOn G U)
    (short : ∀ j ∈ eligible, (P.path i j).verts.card ≤ t₁)
    (free : ∀ j ∈ eligible, Disjoint (P.path i j).verts S₀)
    (fit : a.Fits (Fintype.card V) b eligible.card ((R.row i).C.card+b*T) t₁) :
    Nonempty (Network.Package P i eligible S₀ a) :=
  Network.accumulate P i eligible S₀ a
    (Network.one_pick P i eligible S₀ a t₁ conn short free fit)

end LargeTransversals.Upper.Physical

end

end
