module

public import LPTLCT.Upper.Physical.Lines

@[expose] public section

section

noncomputable section

/-!
# Terminal portions of an expensive line

All coordinates are those of the oriented line, starting with coordinate
zero at its source. At scale `r` the last `r` vertices are first reserved.
The segment Q ends just before this reserve. Its left endpoint is the
latest possible one with cost at least `r`. The portion D extends Q to
the penultimate vertex. Only these portions, not the Q's, must be nested.
-/

namespace LargeTransversals.Upper.Physical

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A E : Finset V}
  {x y : V}

theorem ray_span_full (p : G.Walk x y) :
    walkSpan p 0 p.length = p.support.toFinset := by
  ext v
  rw [mem_walkSpan, List.mem_toFinset, Walk.mem_support_iff_exists_getVert]
  constructor
  · rintro ⟨i, _, hi, h⟩
    exact ⟨i, h, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨i, Nat.zero_le _, hi, h⟩

theorem erase_terminal_span (l : Link G A E) (hne : l.x ≠ l.y) :
    l.verts.erase l.y = walkSpan l.p 0 (l.p.length - 1) := by
  have hpos : 0 < l.p.length := by
    by_contra! h
    exact hne (by simpa [Nat.eq_zero_of_le_zero h] using l.p.getVert_length)
  ext v
  rw [mem_erase,Link.verts,← ray_span_full,mem_walkSpan,mem_walkSpan]
  constructor
  · rintro ⟨ne,i,lo,hi,rfl⟩
    have : i ≠ l.p.length := by
      rintro rfl
      exact ne l.p.getVert_length
    exact ⟨i,lo,by omega,rfl⟩
  · rintro ⟨i,lo,hi,rfl⟩
    have lt : i < l.p.length := by omega
    exact ⟨fun e => lt.ne (l.isPath.getVert_injOn lt.le (le_refl l.p.length)
      (e.trans l.p.getVert_length.symm)),i,lo,lt.le,rfl⟩

theorem erase_terminal_connected (l : Link G A E) (hne : l.x ≠ l.y) :
    ConnectedOn G (l.verts.erase l.y) := by
  rw [erase_terminal_span l hne]
  exact walkSpan_conn _ (Nat.zero_le _) (Nat.sub_le _ _)

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {r r' : ℕ}
  {l : Link G A E}

/-- The shortest terminal segment of cost at least r, with a reserve
of r vertices after it. -/
structure RaySlice (l : Link G A E) (F : Set (Finset V)) (X : Finset V) (r : ℕ) where
  start : ℕ
  pos : 0 < r
  scale : r ≤ l.p.length
  start_pos : 0 < start
  start_le : start ≤ l.p.length - r
  exact_cost : h F X (walkSpan l.p start (l.p.length-r)) = r
  shorter : h F X (walkSpan l.p (start+1) (l.p.length-r)) < r

namespace RaySlice

theorem exists_of_expensive (hr : 0 < r) (hx : 4*r < h F X l.verts) :
    Nonempty (RaySlice l F X r) := by
  have len : 4*r ≤ l.p.length := by
    have hcard := h_le_card F X l.verts
    rw [l.card_verts] at hcard
    omega
  let e := l.p.length - r
  have he : e ≤ l.p.length := Nat.sub_le _ _
  have before : 3*r < h F X (walkSpan l.p 0 e) := by
    rw [Link.verts, ← ray_span_full,
      walkSpan_split l.p (Nat.zero_le e) he] at hx
    have split := h_union_le F X (walkSpan l.p 0 e) (walkSpan l.p (e+1) l.p.length)
    have reserve := h_le_card F X (walkSpan l.p (e+1) l.p.length)
    rw [walkSpan_card l.isPath _ le_rfl] at reserve
    unfold e at *
    omega
  let pool := (Icc 0 e).filter fun i => r ≤ h F X (walkSpan l.p i e)
  have zero : 0 ∈ pool :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩, by omega⟩
  obtain ⟨j,hj,last⟩ := exists_max_image pool id ⟨_,zero⟩
  obtain ⟨jrange,jcost⟩ := mem_filter.mp hj
  have je := (mem_Icc.mp jrange).2
  have shorter : h F X (walkSpan l.p (j+1) e) < r := by
    by_contra! high
    have ok : j+1 ≤ e := by
      by_contra! small
      have nil : walkSpan l.p (j+1) e = ∅ := by
        simp only [walkSpan, Icc_eq_empty_of_lt small, image_empty]
      rw [nil,h_empty] at high
      omega
    exact Nat.not_succ_le_self j (last (j+1)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,ok⟩,high⟩))
  have exact_cost : h F X (walkSpan l.p j e) = r := by
    rw [walkSpan_split l.p (le_refl j) je,walkSpan_singleton,singleton_union]
    exact le_antisymm ((h_insert_le _ _ _ _).trans shorter) (by
      rw [walkSpan_split l.p (le_refl j) je,walkSpan_singleton,singleton_union] at jcost
      exact jcost)
  have pos : 0 < j := by
    by_contra! hj0
    rw [Nat.eq_zero_of_le_zero hj0] at exact_cost
    omega
  exact ⟨⟨j,hr,by omega,pos,je,exact_cost,shorter⟩⟩

variable (a : RaySlice l F X r)

def Q : Finset V := walkSpan l.p a.start (l.p.length-r)
def D : Finset V := walkSpan l.p a.start (l.p.length-1)

theorem Q_cost : h F X a.Q = r := a.exact_cost

theorem Q_nonempty : a.Q.Nonempty :=
  ⟨_, walkSpan_getVert _ le_rfl a.start_le⟩

theorem Q_subset_D : a.Q ⊆ a.D :=
  walkSpan_mono _ le_rfl (Nat.sub_le_sub_left a.pos _)

theorem D_subset : a.D ⊆ l.verts :=
  walkSpan_subset _ _ _

theorem Q_subset : a.Q ⊆ l.verts := a.Q_subset_D.trans a.D_subset

theorem start_last : a.start ≤ l.p.length - 1 :=
  a.start_le.trans (Nat.sub_le_sub_left a.pos _)

theorem D_disjoint : Disjoint a.D (A ∪ E) := by
  apply Finset.disjoint_left.mpr
  intro v hv he
  have on := Link.mem_verts.mp (a.D_subset hv)
  obtain ⟨i,lo,hi,rfl⟩ := mem_walkSpan.mp hv
  have lt : i < l.p.length := by have := a.pos; have := a.scale; omega
  rcases mem_union.mp he with ha | hy
  · have eq := l.left _ ha on
    have hi0 : i = 0 := l.isPath.getVert_injOn lt.le (Nat.zero_le _)
      (eq.trans l.p.getVert_zero.symm)
    exact (a.start_pos.trans_le lo).ne' hi0
  · exact lt.ne (l.isPath.getVert_injOn lt.le (le_refl l.p.length)
      ((l.right _ hy on).trans l.p.getVert_length.symm))

theorem D_erase : a.D ⊆ l.verts.erase l.y := by
  intro v hv
  refine mem_erase.mpr ⟨?_,a.D_subset hv⟩
  rintro rfl
  exact Finset.disjoint_left.mp a.D_disjoint hv (mem_union_right _ l.hy)

theorem D_connected : ConnectedOn G a.D :=
  walkSpan_conn _ a.start_last (Nat.sub_le _ _)

theorem Q_connected : ConnectedOn G a.Q :=
  walkSpan_conn _ a.start_le (Nat.sub_le _ _)

theorem terminal_span : insert l.y a.D = walkSpan l.p a.start l.p.length := by
  have pos : 0 < l.p.length := a.pos.trans_le a.scale
  have eq := walkSpan_step l.p a.start_last
  rw [Nat.sub_add_cancel pos, l.p.getVert_length] at eq
  exact eq.symm

theorem terminal_connected : ConnectedOn G (insert l.y a.D) := by
  rw [a.terminal_span]
  exact walkSpan_conn _ (a.start_le.trans (Nat.sub_le _ _)) le_rfl

theorem D_cost : h F X a.D ≤ 2*r := by
  have step : l.p.length-r ≤ l.p.length-1 := Nat.sub_le_sub_left a.pos _
  rw [D,walkSpan_split l.p a.start_le step]
  refine (h_union_le _ _ _ _).trans ?_
  rw [a.exact_cost]
  have cap := h_le_card F X (walkSpan l.p (l.p.length-r+1) (l.p.length-1))
  rw [walkSpan_card l.isPath _ (Nat.sub_le _ _)] at cap
  omega

theorem start_anti (t : RaySlice l F X r') (hr : r ≤ r') : t.start ≤ a.start := by
  by_contra! bad
  have sub := walkSpan_mono l.p (show a.start+1 ≤ t.start from bad)
    (Nat.sub_le_sub_left hr l.p.length)
  have bound := h_mono F X sub
  rw [t.exact_cost] at bound
  exact a.shorter.not_ge (hr.trans bound)

theorem D_mono (t : RaySlice l F X r') (hr : r ≤ r') : a.D ⊆ t.D :=
  walkSpan_mono _ (a.start_anti t hr) le_rfl

end RaySlice
end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Certificates for the rays of a single line

The supports are given directly as a finite set of finite sets, as in
the grouping lemma. Weights outside the source row's interior are zero.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

structure RayBundle (G : SimpleGraph V) (Q Z S : Finset V) (w : V → ℕ) (r : ℕ) where
  sets : Finset (Finset V)
  card : sets.card = r
  disjoint : (sets : Set (Finset V)).PairwiseDisjoint id
  start : ∀ H ∈ sets, ¬Disjoint H Q
  connected : ∀ H ∈ sets, ConnectedOn G H
  via : ∀ H ∈ sets, H ⊆ Z \ S
  short : ∀ H ∈ sets, H.card ≤ 2*r
  heavy : ∀ H ∈ sets, r ≤ 4 * ∑ v ∈ H, w v

namespace RayBundle

variable {G : SimpleGraph V} {Q Z S : Finset V} {w : V → ℕ} {r : ℕ}

theorem of_supports (H : Fin r → Finset V)
    (sep : Pairwise fun i j => Disjoint (H i) (H j))
    (hit : ∀ i, ¬Disjoint (H i) Q) (conn : ∀ i, ConnectedOn G (H i))
    (via : ∀ i, H i ⊆ Z \ S) (short : ∀ i, (H i).card ≤ 2*r)
    (heavy : ∀ i, r ≤ 4 * ∑ v ∈ H i, w v) :
    Nonempty (RayBundle G Q Z S w r) := by
  have inj : Function.Injective H := by
    intro i j e
    by_contra ne
    obtain ⟨v,hv,_⟩ := not_disjoint_iff.mp (hit i)
    exact Finset.disjoint_left.mp (sep ne) hv (e ▸ hv)
  refine ⟨⟨univ.image H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro A hA B hB ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact sep (fun e => ne (congrArg H e))
  · rintro _ hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact hit i
  · rintro _ hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact conn i
  · rintro _ hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact via i
  · rintro _ hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact short i
  · rintro _ hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact heavy i

end RayBundle

variable [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {D S : Finset V} {m s L b T r : ℕ}
  {R : Search.Field G F D m s L}

namespace LineFamily

variable (P : LineFamily R b T)

def rayWeights (i : Fin m) (v : V) : ℕ :=
  if v ∈ (R.row i).C \ (R.row i).A then (P.cost i).weight v else 0

theorem rayWeights_bound (i : Fin m) :
    ∑ v, P.rayWeights i v ≤ (R.row i).C.card + b*T := by
  simp only [rayWeights,← Finset.sum_filter]
  refine ((P.cost i).weight_bound _).trans (Nat.add_le_add ?_ ?_)
  · exact card_le_card (fun _ hv => (mem_sdiff.mp (mem_filter.mp hv).2).1)
  · exact Nat.mul_le_mul_left _ (P.value_le i)

theorem D_inside (i : Fin m) (j : Fin b)
    (a : RaySlice (P.path i j) F S r) :
    a.D ⊆ (R.row i).C \ (R.row i).A := by
  intro v hv
  have free := Finset.disjoint_left.mp a.D_disjoint hv
  refine mem_sdiff.mpr ⟨?_, fun ha => free (mem_union_left _ ha)⟩
  rcases mem_union.mp (P.via i j (a.D_subset hv)) with h | h
  · exact h
  · obtain rfl := mem_singleton.mp h
    exact False.elim (free (mem_union_right _ (P.terminal_exits i j)))

end LineFamily

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Escaping a donor region

The charged sets are the cycle, the row cut, the whole issuing path,
and the previously reserved supports. A walk from a point in the region
to its outside must encounter an exit. Menger can therefore be applied
in the ambient graph with just the charged sets deleted.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {D S Q : Finset V} {s L r : ℕ}
  {x y : V}

/-- The first boundary crossed by any surviving walk is an exit. -/
theorem escape_walk (row : Search.Row G F D s L)
    (p : G.Walk x y) (first : x ∈ row.C)
    (clean : ∀ z ∈ p.support, z ∉ D ∪ row.cut) (last : y ∉ row.C) :
    ∃ z ∈ row.exits, z ∈ p.support := by
  induction p with
  | nil => exact (last first).elim
  | @cons u v w a p ih =>
    rw [Walk.support_cons] at clean ⊢
    have tail : ∀ z ∈ p.support, z ∉ D ∪ row.cut :=
      fun z hz => clean z (List.mem_cons_of_mem _ hz)
    rcases mem_union.mp (row.border u first v a) with left | exit
    · rw [union_assoc] at left
      have hv := (mem_union.mp left).resolve_right (tail v p.start_mem_support)
      obtain ⟨z,hz,hm⟩ := ih hv tail last
      exact ⟨z,hz,List.mem_cons_of_mem _ hm⟩
    · exact ⟨v,exit,List.mem_cons_of_mem _ p.start_mem_support⟩

/-- A survivor of the local cost family meeting Q supplies a walk to an
exit. In particular no separator of cardinality below the cost suffices. -/
theorem escape_separator (row : Search.Row G F D s L)
    (conn : ∀ U ∈ F, ConnectedOn G U) (inner : Q ⊆ row.C)
    {T : Finset V} (sep : Separator G Q row.exits (avoid row ∪ S ∪ T)) :
    h F (avoid row ∪ S) Q ≤ T.card := by
  by_contra! small
  obtain ⟨U,hU,free,touches,miss⟩ := exists_touching_of_lt small
  have d := (disjoint_union_right.mp (disjoint_union_right.mp free).1).1
  obtain ⟨x,hx,hq⟩ := not_disjoint_iff.mp touches
  obtain ⟨y,hy,ho⟩ := not_subset.mp (row.leave U hU d)
  obtain ⟨p,hp⟩ := conn U hU x hx y hy
  obtain ⟨z,he,hz⟩ := escape_walk row p (inner hq)
    (fun _ hv => Finset.disjoint_left.mp d (hp (List.mem_toFinset.mpr hv))) ho
  obtain ⟨v,blocked,hv⟩ := sep hq he (p.takeUntil z hz)
  exact Finset.disjoint_left.mp (disjoint_union_right.mpr ⟨free,miss⟩)
    (hp (List.mem_toFinset.mpr (p.support_takeUntil_subset_support hz hv))) blocked

/-- A link to the exits, avoiding the exclusions defining the cost,
uses only interior vertices before its last vertex. -/
theorem escape_inside (row : Search.Row G F D s L) (inner : Q ⊆ row.C)
    (l : Link G Q row.exits) (clean : Disjoint l.verts (avoid row ∪ S)) :
    l.verts.erase l.y ⊆ (row.C \ row.A) \ S := by
  obtain ⟨free,off⟩ := disjoint_union_right.mp clean
  obtain ⟨avoidCut,avoidJ⟩ := disjoint_union_right.mp free
  intro v hv
  obtain ⟨ne,on⟩ := mem_erase.mp hv
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,Finset.disjoint_left.mp off on⟩
  · by_contra last
    have hm := Link.mem_verts.mp on
    obtain ⟨z,hz,hz'⟩ := escape_walk row (l.p.takeUntil v hm) (inner l.hx)
      (fun _ hu => Finset.disjoint_left.mp avoidCut
        (Link.mem_verts.mpr (l.p.support_takeUntil_subset_support hm hu))) last
    have eq := l.right z hz (l.p.support_takeUntil_subset_support hm hz')
    exact Walk.endpoint_notMem_support_takeUntil l.isPath hm ne.symm (eq ▸ hz')
  · intro ha
    exact Finset.disjoint_left.mp avoidJ on (row.inside (mem_inter.mp ha).1)

/-- The local exit linkage used before truncation. These links are
vertex-disjoint all the way to their distinct exit vertices. -/
theorem escape_linkage (row : Search.Row G F D s L)
    (conn : ∀ U ∈ F, ConnectedOn G U) (inner : Q ⊆ row.C)
    (large : r ≤ h F (avoid row ∪ S) Q) :
    ∃ M : Linkage G Q row.exits r, ∀ j,
      Disjoint (M.link j).verts (avoid row ∪ S) ∧
      (M.link j).verts.erase (M.link j).y ⊆ (row.C \ row.A) \ S := by
  obtain ⟨M,clear⟩ := linkage_avoiding (G := G) (A := Q) (B := row.exits)
    (S := avoid row ∪ S)
    (fun _ sep => large.trans (escape_separator row conn inner sep))
  exact ⟨M,fun j => ⟨clear j,escape_inside row inner (M.link j) (clear j)⟩⟩

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Weight of a ray truncated inside the row

Starting r vertices before the end of a priced line leaves a potential
rise of at least r to any exit. For an unused exit, its unit weight is
offset by the unit contribution at the starting vertex. Consequently
even after erasing the exit there is weight at least r. It suffices to
retain the first r vertices, or the entire remaining path if shorter.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {A E Q U : Finset V}
  {b r : ℕ} {x y : V}

/-- A simple path with its last point removed can be shortened to
at most r vertices without reducing the weight below r. -/
theorem ray_initial_part (l : Link G Q E) (w : V → ℕ) (hne : l.x ≠ l.y)
    (hr : 0 < r) (large : r ≤ ∑ v ∈ l.verts.erase l.y, w v)
    (units : ∀ v ∈ l.verts.erase l.y, 1 ≤ w v) :
    ∃ H : Finset V, l.x ∈ H ∧ H ⊆ l.verts.erase l.y ∧ ConnectedOn G H ∧
      H.card ≤ r ∧ r ≤ ∑ v ∈ H, w v := by
  by_cases small : (l.verts.erase l.y).card ≤ r
  · exact ⟨_, mem_erase.mpr ⟨hne,l.x_mem⟩,Subset.rfl,
      erase_terminal_connected l hne,small,large⟩
  have len := card_erase_of_mem l.y_mem
  rw [l.card_verts] at len
  have cap : r-1 ≤ l.p.length := by omega
  let H := walkSpan l.p 0 (r-1)
  have first : l.x ∈ H := mem_walkSpan.mpr ⟨0,le_rfl,Nat.zero_le _,l.p.getVert_zero⟩
  have sub : H ⊆ l.verts.erase l.y := by
    rw [erase_terminal_span l hne]
    exact walkSpan_mono _ le_rfl (by omega)
  have size : H.card = r := by
    unfold H
    rw [walkSpan_card l.isPath 0 cap]
    omega
  refine ⟨H,first,sub,walkSpan_conn _ (Nat.zero_le _) cap,size.le,?_⟩
  calc
    r = ∑ _v ∈ H, 1 := by simp [size]
    _ ≤ _ := sum_le_sum (fun v hv => units v (sub hv))

namespace LocalPrices

variable [Fintype V] {lines : Linkage G A E b} (P : LocalPrices U lines)

/-- The untraversed suffix contributes at least one per step. -/
theorem tail_lower (p : G.Walk x y)
    (chain : p.support.IsChain (fun v w => P.hi v = P.lo w)) (i : ℕ) :
    P.hi (p.getVert i) + (p.length-i) ≤ P.hi y := by
  induction p generalizing i with
  | nil => simp
  | @cons u v z a p ih =>
    rw [Walk.support_cons, ← p.cons_tail_support, List.isChain_cons_cons,
      p.cons_tail_support] at chain
    cases i with
    | zero =>
      have rest := ih chain.2 0
      rw [Walk.getVert_zero,Nat.sub_zero] at rest
      rw [Walk.getVert_zero,Walk.length_cons,Nat.sub_zero,chain.1]
      have := P.width v
      omega
    | succ j =>
      rw [Walk.getVert_cons_succ,Walk.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih chain.2 j

/-- Upper bound for the potential on Q, in additive form. -/
theorem Q_upper {F : Set (Finset V)} {X : Finset V} {j : Fin b}
    (a : RaySlice (lines.link j) F X r) (hx : x ∈ a.Q) :
    P.hi x + r ≤ P.value := by
  obtain ⟨i,_,hi,rfl⟩ := mem_walkSpan.mp hx
  have step := P.tail_lower _ (P.tight j) i
  rw [P.finish] at step
  exact (Nat.add_le_add_left (by have := a.scale; omega) _).trans step

/-- On an arbitrary simple path in the row we use overlap of potential
intervals, not tightness. -/
theorem ray_span (p : G.Walk x y) (path : p.IsPath)
    (via : p.support.toFinset ⊆ U) :
    P.hi y ≤ P.lo x + ∑ v ∈ p.support.toFinset, P.weight v := by
  induction p with
  | nil => simp [P.width,weight]
  | @cons u v z a p ih =>
    obtain ⟨path',fresh⟩ := (Walk.cons_isPath_iff _ _).mp path
    rw [Walk.support_cons,List.toFinset_cons] at via ⊢
    obtain ⟨hu,tail⟩ := insert_subset_iff.mp via
    have hv := tail (List.mem_toFinset.mpr p.start_mem_support)
    have bound := P.overlap hu hv a
    have rest := ih path' tail
    rw [sum_insert (by simpa using fresh)]
    have width : P.hi u = P.lo u + P.weight u := P.width u
    omega

/-- The erased terminal of a surviving exit link has zero price.
The start covers its unit weight. -/
theorem ray_erase_weight (l : Link G Q E) (via : l.verts ⊆ U)
    (free : P.price l.y = 0) (gap : P.hi l.x + r ≤ P.value) :
    r ≤ ∑ v ∈ l.verts.erase l.y, P.weight v := by
  have bound : P.hi l.y ≤ P.lo l.x + ∑ v ∈ l.verts, P.weight v :=
    P.ray_span l.p l.isPath via
  have last : P.weight l.y = 1 := by simp [weight,free]
  rw [← insert_erase l.y_mem, sum_insert (notMem_erase _ _),last] at bound
  have := P.sink _ l.hy
  have := P.width l.x
  omega

end LocalPrices
end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

/-!
# Rays on an expensive line

For each scale the reserved endpoint set must contain all original
terminals of the donor row, including those subsequently discarded.
This makes the last point of every surviving exit link unpriced.
-/

namespace LargeTransversals.Upper.Physical

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {F : Set (Finset V)} {D : Finset V} {m s L b T : ℕ}
  {R : Search.Field G F D m s L}

namespace LineFamily

variable (P : LineFamily R b T)

/-- A single truncated ray has order at most r and weight at least r. -/
theorem ray_support (i : Fin m) (j : Fin b) {S : Finset V} {r : ℕ}
    (cover : P.terminals i ⊆ S)
    (a : RaySlice (P.path i j) F (avoid (R.row i) ∪ S) r)
    (l : Link G a.Q (R.row i).exits)
    (clean : Disjoint l.verts (avoid (R.row i) ∪ S))
    (inner : l.verts.erase l.y ⊆ ((R.row i).C \ (R.row i).A) \ S) :
    ∃ H : Finset V, l.x ∈ H ∧ H ⊆ l.verts.erase l.y ∧ ConnectedOn G H ∧
      H.card ≤ r ∧ r ≤ ∑ v ∈ H, P.rayWeights i v := by
  have hne : l.x ≠ l.y := by
    intro e
    exact Finset.disjoint_left.mp a.D_disjoint (a.Q_subset_D l.hx)
      (mem_union_right _ (e.symm ▸ l.hy))
  have via : l.verts ⊆ (R.row i).C ∪ (R.row i).exits := by
    intro v hv
    by_cases e : v = l.y
    · exact mem_union_right _ (e.symm ▸ l.hy)
    · exact mem_union_left _
        (mem_sdiff.mp (mem_sdiff.mp (inner (mem_erase.mpr ⟨e,hv⟩))).1).1
  have last := P.off_terminal i l.hy (fun hv =>
    Finset.disjoint_left.mp clean l.y_mem (mem_union_right _ (cover hv)))
  have heavy := (P.cost i).ray_erase_weight l via last ((P.cost i).Q_upper a l.hx)
  have eq (v : V) (hv : v ∈ l.verts.erase l.y) :
      P.rayWeights i v = (P.cost i).weight v :=
    ite_eq_left (mem_sdiff.mp (inner hv)).1
  refine ray_initial_part l _ hne a.pos ?_ ?_
  · exact heavy.trans_eq (sum_congr rfl fun v hv => (eq v hv).symm)
  · intro v hv
    rw [eq v hv,LocalPrices.weight]
    exact Nat.le_add_right _ _

/-- Every noncheap line supplies r disjoint rays. -/
theorem rays (i : Fin m) (j : Fin b) {S : Finset V} {r : ℕ}
    (conn : ∀ U ∈ F, ConnectedOn G U) (cover : P.terminals i ⊆ S)
    (a : RaySlice (P.path i j) F (avoid (R.row i) ∪ S) r) :
    Nonempty (RayBundle G a.Q ((R.row i).C \ (R.row i).A) S (P.rayWeights i) r) := by
  have inner : a.Q ⊆ (R.row i).C :=
    a.Q_subset_D.trans ((P.D_inside i j a).trans sdiff_subset)
  obtain ⟨M,good⟩ := escape_linkage (R.row i) conn inner a.Q_cost.ge
  choose H first sub connected short heavy using fun n =>
    P.ray_support i j cover a (M.link n) (good n).1 (good n).2
  refine RayBundle.of_supports H ?_ ?_ connected ?_ ?_ ?_
  · intro t u ne
    exact Disjoint.mono ((sub t).trans (erase_subset _ _))
      ((sub u).trans (erase_subset _ _)) (M.disjoint ne)
  · intro t
    exact not_disjoint_iff.mpr ⟨_,first t,(M.link t).hx⟩
  · intro t
    exact (sub t).trans (good t).2
  · intro t
    exact (short t).trans (by omega)
  · intro t
    exact (heavy t).trans (by omega)

end LineFamily

end LargeTransversals.Upper.Physical

end

end

section

/-!
# Equal-size packets in disjoint parts

Choose a largest packing of d-sets subordinate to the given parts. The
remaining set in each part has size strictly less than d, so each part
of size at least 2d retains at least half its vertices.
-/

namespace LargeTransversals.Upper.Physical.Network

open Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem pack_half (P : Finset (Finset J)) (d : ℕ) (pos : 0 < d)
    (sep : (P : Set (Finset J)).PairwiseDisjoint id) (big : ∀ X ∈ P, 2*d ≤ X.card) :
    ∃ R : Finset (Finset J), (R : Set (Finset J)).PairwiseDisjoint id ∧
      (∑ X ∈ P, X.card) ≤ 2 * (R.card*d) ∧
      ∀ Y ∈ R, Y.card = d ∧ ∃ X ∈ P, Y ⊆ X := by
  classical
  let Good (R : Finset (Finset J)) := (R : Set (Finset J)).PairwiseDisjoint id ∧
    ∀ Y ∈ R, Y.card = d ∧ ∃ X ∈ P, Y ⊆ X
  have zero : Good ∅ := ⟨by simp, by simp⟩
  obtain ⟨R,hr,best⟩ := exists_max_image (univ.filter Good) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  obtain ⟨pair,sub⟩ := (mem_filter.mp hr).2
  let W := R.biUnion id
  have half (X : Finset J) (hx : X ∈ P) : X.card ≤ 2*(X ∩ W).card := by
    have rem : (X \ W).card < d := by
      by_contra! full
      obtain ⟨Y,hy,size⟩ := exists_subset_card_eq full
      have dis (Z : Finset J) (hz : Z ∈ R) : Disjoint Y Z := by
        exact disjoint_left.mpr (fun v hv hv' =>
          (mem_sdiff.mp (hy hv)).2 (mem_biUnion.mpr ⟨Z,hz,hv'⟩))
      have fresh : Y ∉ R := by
        intro h
        obtain ⟨v,hv⟩ := card_pos.mp (size.trans_gt pos)
        exact disjoint_left.mp (dis Y h) hv hv
      have good : Good (insert Y R) := by
        refine ⟨?_,?_⟩
        · rw [coe_insert]
          exact pair.insert_of_notMem fresh dis
        · intro Z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact ⟨size,X,hx,hy.trans sdiff_subset⟩
          · exact sub Z hz'
      have bound := best _ (mem_filter.mpr ⟨mem_univ _,good⟩)
      rw [card_insert_of_notMem fresh] at bound
      exact Nat.not_succ_le_self _ bound
    have := big X hx
    have := card_sdiff_add_card_inter X W
    omega
  have nonoverlap : (P : Set (Finset J)).PairwiseDisjoint (fun X => X ∩ W) :=
    fun _ hx _ hy ne => Disjoint.mono inter_subset_left inter_subset_left (sep hx hy ne)
  have size : W.card ≤ R.card * d :=
    card_biUnion_le_card_mul R id d (fun Y hy => (sub Y hy).1.le)
  refine ⟨R,pair,?_,sub⟩
  calc
    _ ≤ ∑ X ∈ P, 2*(X ∩ W).card := sum_le_sum half
    _ = 2 * (P.biUnion fun X => X ∩ W).card := by
      rw [card_biUnion nonoverlap, mul_sum]
    _ ≤ 2 * W.card := Nat.mul_le_mul_left _ (card_le_card
      (biUnion_subset.mpr fun _ _ => inter_subset_right))
    _ ≤ _ := Nat.mul_le_mul_left _ size

theorem packets (P : Finset (Finset J)) (d : ℕ) (pos : 0 < d)
    (sep : (P : Set (Finset J)).PairwiseDisjoint id)
    (many : Fintype.card J ≤ 32*∑ X ∈ P, X.card)
    (big : ∀ X ∈ P, 2*d ≤ X.card) :
    ∃ R : Finset (Finset J), (R : Set (Finset J)).PairwiseDisjoint id ∧
      Fintype.card J ≤ 64*(R.card*d) ∧
      ∀ Y ∈ R, Y.card = d ∧ ∃ X ∈ P, Y ⊆ X := by
  obtain ⟨R,pair,half,sub⟩ := pack_half P d pos sep big
  exact ⟨R,pair,by omega,sub⟩

end LargeTransversals.Upper.Physical.Network

end
