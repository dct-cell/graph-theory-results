module

public import LPTLCT.Upper.Closing.Chains

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Constructing several short chains on disjoint sets of rows -/

namespace Receivers
variable {X : Receivers C H r0 Δ} {r ht gap : ℕ}

/-- The resources of one successful chain. -/
structure ChainPiece (X : Receivers C H r0 Δ) (Z P W : Finset V) (gap : ℕ) where
  entries : Table V m
  sub : entries ⊆ X.E
  route : X.Tripod Z P W gap entries

namespace ChainPiece

variable (a b : X.ChainPiece Z P W gap)

abbrev rows := a.route.rows
abbrev cols := a.route.cols
def labels := univ.image a.route.gate

lemma size : a.labels.card ≤ 3 :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fin])

lemma label (j : Fin 3) : a.route.gate j ∈ a.labels :=
  mem_image_of_mem _ (mem_univ _)

lemma in_rows : a.rows ⊆ Table.rows X.E :=
  a.route.row_sub.trans (Table.rows_mono a.sub)

lemma in_cols : a.cols ⊆ Table.gates X.E :=
  a.route.col_sub.trans (Table.gates_mono a.sub)

lemma no_overlap : Disjoint a.cols (b.rows.biUnion (body R)) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp hw
  exact Finset.disjoint_left.mp (X.gates_off_body (b.in_rows hi)) (a.in_cols hv) u

lemma disjoint (rows : Disjoint a.rows b.rows) (cols : Disjoint a.cols b.cols) :
    Disjoint a.route.privateSet b.route.privateSet := by
  refine Disjoint.mono a.route.support b.route.support (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨cols,a.no_overlap b⟩,
      disjoint_union_right.mpr ⟨(b.no_overlap a).symm,?_⟩⟩)
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,u⟩ := mem_biUnion.mp hv
  obtain ⟨j,hj,w⟩ := mem_biUnion.mp hw
  have ne : i ≠ j := fun e => Finset.disjoint_left.mp rows hi (e.symm ▸ hj)
  exact Finset.disjoint_left.mp (body_disjoint ne) u w

end ChainPiece

/-- Selecting one new chain uses at most five rows, four ordinary
columns and three different labels of W. -/
theorem one_more (X : Receivers C H r0 Δ)
    (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r ht gap)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ)
    (seen : Finset (Fin m)) (used extra : Finset V)
    (smallR : seen.card ≤ 5*ht) (smallU : used.card ≤ 3*ht) (smallE : extra.card ≤ 4*ht) :
    ∃ a : X.ChainPiece Z P W gap, Disjoint a.rows seen ∧
      Disjoint a.labels used ∧ Disjoint a.cols extra := by
  obtain ⟨E,d⟩ := X.new_table cov many h bad seen used extra smallR smallU smallE
  obtain ⟨p⟩ := X.five cov (used := used) d.nonempty d.sub d.clear d.off d.free
    d.ports d.hrow d.hcol h.room
  let q : X.Tripod Z P W gap E := {p with chosen := fun i => (mem_sdiff.mp (p.chosen i)).1}
  refine ⟨⟨E,d.sub,q⟩,d.rows.mono_left p.row_sub,?_,d.cols.mono_left p.col_sub⟩
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact (mem_sdiff.mp (p.chosen i)).2

omit [Fintype V] [DecidableEq V] in
private theorem union_size {Y : Type*} [DecidableEq Y] {k cap count : ℕ}
    (sets : Fin k → Finset Y) (size : ∀ i, (sets i).card ≤ cap) (le : k ≤ count) :
    (univ.biUnion sets).card ≤ cap*count := by
  refine (card_biUnion_le).trans ?_
  apply (sum_le_sum (g := fun _ => cap) (fun i _ => size i)).trans
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm]
  exact Nat.mul_le_mul_left cap le

theorem several (X : Receivers C H r0 Δ)
    (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r ht gap)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ)
    (k : ℕ) (le : k ≤ ht) :
    ∃ a : Fin k → X.ChainPiece Z P W gap, Pairwise fun i j =>
      Disjoint (a i).route.privateSet (a j).route.privateSet ∧
      Disjoint (a i).labels (a j).labels := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i _ _ => Fin.elim0 i⟩
  | succ k ih =>
    have lt := (Nat.le_succ k).trans le
    obtain ⟨f,sep⟩ := ih lt
    obtain ⟨p,pr,pu,pc⟩ := X.one_more cov many h bad
      (univ.biUnion fun i => (f i).rows) (univ.biUnion fun i => (f i).labels)
      (univ.biUnion fun i => (f i).cols)
      (union_size _ (fun i => (f i).route.few_rows) lt)
      (union_size _ (fun i => (f i).size) lt)
      (union_size _ (fun i => (f i).route.few_cols) lt)
    have apex (i : Fin k) : Disjoint p.route.privateSet (f i).route.privateSet ∧
        Disjoint p.labels (f i).labels := by
      refine ⟨p.disjoint _ (pr.mono_right ?_) (pc.mono_right ?_),pu.mono_right ?_⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
      · exact fun _ hi => mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    refine ⟨Fin.cons p f,?_⟩
    intro i j ne
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (ne rfl).elim
    · rename_i j
      rw [Fin.cons_zero,Fin.cons_succ]
      exact apex j
    · rename_i i
      rw [Fin.cons_zero,Fin.cons_succ]
      exact And.intro (apex i).1.symm (apex i).2.symm
    · rename_i i j
      rw [Fin.cons_succ,Fin.cons_succ]
      exact sep (i := i) (j := j) (fun eq => ne (congrArg Fin.succ eq))

end Receivers

end LargeTransversals.Upper.Physical

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Physical
open SimpleGraph Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D H W U Z P J : Finset V} {m s L b T r0 Δ σ : ℕ}
    {R : Search.Field G F D m s L} {A : LineFamily R b T} {C : Class A}

/-! ## Long lists forced by several short chains

If fewer than half the required incidences lie on long lists, very short
chains on distinct full rows give a longer detour by the three-contact
lemma. Only disjointness of the attachments in the donor is used.
-/

namespace Receivers
variable (X : Receivers C H r0 Δ) {r ht gap : ℕ}

theorem short_cables (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r ht gap)
    (bad : 2 * ∑ i ∈ (Table.rows X.E).filter (fun i => 2*r ≤ (X.marks W i).card),
          (X.marks W i).card < W.card * Δ) :
    ∃ gate : Fin ht → Fin 3 → V,
      Function.Injective (fun z : Fin ht × Fin 3 => gate z.1 z.2) ∧
      (∀ i j, gate i j ∈ W) ∧ Nonempty (Cables G Z P gate gap) := by
  obtain ⟨a,sep⟩ := X.several cov many h bad ht le_rfl
  let gate := fun i => (a i).route.gate
  have inj : Function.Injective (fun z : Fin ht × Fin 3 => gate z.1 z.2) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ same
    change gate i x = gate j y at same
    by_cases ij : i = j
    · subst j
      exact Prod.ext rfl ((a i).route.inj same)
    have member : gate i x ∈ (a j).labels := by rw [same]; exact (a j).label y
    exact (Finset.disjoint_left.mp (sep ij).2 ((a i).label x) member).elim
  refine ⟨gate,inj,fun i j => (a i).route.chosen j,⟨?_⟩⟩
  exact {
    body := fun i => (a i).route.privateSet
    apart := fun _ _ ne => (sep ne).1
    off := fun i => (a i).route.outside
    clean := fun i => (a i).route.clean
    route := fun i => (a i).route.route
  }

variable {x : V} {ε c₀ : ℝ} {e : Ear G D}

/-- The same ordinary attachments work before and after measuring
the circumference. The high-circumference test places every sampled
gate in its own singleton group. -/
theorem heavy_cube (cov : X.Cover W W Z P J σ) (many : X.Many W)
    (h : Repeated W.card (Table.rows X.E).card C.gates.card r0 Δ
      (dirt P.card (circumference G J)) r ht gap)
    (rail : Rail.Three ε c₀) (d : G.Walk x x) (cycle : d.IsCycle)
    (base : d.support.toFinset = D) (inside : D ∪ e.verts ⊆ Z) (dj : D ⊆ J)
    (attached : Attached e Z W (fun y => {y}) ht)
    (excess : (ht:ℝ)^ε * circumference G J < c₀ * (gap:ℝ) * ht) :
    W.card * Δ ≤ 2 * ∑ i ∈ (Table.rows X.E).filter
      (fun i => 2*r ≤ (X.marks W i).card), (X.marks W i).card := by
  by_contra! bad
  obtain ⟨gate,inj,mem,⟨c⟩⟩ := X.short_cables cov many h bad
  have limit (v : V) : #{z : Fin ht × Fin 3 | gate z.1 z.2 ∈ ({v} : Finset V)} ≤ 3 := by
    let s := (univ : Finset (Fin ht × Fin 3)).filter (fun z => gate z.1 z.2 ∈ ({v} : Finset V))
    have atmost : s.card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      exact inj ((mem_singleton.mp (mem_filter.mp hi).2).trans
        (mem_singleton.mp (mem_filter.mp hj).2).symm)
    exact atmost.trans (by decide)
  obtain ⟨back⟩ := attached gate inj mem (fun y _ => limit y)
  exact excess.not_ge (c.bound back rail d cycle base dj cov.block inside cov.away)

end Receivers

end LargeTransversals.Upper.Physical

end

end
