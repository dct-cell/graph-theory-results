module

public import LPTLCT.Upper.Quantitative.Budgets
public import LPTLCT.Upper.Parallel.Contacts
public import LPTLCT.Upper.Parallel.Targets

@[expose] public section

section

noncomputable section

/-!
# Parallel batches of contact labels

All tables are in the original physical numbering. The same incidence
can belong to many panels. In a panel it is charged only when its
supplying group is active and it belongs to no full batch there.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Cube.Terminal Contacts

variable {k j r c : ℕ} {E : Table} {A : Atlas k j} {target : ℕ → ℕ}

/-- For each active group the opposite-order test is available. -/
def DirectAll (A : Atlas k j) (E : Table) (target : ℕ → ℕ) : Prop :=
  ∀ w, Direct (atPanel (A w) E) (A w).group target

/-- All batches used in a comparison are required to have compatible
groups in the same panel. -/
def Coded (A : Atlas k j) (E : Table) (target : ℕ → ℕ) (r c : ℕ) : Prop :=
  ∀ w, Poly.Coding (A w) E target r c

/-- The exact finite count. The first term pays outright for every
unbatched active incidence, summed over all panels. -/
def Bound (A : Atlas k j) (E : Table) (target : ℕ → ℕ) (r c : ℕ) : Prop :=
  ∃ W L, Keeps E target W ∧
    (missed E W).card ≤ r * total A E + L ∧
    L^2 ≤ (targets E target).card * (panels k * ((labels E).card^2 * (c*2) * r^2))

/-- The rows removed by the bisection step are never changed in this
step. The common terminal set is selected among the remaining rows. -/
def Output (E : Table) (target : ℕ → ℕ) (ξ : ℝ) (k m : ℕ) (del : Finset ℕ) : Prop :=
  ∃ q : Selection E target ξ k m, q.del = del

theorem DirectAll.mono {F : Table} (h : DirectAll A E target) (sub : F ⊆ E) :
    DirectAll A F target := fun w => (h w).mono (atPanel_mono _ sub)

theorem Coded.mono {F : Table} (h : Coded A E target r c) (sub : F ⊆ E) :
    Coded A F target r c := by
  intro w
  obtain ⟨dec,ok⟩ := h w
  exact ⟨dec,fun x y lt eq S T m n d a b g =>
    ok x y lt eq S T m n d (a.mono sub) (b.mono sub) g⟩

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# Batches in all panels

We discard the union of the remainders of all active panels. The
aggregate count of group-terminal pairs already pays for all copies,
so there is no need to threshold the number of discarded copies.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Cube.Terminal Contacts

variable {k j r : ℕ} {E F : Table} {Q : Batches} {A : Atlas k j}
    {target group : ℕ → ℕ} {Y : Finset ℕ}

/-- At least one eligible panel for each one- or two-label query. -/
theorem witness {f : Index k → Prop} (small : 8 * Atlas.errors k (fun w => ¬ f w) ≤ panels k) :
    ∃ w, f w := by
  classical
  by_contra! no
  have eq : Atlas.errors k (fun w => ¬ f w) = panels k := by
    simp [Atlas.errors,no]
  have pos := panels_pos k
  omega

def covered (Q : Batches) := Q.biUnion portion

theorem covered_sub (h : Packed r E group target Q) : covered Q ⊆ E := by
  intro e he
  obtain ⟨q,hq,mem⟩ := mem_biUnion.mp he
  exact (h.supplies _ hq).portion_sub mem

theorem disjoint_portions (h : Packed r E group target Q) :
    (Q : Set Cube.Terminal.Batch).PairwiseDisjoint portion := by
  intro a ha b hb ne
  apply disjoint_left.mpr
  rintro ⟨i,x⟩ ia ib
  obtain ⟨hi,hx⟩ := mem_portion.mp ia
  obtain ⟨hj,hy⟩ := mem_portion.mp ib
  exact ne (h.unique ha hb (congrArg target (hx.symm.trans hy)) hi hj)

theorem covered_card (h : Packed r E group target Q) : (covered Q).card = r * Q.card := by
  rw [covered,card_biUnion (disjoint_portions h)]
  calc
    _ = ∑ _ ∈ Q, r := sum_congr rfl (fun q hq => by simp [portion,h.size _ hq])
    _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]

theorem cover_one (pos : 0 < r) (d : Direct E group target) :
    ∃ Q, Packed r E group target Q ∧ (E \ covered Q).card ≤ r * (cells E group).card := by
  obtain ⟨Q,h,loss⟩ := pack d pos
  have total : E.card ≤ r * (cells E group).card + r * Q.card := by
    simpa [missed,lost] using loss ∅
  refine ⟨Q,h,?_⟩
  rw [card_sdiff_of_subset (covered_sub h), covered_card h]
  omega

structure Full (A : Atlas k j) (E F : Table) (target : ℕ → ℕ) (r : ℕ)
    (parts : Index k → Batches) : Prop where
  sub : F ⊆ E
  packed : ∀ w, Packed r E (A w).group target (parts w)
  present : ∀ e ∈ F, ∀ w, (A w).Active ((A w).group e.1) → e ∈ covered (parts w)

theorem cover (pos : 0 < r) (d : DirectAll A E target) :
    ∃ F parts, Full A E F target r parts ∧ (E \ F).card ≤ r * total A E := by
  choose parts hp small using fun w => cover_one pos (d w)
  let remainder (w : Index k) := atPanel (A w) E \ covered (parts w)
  let B := univ.biUnion remainder
  have cost : B.card ≤ r * total A E := by
    apply card_biUnion_le.trans
    rw [total,mul_sum]
    exact sum_le_sum (fun w _ => small w)
  refine ⟨E \ B,parts,⟨sdiff_subset,fun w => (hp w).mono (atPanel_sub _ _),?_⟩,?_⟩
  · intro e he w active
    obtain ⟨he,none⟩ := mem_sdiff.mp he
    by_contra absent
    exact none (mem_biUnion.mpr ⟨w,mem_univ _,mem_sdiff.mpr
      ⟨mem_atPanel.mpr ⟨he,active⟩,absent⟩⟩)
  · apply le_trans _ cost
    apply card_le_card
    intro e he
    obtain ⟨h,miss⟩ := mem_sdiff.mp he
    by_contra notin
    exact miss (mem_sdiff.mpr ⟨h,notin⟩)

variable {parts : Index k → Batches}

theorem Full.unique (full : Full A E F target r parts)
    (plenty : A.Plenty Y) (inside : labels E ⊆ Y) :
    Unique F target := by
  intro i x y hx hy same
  have hi : i ∈ Y := inside (mem_image.mpr ⟨_,full.sub hx,rfl⟩)
  obtain ⟨w,hw⟩ := witness (plenty.many i hi)
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp (full.present _ hx w hw)
  obtain ⟨b,hb,hby⟩ := mem_biUnion.mp (full.present _ hy w hw)
  obtain ⟨ia,ex⟩ := mem_portion.mp hax
  obtain ⟨ib,ey⟩ := mem_portion.mp hby
  subst x y
  exact congrArg Prod.fst ((full.packed w).unique ha hb same ia ib)

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# Pairs inside a panel

Count only compatible ordered pairs of full batches at different
terminals of one target. Their anchors determine both batches because
the code specifies the target and no anchor occurs twice there.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Cube.Terminal Contacts

variable {j r c : ℕ} {E : Table} {Q : Batches} {P : Panel j}
    {target : ℕ → ℕ}

def eligible (P : Panel j) (Q : Batches) (target : ℕ → ℕ) :
    Finset (Cube.Terminal.Batch × Cube.Terminal.Batch) := by
  classical
  exact (cross Q target).filter (fun e => ∀ i ∈ e.1.2, ∀ j ∈ e.2.2, P.Good i j)

theorem mem_eligible {q p : Cube.Terminal.Batch} :
    (q,p) ∈ eligible P Q target ↔
    (q,p) ∈ cross Q target ∧ (∀ i ∈ q.2, ∀ j ∈ p.2, P.Good i j) := by
  classical
  exact mem_filter

theorem eligible_le (code : Poly.Coding P E target r c) (h : Packed r E P.group target Q) :
    (eligible P Q target).card ≤ (labels E).card^2 * (c*2) := by
  obtain ⟨decoder,get⟩ := code
  have pick (e : Cube.Terminal.Batch × Cube.Terminal.Batch) (he : e ∈ eligible P Q target) :
      ∃ k ∈ keys E c, k.1.1 ∈ e.1.2 ∧ k.1.2 ∈ e.2.2 ∧ read decoder k = target e.1.1 := by
    obtain ⟨a,b⟩ := e
    obtain ⟨pair,compat⟩ := mem_eligible.mp he
    obtain ⟨ha,hb,eq,ne⟩ := mem_cross.mp pair
    have sa := h.supplies a ha
    have sb := h.supplies b hb
    have dis := h.apart a ha b hb eq fun e => ne (congrArg Prod.fst e)
    have legal (i) (hi : i ∈ a.2) (j) (hj : j ∈ b.2) (u : Fin c) (d : Bool) :
        ((i,j),(u,d)) ∈ keys E c :=
      mem_product.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨(i,a.1),sa.1 i hi,rfl⟩,
        mem_image.mpr ⟨(j,b.1),sb.1 j hj,rfl⟩⟩,mem_univ _⟩
    rcases lt_or_gt_of_ne ne with lt | lt
    · obtain ⟨i,hi,j,hj,u,hu⟩ :=
        get a.1 b.1 lt eq _ _ (h.size a ha) (h.size b hb) dis sa sb compat
      exact ⟨_,legal _ hi _ hj u true,hi,hj,hu⟩
    · obtain ⟨j,hj,i,hi,u,hu⟩ :=
        get b.1 a.1 lt eq.symm _ _ (h.size b hb) (h.size a ha) dis.symm sb sa
          (fun j hj i hi => Panel.Compatible.symm (compat i hi j hj))
      exact ⟨_,legal _ hi _ hj u false,hi,hj,hu.trans eq.symm⟩
  choose f hf using pick
  have bound : (eligible P Q target).attach.card ≤ (keys E c).card := by
    apply card_le_card_of_injOn (fun e => f e.1 e.2)
    · exact fun e _ => (hf e.1 e.2).1
    · intro a _ b _ eq
      change f a.1 a.2 = f b.1 b.2 at eq
      obtain ⟨ha,hb,ea,_⟩ := mem_cross.mp (mem_eligible.mp a.2).1
      obtain ⟨hc,hd,eb,_⟩ := mem_cross.mp (mem_eligible.mp b.2).1
      obtain ⟨_,i,j,t⟩ := hf a.1 a.2
      obtain ⟨_,i',j',t'⟩ := hf b.1 b.2
      rw [eq] at i j t
      have same := t.symm.trans t'
      exact Subtype.ext (Prod.ext (h.unique ha hc same i i')
        (h.unique hb hd (ea.symm.trans (same.trans eb)) j j'))
  simpa only [card_attach,keys,card_product,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,pow_two] using bound

/-- Regard surviving incidences as one-element batches for the final
choice of a terminal of maximum weight in each target. -/
def single (e : ℕ × ℕ) : Cube.Terminal.Batch := (e.2,{e.1})

theorem single_inj : Function.Injective single := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  simp [single] at eq
  exact Prod.ext eq.2 eq.1

theorem singles (one : Unique E target) :
    Packed 1 E id target (E.image single) := by
  constructor
  · intro q hq
    obtain ⟨e,_,rfl⟩ := mem_image.mp hq
    exact card_singleton _
  · intro q hq
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp hq
    exact ⟨fun j hj => (mem_singleton.mp hj).symm ▸ h,
      fun _ ha _ hb => (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm⟩
  · intro a ha b hb eq ne
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨j,y⟩,hy,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro p pi pj
    have ij : i = j := (mem_singleton.mp pi).symm.trans (mem_singleton.mp pj)
    subst j
    exact ne (congrArg single (Prod.ext rfl (one i x y hx hy eq)))

theorem single_loss (W : Finset ℕ) (E : Table) :
    (lost (E.image single) W).card = (missed E W).card := by
  rw [lost,filter_image,card_image_of_injective _ single_inj]
  rfl

def pairs (P : Panel j) (Q : Batches) (target : ℕ → ℕ) :=
  (eligible P Q target).biUnion (fun e =>
    ((portion e.1).image single) ×ˢ ((portion e.2).image single))

theorem pairs_le (code : Poly.Coding P E target r c) (h : Packed r E P.group target Q) :
    (pairs P Q target).card ≤ (labels E).card^2 * (c*2) * r^2 := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (eligible_le code h))
  apply card_biUnion_le_card_mul
  intro e he
  obtain ⟨ha,hb,_,_⟩ := mem_cross.mp (mem_eligible.mp he).1
  rw [card_product,card_image_of_injective _ single_inj,card_image_of_injective _ single_inj]
  simp [portion,h.size _ ha,h.size _ hb,sq]

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# All surviving pairs are counted in a common panel

Only pairwise coverage is needed. The labels of the two incidences
alone select a panel, and the batches there have the required common
group properties for all their representatives.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Cube.Terminal Contacts

variable {k j r c : ℕ} {E F : Table} {A : Atlas k j}
    {target : ℕ → ℕ} {Y : Finset ℕ} {parts : Index k → Batches}

theorem Full.all (full : Full A E F target r parts) (plenty : A.Plenty Y)
    (inside : labels E ⊆ Y) :
    cross (F.image single) target ⊆ univ.biUnion (fun w => pairs (A w) (parts w) target) := by
  rintro ⟨a,b⟩ he
  obtain ⟨ha,hb,eq,ne⟩ := mem_cross.mp he
  obtain ⟨⟨i,x⟩,ix,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨l,y⟩,ly,rfl⟩ := mem_image.mp hb
  change target x = target y at eq
  change x ≠ y at ne
  have diff : i ≠ l := by
    intro e
    subst l
    exact ne (full.unique plenty inside i x y ix ly eq)
  have hi : i ∈ Y := inside (mem_image.mpr ⟨_,full.sub ix,rfl⟩)
  have hl : l ∈ Y := inside (mem_image.mpr ⟨_,full.sub ly,rfl⟩)
  obtain ⟨w,good⟩ := witness (plenty.pairs i hi l hl diff)
  obtain ⟨p,hp,ip⟩ := mem_biUnion.mp (full.present _ ix w good.1)
  obtain ⟨q,hq,lq⟩ := mem_biUnion.mp (full.present _ ly w good.2.1)
  refine mem_biUnion.mpr ⟨w,mem_univ w,mem_biUnion.mpr ⟨(p,q),?_,
    mem_product.mpr ⟨mem_image_of_mem _ ip,mem_image_of_mem _ lq⟩⟩⟩
  obtain ⟨pi,ex⟩ := mem_portion.mp ip
  obtain ⟨ql,ey⟩ := mem_portion.mp lq
  subst x y
  refine mem_eligible.mpr ⟨mem_cross.mpr ⟨hp,hq,eq,ne⟩,?_⟩
  intro u hu v hv
  have a := ((full.packed w).supplies _ hp).2 _ hu _ pi
  have b := ((full.packed w).supplies _ hq).2 _ hv _ ql
  unfold Panel.Good
  rw [a,b]
  exact good

theorem Full.pair_count (full : Full A E F target r parts) (plenty : A.Plenty Y)
    (inside : labels E ⊆ Y) (code : Coded A E target r c) :
    (cross (F.image single) target).card ≤ panels k * ((labels E).card^2*(c*2)*r^2) := by
  have h := card_biUnion_le_card_mul univ (fun w => pairs (A w) (parts w) target)
    ((labels E).card^2*(c*2)*r^2) (fun w _ => pairs_le (code w) (full.packed w))
  rw [card_univ,Fintype.card_fin] at h
  exact (card_le_card (full.all plenty inside)).trans h

/-- One retained position per target, with an explicit bound on all
discarded incidences, including the omissions in every panel. -/
theorem count (plenty : A.Plenty Y) (inside : labels E ⊆ Y)
    (direct : DirectAll A E target) (code : Coded A E target r c)
    (pos : 0 < r) : Bound A E target r c := by
  obtain ⟨F,parts,full,cost⟩ := cover pos direct
  obtain ⟨W,ok,loss⟩ := Cube.Terminal.select (singles (full.unique plenty inside)) (by decide)
  rw [single_loss] at loss
  refine ⟨W,(missed F W).card,ok.mono full.sub,?_,?_⟩
  · exact (missed_le E F W).trans (Nat.add_le_add_right cost _)
  · exact loss.trans (Nat.mul_le_mul (card_le_card (targets_mono full.sub target))
      (full.pair_count plenty inside code))

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# The panel factor in the terminal bill

The signature for an ordered pair of incidences consists of two anchor
labels, an orientation bit and at most L^66 further choices. The last
factor includes the panel index and two offsets within batches.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Search Cube.Terminal Real Contacts

variable {k j r c m : ℕ} {E : Table} {A : Atlas k j} {target : ℕ → ℕ}

theorem digits (a : Regular k) {u : ℕ} (h : u ≤ D) :
    ((logK k ^ u : ℕ):ℝ) ≤ (k:ℝ)^(η (slack k)) := by
  rw [a.power,Nat.cast_pow]
  exact pow_le_pow_right₀ (show (1:ℝ) ≤ logK k by
    exact_mod_cast (show 1 ≤ logK k from Nat.succ_pos _)) h

theorem panel_code (a : Regular k) :
    ((panels k * words k * (batch k)^2 : ℕ):ℝ) ≤ (k:ℝ)^(η (slack k)) := by
  rw [panels_eq,words,batch,← pow_mul,← pow_add,← pow_add]
  exact digits a (le_trans (by decide) D_ge)

theorem batch_size (a : Regular k) : (batch k:ℝ) ≤ (k:ℝ)^(η (slack k)) :=
  digits a (le_trans (by decide) D_ge)

/-- The incidence estimate is independent of the number of panels
as soon as the product of the coding costs fits the digit budget. -/
theorem cost {ξ : ℝ} (large : Large ξ k) (h : Bound A E target r c)
    (scale : (r:ℝ) ≤ (k:ℝ)^(η ξ))
    (words : ((panels k*c*r^2:ℕ):ℝ) ≤ (k:ℝ)^(η ξ))
    (mass : (labels E).card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-ξ+5*η ξ))
    (cells : (total A E:ℝ) ≤ m*(k:ℝ)^(1-ξ/12)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/20) := by
  obtain ⟨W,L,ok,loss,pairs⟩ := h
  have bound := large.root_bound (L := L) num mass words (by
    exact pairs.trans_eq (by ring))
  have rem : (r:ℝ)*total A E ≤ m*(k:ℝ)^(1-ξ/12+η ξ) := by
    apply (mul_le_mul scale cells (Nat.cast_nonneg _) (by positivity)).trans
    rw [mul_left_comm,← rpow_add large.kpos,add_comm (η ξ)]
  have both := large.pair (f := 1-ξ/20) rem bound
    (by unfold η; linarith [large.pos]) (by unfold η; linarith [large.pos])
  exact ⟨W,ok,le_trans (by exact_mod_cast loss) both⟩

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# One terminal per target in all panels together

The given deleted labels and their cost are retained without modification.
All subsequent discarded incidences are charged to the surviving labels.
-/

namespace LargeTransversals.Upper.Poly.Batch

open Finset Search Cube.Terminal Contacts

variable {k j m : ℕ} {A : Atlas k j} {Y del : Finset ℕ}
    {E : Table} {target : ℕ → ℕ}

/-- Exact accounting at the logarithmic scale on a surviving table. -/
theorem prune (a : Regular k) (plenty : A.Plenty Y) (inside : labels E ⊆ Y)
    (mass : Y.card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-slack k+5*η (slack k)))
    (direct : DirectAll A E target) (code : Coded A E target (batch k) (words k))
    (cells : (total A E:ℝ) ≤ m*(k:ℝ)^(1-slack k/12)) :
    ∃ W, Keeps E target W ∧ ((missed E W).card:ℝ) ≤ m*(k:ℝ)^(1-slack k/20) := by
  have pos : 0 < batch k := Nat.pow_pos (Nat.succ_pos _)
  exact cost (terminal_of_number a.number_scale) (count plenty inside direct code pos)
    (batch_size a) (panel_code a) ((card_le_card inside).trans mass) num cells

/-- First delete the labels specified by the bisection step. No label
is deleted to handle an incomplete batch. -/
theorem select (a : Regular k) (plenty : A.Plenty Y) (inside : labels E ⊆ Y)
    (mass : Y.card ≤ m)
    (num : ((targets E target).card:ℝ) ≤ (k:ℝ)^(2-slack k+5*η (slack k)))
    (direct : DirectAll A E target) (code : Coded A E target (batch k) (words k))
    (sub : del ⊆ labels E) (small : (del.card:ℝ) ≤ m*(k:ℝ)^(-slack k/2))
    (cells : (total A (remain E del):ℝ) ≤ m*(k:ℝ)^(1-slack k/12)) :
    Output E target (slack k) k m del := by
  have h := remain_sub E del
  have reduced := (Nat.cast_le.mpr (card_le_card (targets_mono h target))).trans num
  obtain ⟨W,ok,bound⟩ := prune a plenty ((labels_mono h).trans inside) mass reduced
    (direct.mono h) (code.mono h) cells
  exact ⟨⟨del,W,sub,ok.mono h,small,bound⟩,rfl⟩

end LargeTransversals.Upper.Poly.Batch

end

end

section

noncomputable section

/-!
# Physical terminal selection for parallel groups

The first-arrival and crossing counts are applied to the actual fresh
table in physical coordinates. The same bisection deletion is used in
all panels. A collision is tested on the original table, before these
deletions, with the choices fixed by each full group.
-/

namespace LargeTransversals.Upper.Poly.Screen

open Finset Search Cube.Terminal

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k M j : ℕ} {u : Generation z (slack k) k M j}
    {v : Ready u} (a : Screen v)

/-- The names of the exposed roots and of the targets are the original
physical coordinates. Search times and available histories are unchanged. -/
theorem terminal_track (reg : Regular k) (id : Twin.Identifies k)
    (c : Cube.First.Context z (slack k) k M)
    (mesh : Cube.Number.Mesh (slack k) k (Fintype.card V) z.d.length a.q.g v.m)
    (stop : ((Cube.Fresh.stop a.q a.front).card:ℝ) ≤ v.m*(k:ℝ)^(1-slack k/10))
    (depth : j+1 ≤ M) (order : M ≤ rounds k) :
    ∃ W : Cube.Terminal.Selection a.r.E (Cube.Fresh.target a.q) (slack k) k v.m,
      W.del.card ≤ 24*v.S^2*(3*logK k) := by
  have sub := a.r.E_labels.trans a.fresh_roots
  have small : ∀ e ∈ a.r.E, e.2 < 2^(3*logK k) :=
    fun e he => (a.land_rows.points_le _ (mem_image_of_mem _ he)).trans_lt
      (Cube.Global.track_bound z c.global)
  have pins : a.q.fixed.card ≤ 10*v.m := v.fixed_card.trans (by omega)
  have num := reg.number_scale
  have n := num.target_bound v.size mesh pins a.r
  have tests := a.land_tests c depth
  obtain ⟨del,inc,count,debit,bill⟩ := Contacts.track num v.size v.plenty le_rfl sub small
    (Cube.Fresh.target_mono _) tests (a.land_cost c num mesh)
    ((Nat.cast_le.mpr a.r.E_points).trans stop)
  obtain ⟨W,eq⟩ := Batch.select reg v.plenty sub le_rfl n
    (fun w => (tests w).direct) (a.land_code id c depth order) inc debit bill
  exact ⟨W,eq.symm ▸ count⟩

/-- The two tables use the original populations of labels and groups.
In particular later pruning does not shrink the budget retroactively. -/
theorem terminals (reg : Regular k) (id : Twin.Identifies k)
    (c : Cube.First.Context z (slack k) k M)
    (mesh : Cube.Number.Mesh (slack k) k (Fintype.card V) z.d.length a.q.g v.m)
    (stop : ((Cube.Fresh.stop a.q a.front).card:ℝ) ≤ v.m*(k:ℝ)^(1-slack k/10))
    (depth : j+1 ≤ M) (order : M ≤ rounds k)
    (ctrl : ∀ w, Contacts.Controlled (v.atlas w) (fun x i => (i,x) ∈ a.r.O) 3) :
    ∃ W : Cube.Terminal.Selection a.r.E (Cube.Fresh.target a.q) (slack k) k v.m,
      ∃ O : Cube.Terminal.Exterior a.r.O (slack k) k v.m,
        W.del.card ≤ 24*v.S^2*(3*logK k) ∧ O.del.card ≤ 6*v.S^2 := by
  obtain ⟨W,le⟩ := a.terminal_track reg id c mesh stop depth order
  obtain ⟨O,le'⟩ := Contacts.outside reg.number_scale v.size v.plenty le_rfl
    (a.r.O_labels.trans a.fresh_roots) ctrl
    ((Nat.cast_le.mpr (card_le_card a.r.O_points)).trans stop)
  exact ⟨W,O,le,le'⟩

end LargeTransversals.Upper.Poly.Screen

end

end
