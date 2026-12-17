module

public import LPTLCT.Upper.Sectors.Fresh
public import LPTLCT.Upper.Parallel.Batch

@[expose] public section

section

noncomputable section

/-!
# Counting marks in an interval partition with additional cuts

The key of a mark can be a target or a dyadic node. For every key
one mark is free, and each further mark requires a cut of that key.
This will be applied once for each active group, without assigning
a distinguished group to each label.
-/

namespace LargeTransversals.Upper.Poly.MultiBisect
open Finset Search.Split Cube.Bisect

abbrev Marks := Finset (ℕ × ℕ)

variable {Q : Marks} {key : ℕ → ℕ} {U K : Finset ℕ}

/-- At most one mark in each part of a key after its cuts are removed. -/
def Separated (Q : Marks) (key : ℕ → ℕ) (U : Finset ℕ) : Prop :=
  ∀ e ∈ Q, ∀ f ∈ Q, e.2 ≤ f.2 → key e.2 = key f.2 →
    Disjoint (Icc e.2 f.2) U → e = f

theorem cut_count (mono : Monotone key) (sep : Separated Q key U)
    (hit : ∀ e ∈ Q, key e.2 ∈ K ∧ e.2 ∉ U) :
    Q.card ≤ K.card + U.card := by
  classical
  let pays := fun e : ℕ × ℕ => ∃ c ∈ U, c < e.2 ∧ key c = key e.2
  have apart : ∀ e ∈ Q, ∀ f ∈ Q, e.2 ≤ f.2 → key e.2 = key f.2 →
      (∀ c ∈ U, c < f.2 → key c = key f.2 → c < e.2) → e = f := by
    intro e he f hf ef same bound
    apply sep e he f hf ef same
    apply disjoint_left.mpr
    intro c hc mem
    obtain ⟨l,r⟩ := mem_Icc.mp hc
    have eq := le_antisymm (mono r) (same.symm.le.trans (mono l))
    exact l.not_gt (bound c mem (lt_of_le_of_ne r (ne_of_mem_of_not_mem mem (hit f hf).2)) eq)
  let R := Q.filter pays
  have charged : R.card ≤ U.card := by
    let S := fun e : ℕ × ℕ => U.filter fun c => c < e.2 ∧ key c = key e.2
    have pick : ∀ e ∈ R, ∃ c ∈ S e, ∀ x ∈ S e, x ≤ c := by
      intro e he
      obtain ⟨c,m,h⟩ := (mem_filter.mp he).2
      exact (S e).exists_max_image id ⟨_,mem_filter.mpr ⟨m,h⟩⟩
    choose! f mem top using pick
    have aux : ∀ e ∈ R, ∀ a ∈ R, e.2 ≤ a.2 → f e = f a → e = a := by
      intro e he a ha step eq
      obtain ⟨_,small,left⟩ := mem_filter.mp (mem e he)
      have right := (mem_filter.mp (mem a ha)).2.2
      have same := left.symm.trans ((congrArg key eq).trans right)
      apply apart e (mem_filter.mp he).1 a (mem_filter.mp ha).1 step same
      intro c hc h e'
      exact (top _ ha c (mem_filter.mpr ⟨hc,h,e'⟩)).trans_lt (eq ▸ small)
    apply card_le_card_of_injOn f (fun _ he => (mem_filter.mp (mem _ he)).1)
    intro e he a ha eq
    rcases le_total e.2 a.2 with le | le
    · exact aux e he a ha le eq
    · exact (aux a ha e he le eq.symm).symm
  have free : (Q.filter fun e => ¬ pays e).card ≤ K.card := by
    apply card_le_card_of_injOn (fun e => key e.2) (fun _ h => (hit _ (mem_filter.mp h).1).1)
    intro e he a ha same
    obtain ⟨p,q⟩ := mem_filter.mp he
    obtain ⟨u,v⟩ := mem_filter.mp ha
    rcases le_total e.2 a.2 with le | le
    · exact apart e p a u le same (fun c h l k => (v ⟨c,h,l,k⟩).elim)
    · exact (apart a u e p le same.symm (fun c h l k => (q ⟨c,h,l,k⟩).elim)).symm
  rw [← card_filter_add_card_filter_not (s := Q) pays, Nat.add_comm K.card]
  exact Nat.add_le_add charged free

end LargeTransversals.Upper.Poly.MultiBisect

end

end

section

noncomputable section

/-!
# A cover by the active groups of several panels

The key of a final mark is its target. For a branch meeting one of its
private obstacles the key is the dyadic node, and we use a panel that
actually owns such an obstacle. The choice can vary between marks.
-/

namespace LargeTransversals.Upper.Poly.MultiBisect
open Finset Search.Split Cube.Bisect

variable {ι : Type*} [Fintype ι]

structure Cover (Q : Marks) (target : ℕ → ℕ) (active : ι → Finset ℕ)
    (group : ι → ℕ → ℕ) (cuts : ι → ℕ → Finset ℕ) (obstacles : ℕ → Finset ℕ) : Prop where
  represented : ∀ e ∈ Q, ∃ w, group w e.1 ∈ active w
  project : ∀ e ∈ Q, ∀ c ∈ obstacles e.1, ∃ w, group w e.1 ∈ active w ∧ c ∈ cuts w (group w e.1)
  free : ∀ e ∈ Q, ∀ w, group w e.1 ∈ active w → e.2 ∉ cuts w (group w e.1)
  separate : ∀ w, ∀ e ∈ Q, ∀ f ∈ Q, group w e.1 ∈ active w →
    group w e.1 = group w f.1 → e.2 ≤ f.2 → target e.2 = target f.2 →
    Disjoint (Icc e.2 f.2) (cuts w (group w e.1)) → e.1 = f.1

variable {Q B : Marks} {target leaf key : ℕ → ℕ} {active : ι → Finset ℕ}
    {group : ι → ℕ → ℕ} {cuts : ι → ℕ → Finset ℕ} {obstacles : ℕ → Finset ℕ}
    {d h : ℕ}

namespace Cover

variable (c : Cover Q target active group cuts obstacles)
include c

theorem by_key (sub : B ⊆ Q) (ord : Monotone key)
    (same : ∀ e ∈ B, ∀ f ∈ B, key e.2 = key f.2 →
      target e.2 = target f.2 ∧ (e.1 = f.1 → e = f))
    (keys : ι → ℕ → Finset ℕ)
    (hit : ∀ e ∈ B, ∃ w, group w e.1 ∈ active w ∧ key e.2 ∈ keys w (group w e.1)) :
    B.card ≤ ∑ w, ∑ a ∈ active w, ((keys w a).card + (cuts w a).card) := by
  let M := fun w a => B.filter fun e => group w e.1 = a ∧ key e.2 ∈ keys w a
  have subM : B ⊆ univ.biUnion (fun w => (active w).biUnion (M w)) := by
    intro e he
    obtain ⟨w,hw,hk⟩ := hit e he
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_biUnion.mpr
      ⟨_,hw,mem_filter.mpr ⟨he,rfl,hk⟩⟩⟩
  apply (card_le_card subM).trans
  refine card_biUnion_le.trans (sum_le_sum fun w _ => card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro a ha
  apply cut_count ord
  · intro e he f hf le hkey dis
    obtain ⟨em,eg,_⟩ := mem_filter.mp he
    obtain ⟨fm,fg,_⟩ := mem_filter.mp hf
    obtain ⟨t,s⟩ := same e em f fm hkey
    subst a
    exact s (c.separate w e (sub em) f (sub fm) ha fg.symm le t dis)
  · intro e he
    obtain ⟨em,eg,k⟩ := mem_filter.mp he
    subst a
    exact ⟨k,c.free e (sub em) w ha⟩

theorem last (ord : Monotone target) (targets : Finset ℕ)
    (hit : ∀ e ∈ Q, target e.2 ∈ targets)
    (test : ∀ e ∈ B, e ∈ Q ∧ Final Q id target e) :
    B.card ≤ (∑ w, (active w).card) * targets.card + ∑ w, ∑ a ∈ active w, (cuts w a).card := by
  have key : ∀ e ∈ B, ∀ f ∈ B, target e.2 = target f.2 →
      target e.2 = target f.2 ∧ (e.1 = f.1 → e = f) := by
    intro e he f hf eq
    obtain ⟨em,ef⟩ := test e he
    obtain ⟨fm,ff⟩ := test f hf
    exact ⟨eq,fun lab => Prod.ext lab
      (le_antisymm (ff _ em lab.symm eq.symm) (ef _ fm lab eq))⟩
  have cost := c.by_key (fun _ he => (test _ he).1) ord key (fun _ _ => targets) (by
    intro e he
    obtain ⟨w,hw⟩ := c.represented e (test e he).1
    exact ⟨w,hw,hit e (test e he).1⟩)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← sum_mul] at cost
  exact cost

theorem dirty (r : Cube.Bisect.Ready Q id target leaf obstacles)
    (test : ∀ e ∈ B, (∃ p, Branch Q id target leaf d e p) ∧
      ¬ Clean obstacles id leaf d e) :
    B.card ≤ 2 * (∑ w, ∑ a ∈ active w, (cuts w a).card) := by
  let node := fun x => sector d (leaf x)
  have sub : B ⊆ Q := by
    intro e he
    obtain ⟨_,b⟩ := (test e he).1
    exact b.west
  have same : ∀ e ∈ B, ∀ f ∈ B, node e.2 = node f.2 →
      target e.2 = target f.2 ∧ (e.1 = f.1 → e = f) := by
    intro e he f hf eq
    obtain ⟨_,a⟩ := (test e he).1
    obtain ⟨_,b⟩ := (test f hf).1
    exact ⟨a.common b eq r.sorted r.ordered,a.equal b eq r⟩
  have ord : Monotone node := (sector_mono d).comp r.sorted
  have paid := c.by_key sub ord same (fun w a => (cuts w a).image node) (by
    intro e he
    have bad := (test e he).2
    unfold Clean at bad
    push Not at bad
    obtain ⟨p,hp,eq⟩ := bad
    obtain ⟨w,hw,m⟩ := c.project _ (sub he) _ hp
    exact ⟨w,hw,mem_image.mpr ⟨p,m,eq.symm⟩⟩)
  rw [two_mul,← sum_add_distrib]
  apply paid.trans
  apply sum_le_sum
  intro w _
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ => Nat.add_le_add_right card_image_le _

end Cover
end LargeTransversals.Upper.Poly.MultiBisect

end

end

section

noncomputable section

/-! # Finite bisection for a family of overlapping groups -/

namespace LargeTransversals.Upper.Poly.MultiBisect
open Finset Search.Split Cube.Bisect

variable {ι : Type*} [Fintype ι]
    {Q B : Marks} {target leaf : ℕ → ℕ} {active : ι → Finset ℕ}
    {group : ι → ℕ → ℕ} {cuts : ι → ℕ → Finset ℕ} {obstacles : ℕ → Finset ℕ}
    {d h : ℕ}

namespace Cover
variable (c : Cover Q target active group cuts obstacles)
include c

theorem division (r : Cube.Bisect.Ready Q id target leaf obstacles)
    (leaves : Finset ℕ) (hit : ∀ e ∈ Q, leaf e.2 ∈ leaves)
    (test : ∀ e ∈ B, ∃ p, Branch Q id target leaf d e p) :
    B.card ≤ leaves.card + 2 * (∑ w, ∑ a ∈ active w, (cuts w a).card) := by
  classical
  rw [← card_filter_add_card_filter_not (s := B) (Clean obstacles id leaf d)]
  exact Nat.add_le_add
    (r.clean_le leaves hit (fun _ he => ⟨test _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩))
    (c.dirty r (fun _ he => ⟨test _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩))

/-- Last marks are charged once. At each depth the clean branches use
at most one mark at each node, and the other branches cost at most
twice the number of cuts over all memberships. -/
theorem bound (ord : Monotone target) (mono : Monotone leaf)
    (single : Single Q leaf) (no : NoPair Q id target leaf obstacles)
    (targets leaves : Finset ℕ) (hit : ∀ e ∈ Q, target e.2 ∈ targets ∧ leaf e.2 ∈ leaves)
    (small : ∀ e ∈ Q, leaf e.2 < 2^h) :
    Q.card ≤ (∑ w, (active w).card) * targets.card + (∑ w, ∑ a ∈ active w, (cuts w a).card) +
      h * (leaves.card + 2 * (∑ w, ∑ a ∈ active w, (cuts w a).card)) := by
  classical
  have ready : Cube.Bisect.Ready Q id target leaf obstacles := by
    refine ⟨ord,mono,?_,?_,no⟩
    · intro i j x y a b eq same
      have e : i = j := eq
      subst j
      exact ⟨rfl,single _ _ _ a b same⟩
    · exact fun _ _ _ _ _ _ eq _ _ _ => eq
  let last := Q.filter (Final Q id target)
  let level := fun d => Q.filter fun e => ∃ p, Branch Q id target leaf d e p
  have covered : Q ⊆ last ∪ (range h).biUnion level := by
    intro e he
    rcases ready.final_or_branch small he with fin | ⟨d,hd,br⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨he,fin⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨d,mem_range.mpr hd,mem_filter.mpr ⟨he,br⟩⟩)
  have final := c.last (B := last) ord targets (fun e he => (hit e he).1)
    (fun _ he => mem_filter.mp he)
  have per : ∀ d ∈ range h,
      (level d).card ≤ leaves.card + 2 * (∑ w, ∑ a ∈ active w, (cuts w a).card) :=
    fun d _ => c.division (d := d) ready leaves
      (fun e he => (hit e he).2) (fun _ he => (mem_filter.mp he).2)
  have sum := card_biUnion_le_card_mul (range h) level _ per
  rw [card_range] at sum
  exact (card_le_card covered).trans ((card_union_le _ _).trans (Nat.add_le_add final sum))

end Cover

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {C : Search.Grow.Config t} {A : Search.Grow.State C}

/-- Apply the estimate to the actual first tags, with the cross-group
test required only on these representatives. -/
theorem slot_count
    (cover : Cover A.points target active group cuts obstacles)
    (ord : Monotone target) (mono : Monotone C.slot)
    (no : NoFirstPair A id target obstacles) (depth : ∀ e ∈ A.points, C.slot e.2 < 2^d) :
    A.slots.card ≤ (∑ w, (active w).card) * ((Iic t.p.length).image target).card +
      (∑ w, ∑ a ∈ active w, (cuts w a).card) +
      d * (((Iic t.p.length).image C.slot).card + 2 * (∑ w, ∑ a ∈ active w, (cuts w a).card)) := by
  obtain ⟨Q,hQ,single,eq⟩ := firsts A
  have sub : Q ⊆ A.points := fun e he => (hQ e he).1
  have slim : Cover Q target active group cuts obstacles := by
    refine ⟨fun e he => cover.represented e (sub he),
      fun e he => cover.project e (sub he),fun e he => cover.free e (sub he),?_⟩
    exact fun w e he f hf => cover.separate w e (sub he) f (sub hf)
  have pair : NoPair Q id target C.slot obstacles := by
    intro i j a b x y ha hb hx hy
    exact no _ _ _ _ _ _ (hQ _ ha) (hQ _ hb) (hQ _ hx) (hQ _ hy)
  rw [eq]
  apply slim.bound ord mono single pair _ _ _ (fun _ he => depth _ (sub he))
  rintro ⟨i,x⟩ he
  have b := mem_Iic.mpr (hQ _ he).bound
  exact ⟨mem_image_of_mem _ b,mem_image_of_mem _ b⟩

end LargeTransversals.Upper.Poly.MultiBisect

end

end

section

noncomputable section

/-!
# Transferring individual separation to the simultaneous records

For a panel only the labels belonging to its active groups are retained.
The labels absent from that panel still transmit in the full search.
All predecessor paths of retained labels avoid every represented cut,
so the individual separation argument applies to each panel separately.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Search.Grow Cube MultiBisect

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k : ℕ} {t : Track G P σ} {q : Data t k}
    {A : State q.all.cfg} {i x : ℕ} {w : Index k}

def projections (q : Data t k) (w : Index k) := Bisect.proj t (q.cut w)

theorem projections_le (q : Data t k) :
    (∑ w, ∑ a ∈ q.active w, (q.projections w a).card) ≤ q.X :=
  sum_le_sum fun _ _ => Bisect.sum_proj _ _ _

theorem subset_stop (hi : i ∈ q.members w) :
    q.main.H ∪ q.cut w (q.group w i) ⊆ q.all.cfg.stop ∪ q.all.cfg.D := by
  change _ ⊆ q.all.stop ∪ q.all.D
  rw [Joint.Data.stop_eq,Joint.Data.S₀,q.allCuts_eq]
  exact union_subset_union (Subset.refl _) ((cut_sub hi).trans (local_sub (mem_members.mp hi).1))

theorem clear_point (rec : A.Recorded) (h : (i,x) ∈ A.points)
    (act : q.group w i ∈ q.active w) : x ∉ q.projections w (q.group w i) := by
  intro hit
  obtain ⟨hi,hx⟩ := State.mem_points.mp h
  obtain ⟨_,own,_,_⟩ := State.mem_coords.mp hx
  obtain ⟨_,ns,free,_⟩ := rec.valid _ own
  have bad := subset_stop (mem_members.mpr ⟨hi,act⟩) (mem_union_right _ (Bisect.mem_proj.mp hit).2)
  exact (mem_union.mp bad).elim ns free.1

theorem panel_access (rec : A.Recorded) (w : Index k) :
    Bisect.Accessible t (A.points.filter fun e => e.1 ∈ q.members w)
      (q.members w) (q.group w) q.main.I q.main.H (q.cut w) := by
  rintro i x h
  obtain ⟨m,hi⟩ := mem_filter.mp h
  obtain ⟨bd,hv,_,eq⟩ := State.mem_coords.mp (State.mem_points.mp m).2
  refine ⟨hi,bd,?_⟩
  intro _
  obtain ⟨u,hu,p,hp⟩ := Bisect.path_to_record rec hv
  rw [eq] at hu
  refine ⟨u,hu,p,disjoint_left.mpr ?_⟩
  intro v mem hit
  obtain ⟨_,ns,free,_⟩ := rec.valid _ (hp _ mem).1
  exact (mem_union.mp (subset_stop hi hit)).elim ns free.1

namespace Valid
variable (r : q.Valid)
include r

theorem panel_one (rec : A.Recorded) (w : Index k) :
    Bisect.One (A.points.filter fun e => e.1 ∈ q.members w) (q.group w) q.main.target
      (q.projections w) := by
  apply (r.panels w).separate.one (panel_access rec w)
  intro i a b ha hb _ same
  obtain ⟨m,hi⟩ := mem_filter.mp ha
  obtain ⟨bd,hv,_,_⟩ := State.mem_coords.mp (State.mem_points.mp m).2
  obtain ⟨_,ns,free,_⟩ := rec.valid _ hv
  have ord : Monotone q.main.target := Grid.refined_mono _ _ _
  apply disjoint_left.mpr
  intro v h hit
  obtain ⟨z,l,u,rfl⟩ := t.mem_span.mp h
  have eq : q.main.target z = q.main.target a :=
    le_antisymm ((ord u).trans_eq same.symm) (ord l)
  have bad := subset_stop hi (mem_union_left _ (r.main.stable (u.trans hb) bd eq hit))
  exact (mem_union.mp bad).elim ns free.1

theorem cover_points (rec : A.Recorded) :
    Cover A.points q.main.target q.active q.group q.projections q.localCuts where
  represented e he := ⟨_,r.cover _ (State.mem_points.mp he).1⟩
  project e _ c hc := by
    obtain ⟨bd,mem⟩ := mem_localCuts.mp hc
    obtain ⟨w,act,h⟩ := mem_localVerts.mp mem
    exact ⟨w,act,Bisect.mem_proj.mpr ⟨bd,h⟩⟩
  free _ he _ act := clear_point rec he act
  separate w e he f hf act same l eq miss := by
    have ae : e.1 ∈ q.members w := mem_members.mpr ⟨(State.mem_points.mp he).1,act⟩
    have af : f.1 ∈ q.members w := mem_members.mpr ⟨(State.mem_points.mp hf).1,same ▸ act⟩
    exact r.panel_one rec w _ _ _ _ (mem_filter.mpr ⟨he,ae⟩)
      (mem_filter.mpr ⟨hf,af⟩) same l eq miss

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-!
# The simultaneous list estimate and its common frontier

The sizes of the private cuts are summed over panels and active groups
only. Even if a label belongs to an active group of every panel, the
number of memberships introduces no further factor.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Search.Grow Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k n d : ℕ} {t : Track G P σ} {q : Data t k} {A : State q.all.cfg}

theorem target_card (q : Data t k) (space : t.p.length ≤ n) :
    ((Iic t.p.length).image q.main.target).card ≤ Bisect.receivers n q.g q.fixed.card := by
  refine (Grid.refined_total _ _ _).trans ?_
  unfold Bisect.receivers
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right space)) _) _

theorem slot_card (q : Data t k) (space : t.p.length ≤ n) :
    ((Iic t.p.length).image q.all.cfg.slot).card ≤
      Bisect.receivers n q.g q.fixed.card + 2*q.X := by
  refine (Grid.refined_total _ _ _).trans ?_
  change 2 * (t.p.length/q.g) + 1 + 2 * (q.fixed ∪ q.all.extra).card ≤ _
  have a := Nat.div_le_div_right (c := q.g) space
  have b := card_union_le q.fixed q.all.extra
  have c := q.extra_card
  unfold Bisect.receivers
  omega

namespace Valid
variable (r : q.Valid)
include r

/-- One copy of the private cut sum for final marks and at most four
copies per depth for the finer slots and the paid branches. -/
theorem list_bound (rec : A.Recorded)
    (no : Bisect.NoFirstPair A id q.main.target q.localCuts)
    (space : t.p.length ≤ n) (depth : t.p.length < 2^d) :
    A.slots.card ≤ q.lists n d := by
  have small : ∀ e ∈ A.points, q.all.cfg.slot e.2 < 2^d := by
    rintro ⟨i,x⟩ hx
    exact (Grid.refined_le _ _ _ _).trans_lt
      ((State.mem_coords.mp (State.mem_points.mp hx).2).1.trans_lt depth)
  have ord : Monotone q.main.target := Grid.refined_mono _ _ _
  have mono : Monotone q.all.cfg.slot := Grid.refined_mono _ _ _
  apply (MultiBisect.slot_count (r.cover_points rec) ord mono no small).trans
  refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (q.target_card space))
    q.projections_le) (Nat.mul_le_mul_left d ?_)
  have a := q.slot_card space
  have b := q.projections_le
  omega

theorem boundary (rec : A.Recorded)
    (no : Bisect.NoFirstPair A id q.main.target q.localCuts)
    (space : t.p.length ≤ n) (size : A.owned.card ≤ n)
    (depth : t.p.length < 2^d) :
    ∃ x < q.g, (Count.boundary A x).card ≤ q.amount n d := by
  obtain ⟨x,hx,b⟩ := Frontier.slice rec r.main.pos space size
  exact ⟨x,hx,b.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (r.list_bound rec no space depth)) _)⟩

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-!
# Comparing the simultaneous budget with one copy of the old estimate

Occupation is charged using the primary groups only. The simultaneous
frontier and every extra cut fit within twice the one-partition bound
evaluated with the total number of memberships and the total cut size.
-/

namespace LargeTransversals.Upper.Poly.Sim.Data
open Finset Search Cube

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {σ k n d s m : ℕ} {t : Track G P σ} {q : Data t k} {front : Finset V}

private theorem compare (b a x d u : ℕ) (hd : 0 < d) :
    x + (2 * (a*b + x + d*(b+4*x)) + u) ≤ 2 * (2 * (a*b + d*(b+3*x)) + u) := by
  have pay : x ≤ d*x := Nat.le_mul_of_pos_left _ hd
  rw [show d*(b+4*x) = d*b+4*(d*x) by ring,show d*(b+3*x) = d*b+3*(d*x) by ring]
  omega

theorem compare_amount (q : Data t k) (n : ℕ) (hd : 0 < d) :
    q.X + q.amount n d ≤
      2 * Bisect.amount n q.g d q.S q.fixed.card q.X :=
  compare _ _ _ _ _ hd

private theorem transfer (f n g h x y z waiting : ℕ) (small : y+z ≤ 2*h) :
    4*Bisect.receivers n g (f+y+z) + waiting ≤
      2*(4*Bisect.receivers n g (f+x+h) + waiting) := by
  unfold Bisect.receivers
  omega

namespace Valid
variable (r : q.Valid)
include r

theorem charge (space : t.p.length ≤ n)
    (pos : 0 < q.g) (large : 0 < m) (many : 1 ≤ s) (cube : n ≤ k^3)
    (fixed : q.fixed.card ≤ 10*m) (num : q.S ≤ s)
    (coeff : Form.factor d 1 ≤ logK k^Form.exponent) (low : 0 < d) (height : d ≤ 4*logK k)
    (raw : q.X ≤ s * Private.Input.amount n q.g m q.fixed.card (Form.factor d 1))
    (joint : q.Result n d front) :
    Fresh.occupation q.main ≤ Bisect.allowance k n q.g m s ∧
      Fresh.amount q.main front n ≤ 2 * Bisect.allowance k n q.g m s := by
  let old := Bisect.amount n q.g d q.S q.fixed.card q.X
  have h := Bisect.mass_finite (Y := q.X) (Z := old)
    pos large many cube fixed num coeff height raw le_rfl le_rfl
  have boxes : Bisect.receivers t.p.length q.g q.fixed.card ≤
      Bisect.receivers n q.g q.fixed.card :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.div_le_div_right space)) _) _
  have sum : q.main.allCuts.card + front.card ≤ 2 * old :=
    joint.total.trans (q.compare_amount n low)
  exact ⟨(Nat.add_le_add (Nat.mul_le_mul r.group_count boxes)
      (Nat.mul_le_mul_left 2 r.total_le)).trans h.grouped,
    (transfer _ _ _ _ q.X _ _ _ sum).trans (Nat.mul_le_mul_left 2 h.front)⟩

end Valid
end LargeTransversals.Upper.Poly.Sim.Data

end

end

section

noncomputable section

/-! # Occupation and stop estimates for the fresh search -/

namespace LargeTransversals.Upper.Poly.MultiBisect
open Finset Search SimpleGraph Real Cube

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
    {ξ : ℝ} {k m d s b n g : ℕ}

theorem double_payment (scale : Number.Scale ξ k) (mass : Bisect.MassScale ξ k)
    (layer : Number.Layer ξ k m s) (mesh : Number.Mesh ξ k n d g m)
    (pay : b ≤ 2 * Bisect.allowance k n g m s) :
    (b:ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
  have e : 2 * ((n/g+m:ℕ):ℝ) ≤ (k:ℝ)^(2-ξ+2*η ξ) := by
    rw [Nat.cast_add]
    calc
      _ ≤ 2 * ((k:ℝ)^(2-ξ+η ξ) + (k:ℝ)^(2-ξ+η ξ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (scale.grid_nat mesh) layer.mhi) (by norm_num)
      _ = 4 * (k:ℝ)^(2-ξ+η ξ) := by ring
      _ ≤ _ := by
        apply scale.jump (by norm_num)
        unfold ClockBill.margin
        linarith only [scale.eta_pos]
  apply scale.separator layer
  have z := mass.control (le_rfl : Bisect.allowance k n g m s ≤ Bisect.allowance k n g m s)
  have bd : (b:ℝ) ≤ 2 * (((s*(n/g+m) : ℕ):ℝ)*(k:ℝ)^(5*η ξ)) := by
    apply (Nat.cast_le.mpr pay).trans
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left z (by norm_num)
  refine bd.trans ?_
  rw [Nat.cast_mul,← mul_assoc,mul_left_comm (2:ℝ) (s:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg s)
  have mul := mul_le_mul_of_nonneg_right e (rpow_pos_of_pos scale.kpos (5*η ξ)).le
  rw [← rpow_add scale.kpos] at mul
  exact mul.trans (scale.mono (by linarith only [scale.eta_pos]))

/-- The budget is expressed in terms of the original population, before
conflict deletion and before either terminal table has been pruned. -/
structure Budget (q : Joint.Data t) (front : Finset V) (ξ : ℝ) (k m d s : ℕ) : Prop where
  scale : Number.Scale ξ k
  layer : Number.Layer ξ k m s
  mesh : Number.Mesh ξ k (Fintype.card V) d q.g m
  groups : q.groups.card ≤ s
  kept : m ≤ q.labels.card + 4*s^2
  occupation : 100 * Fresh.occupation q ≤ Number.cap ξ k q.g * m
  frontier : (Fresh.amount q front (Fintype.card V):ℝ) ≤ m*(k:ℝ)^(1-ξ/2)
  stops : ((Fresh.stop q front).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10)

omit [Fintype V] in
theorem stop_of_frontier (scale : Number.Scale ξ k) (fixed : q.fixed.card ≤ 10*m)
    (wall : (q.wall.card:ℝ) ≤ m*(k:ℝ)^(1-ξ/8))
    (fee : (Fresh.amount q front n:ℝ) ≤ m*(k:ℝ)^(1-ξ/2)) :
    ((Fresh.stop q front).card:ℝ) ≤ m*(k:ℝ)^(1-ξ/10) := by
  have combined : ((q.allCuts.card + front.card : ℕ):ℝ) ≤ m*(k:ℝ)^(1-ξ/2) := by
    refine (Nat.cast_le.mpr ?_).trans fee
    unfold Fresh.amount Fresh.lists Bisect.receivers
    refine le_trans ?_ (Nat.le_add_right _ _)
    omega
  exact scale.stop_bound wall fixed combined ((Fresh.stop_card _ _).trans_eq (by rw [Nat.add_assoc]))

theorem make {p : Sim.Data t k} (valid : p.Valid)
    (scale : Number.Scale ξ k) (mass : Bisect.MassScale ξ k)
    (layer : Number.Layer ξ k m s) (mesh : Number.Mesh ξ k (Fintype.card V) d p.g m)
    (many : 1 ≤ s) (num : p.S ≤ s) (kept : m ≤ p.labels.card + 4*s^2)
    (fixed : p.fixed.card ≤ 10*m) (wall : (p.wall.card:ℝ) ≤ m*(k:ℝ)^(1-ξ/8))
    (raw : p.X ≤ s*Private.Input.amount (Fintype.card V) p.g m p.fixed.card
      (Form.factor (bits k) 1))
    (joint : p.Result (Fintype.card V) (bits k) front) :
    Budget p.main front ξ k m d s := by
  have high : bits k ≤ 4*logK k := by unfold bits; omega
  have low : 0 < bits k := by unfold bits logK; omega
  have space : t.p.length ≤ Fintype.card V :=
    (Nat.le_succ _).trans (t.card.ge.trans (card_le_univ _))
  obtain ⟨occ,amt⟩ := valid.charge space (scale.mesh_pos mesh) (scale.labels_pos layer) many
    (scale.order_cube mesh.order) fixed num (mass.coefficient _ high) low high raw joint
  have fee := double_payment scale mass layer mesh amt
  exact ⟨scale,layer,mesh,valid.group_count.trans num,kept,
    scale.retire_nat layer mesh (mass.control occ),fee,
    stop_of_frontier scale fixed wall fee⟩

end LargeTransversals.Upper.Poly.MultiBisect

end

end

section

noncomputable section

/-! # The budget of one actual parallel sweep -/

namespace LargeTransversals.Upper.Poly.Screen
open Finset SimpleGraph Search Search.Schedule

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Ready u}
    (a : Screen v)

/-- Evaluate the counts against the population before conflict deletion.
The front includes all represented cuts outside the primary partition. -/
theorem freshBudget (c : Cube.First.Context z ξ k M) (num : Cube.Number.Scale ξ k)
    (mass : Cube.Bisect.MassScale ξ k) :
    MultiBisect.Budget a.q a.front ξ k v.m z.d.length v.S := by
  have data := v.windows.mesh_input c.thresholds.ret num c.standard c.global
  change Cube.Number.Mesh ξ k (Fintype.card V) z.d.length
    (mesh M z.d.length) v.labels.card at data
  rw [v.label_count] at data
  have many : 1 ≤ v.S := by
    obtain ⟨i,hi⟩ := a.r.inhabited
    have first : 0 < a.q.groups.card := card_pos.mpr ⟨_,mem_image_of_mem _ hi⟩
    exact first.trans_le (a.valid.group_count.trans a.count)
  have fixed : v.fixed.card ≤ 10 * v.m :=
    v.fixed_card.trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 10))
  exact MultiBisect.make a.valid num mass v.size data many a.count a.enough
    fixed v.budget.size a.raw_total a.frontBound

end LargeTransversals.Upper.Poly.Screen

end

end

section

noncomputable section

/-!
# Paying for contacts of the surviving labels

Apply both terminal deletions before summing the remaining incidences.
We reserve one further vertex per final row for deletion of the base.
-/

namespace LargeTransversals.Upper.Poly.MultiBisect.Budget
open Finset Search SimpleGraph Real Cube Cube.Bisect

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {P : Finset V}
    {σ : ℕ} {t : Track G P σ} {q : Joint.Data t} {front : Finset V}
    {ξ : ℝ} {k m d s b : ℕ}

variable (u : MultiBisect.Budget q front ξ k m d s)
    (r : Fresh.Run q front)
    (W : Terminal.Selection r.E (Fresh.target q) ξ k m)
    (O : Terminal.Exterior r.O ξ k m)
include u

theorem half : m ≤ 2 * (candidates r W O).card := by
  have square : 100 * (4*s^2) ≤ m :=
    u.scale.erase_scaled u.layer (t := 4) (by have := u.scale.loglo; omega)
  have drop : 100 * (W.drop O).card ≤ m := by
    have e := W.drop_le O u.scale.terminal_large
    have small : 100*(k:ℝ)^(-ξ/3) ≤ 1 := by
      rw [← rpow_zero (k:ℝ)]
      apply u.scale.jump (by norm_num)
      unfold ClockBill.margin η
      linarith only [u.scale.pos]
    have paid := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg m)
    rw [mul_one,mul_left_comm] at paid
    exact_mod_cast (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 100)).trans paid
  have h₁ := Fresh.labels_add r.valid
  have h₂ := u.kept
  have h₃ := u.groups.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  have h₄ : (Fresh.labels q).card ≤ (candidates r W O).card + (W.drop O).card :=
    card_le_card_sdiff_add_card
  omega

theorem rows : 2*(m/10)+2 ≤ (candidates r W O).card := by
  have cap : (10:ℝ) ≤ m := (u.scale.constant (by norm_num)).trans
    ((u.scale.mono (show η ξ ≤ 1-η ξ by unfold η; linarith only [u.scale.small])).trans
      u.layer.mlo)
  have large : 10 ≤ m := by exact_mod_cast cap
  have := u.half r W O
  omega

theorem bulky :
    6 * Fintype.card V ≤ (Number.volume ξ k+1)*(candidates r W O).card :=
  sixth (u.scale.bulky u.layer u.mesh.order) (u.half r W O)

theorem occupied :
    6 * Fresh.occupation q ≤ (Number.cap ξ k q.g+1)*(candidates r W O).card :=
  (sixth u.occupation (u.half r W O)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem costs (supply : (k:ℝ)^(1-η ξ/1000) ≤ b) :
    6*(∑ y ∈ candidates r W O, (r.cut W.W y).card) ≤ (b/10-1+1)*(candidates r W O).card := by
  let mass := (m:ℝ)*(k:ℝ)^(1-ξ/20)
  have up {x : ℝ} (le : x ≤ 1-ξ/20) : (m:ℝ)*(k:ℝ)^x ≤ mass :=
    mul_le_mul_of_nonneg_left (u.scale.mono le) (Nat.cast_nonneg _)
  have a := u.stops.trans (up (by linarith only [u.scale.pos]))
  have e := ((Nat.cast_le.mpr (card_le_card (outside_sub r W O))).trans O.loss).trans
    (up (by linarith only [u.scale.pos]))
  have f := (Nat.cast_le.mpr (card_le_card (inside_sub r W O))).trans W.loss
  have g := u.frontier.trans (up (by linarith only [u.scale.pos]))
  have cap := mul_le_mul_of_nonneg_left
    (u.scale.issue (z := 4000) (by norm_num) supply) (Nat.cast_nonneg m)
  have bound : 1000*((Fresh.stop q front).card +
      ((r.O.filter fun e => e.1 ∈ candidates r W O).card:ℝ) +
      ((Terminal.missed r.E W.W).filter fun e => e.1 ∈ candidates r W O).card +
      Fresh.amount q front (Fintype.card V)) ≤ (m:ℝ)*b := by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add a e) f) g) (by norm_num : (0:ℝ) ≤ 1000)).trans ?_
    exact le_trans (le_of_eq (by unfold mass; ring)) cap
  apply sixth_cost _ (u.half r W O)
  apply (Nat.mul_le_mul_left 1000 (r.total_cut W.W _ (candidates_sub r W O))).trans
  exact_mod_cast bound

end LargeTransversals.Upper.Poly.MultiBisect.Budget

end

end

section

noncomputable section

/-! # Selecting a tenth of the rows after a parallel search -/

namespace LargeTransversals.Upper.Poly.Screen
open Finset Search SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {ξ : ℝ} {k M j : ℕ} {u : Generation z ξ k M j} {v : Ready u}
    (a : Screen v)

theorem pick_of_budget (pay : MultiBisect.Budget a.q a.front ξ k v.m z.d.length v.S)
    (fam : Intersecting F) (supply : (k:ℝ)^(1-η ξ/1000) ≤ b.s)
    (W : Cube.Terminal.Selection a.r.E (Cube.Fresh.target a.q) ξ k v.m)
    (O : Cube.Terminal.Exterior a.r.O ξ k v.m) : Nonempty a.Pick := by
  have sub := Cube.Bisect.candidates_sub a.r W O
  obtain ⟨K,inside,size,limited,cost,volume,leave⟩ :=
    a.r.prune_private fam W.W _ sub (pay.occupied a.r W O) (pay.costs a.r W O supply)
      (pay.bulky a.r W O) (pay.rows a.r W O)
  exact ⟨⟨W.W,K,W.keeps,inside.trans sub,size,limited,cost,volume,leave⟩⟩

theorem pick (c : Cube.First.Context z ξ k M) (num : Cube.Number.Scale ξ k)
    (mass : Cube.Bisect.MassScale ξ k)
    (W : Cube.Terminal.Selection a.r.E (Cube.Fresh.target a.q) ξ k v.m)
    (O : Cube.Terminal.Exterior a.r.O ξ k v.m) : Nonempty a.Pick :=
  a.pick_of_budget (a.freshBudget c num mass) c.global.intersect c.supply W O

end LargeTransversals.Upper.Poly.Screen

end

end

section

noncomputable section

/-! # A complete selection from the two physical contact tables -/

namespace LargeTransversals.Upper.Poly.Screen
open Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {b : ArmParams} {z : Arms G F X 0 b}
    {k M j : ℕ} {u : Generation z (slack k) k M j} {v : Ready u}

theorem pick_parallel (a : Screen v) (reg : Regular k) (id : Twin.Identifies k)
    (c : Cube.First.Context z (slack k) k M)
    (mass : Cube.Bisect.MassScale (slack k) k) (depth : j+1 ≤ M) (order : M ≤ rounds k)
    (ctrl : ∀ w, Contacts.Controlled (v.atlas w) (fun x i => (i,x) ∈ a.r.O) 3) :
    Nonempty a.Pick := by
  have pay := a.freshBudget c reg.number_scale mass
  obtain ⟨W,O,_⟩ := a.terminals reg id c pay.mesh pay.stops depth order ctrl
  exact a.pick_of_budget pay c.global.intersect c.supply W O

end LargeTransversals.Upper.Poly.Screen

end

end
