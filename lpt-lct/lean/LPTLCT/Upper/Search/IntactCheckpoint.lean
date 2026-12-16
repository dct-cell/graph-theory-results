module

public import LPTLCT.Upper.Search.SpliceSingle

@[expose] public section

section

/-! # Compatibility of the physical detours with all ordinary letters -/

namespace LargeTransversals.Upper.Search.Splice.Provisional

open SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ r base b m : ℕ} {a : ArmParams}
    {z : Arms G F X σ a} {p : Fin r → Fin a.q} {cs : List Cut}
    {det wire : ℕ → Stitch z.t} {v : V ⊕ ℕ}

private theorem index_of_large {pos : Fin r → ℕ} (ex : Exposed cs pos base)
    (hb : b ∈ letters (cutWord cs)) (large : base ≤ b) : ∃ i : Fin r, b = dLetter base i := by
  obtain ⟨x,hx⟩ := exists_port_iff.mpr hb
  obtain ⟨i,e,_⟩ := (ex.ports _ _ large).mp hx
  exact ⟨i,e⟩

namespace Mixed

theorem physical (mix : Mixed z.t cs base det wire) (ex : Exposed cs (z.rootPos ∘ p) base)
    (d : Detours z p base det) (hb : b ∈ letters (cutWord cs)) (large : base ≤ b)
    (hv : v ∈ (wire b).path.support) :
    ∃ x, v = .inl x ∧ (x ∈ z.d.support ∨ ∃ i, x ∈ (z.links.link (p i)).verts) := by
  rw [mix.same b large] at hv
  obtain ⟨i,rfl⟩ := index_of_large ex hb large
  exact d.real i v hv

theorem marker (mix : Mixed z.t cs base det wire) (ex : Exposed cs (z.rootPos ∘ p) base)
    (d : Detours z p base det) (hb : b ∈ letters (cutWord cs))
    (hm : .inr m ∈ (wire b).path.support) : b < base ∧ m = b+1 := by
  rcases lt_or_ge b base with small | large
  · rcases (mix.ordinary b small hb).vertices _ hm with e | ⟨_,_,e⟩
    · exact ⟨small,Sum.inr.inj e⟩
    · contradiction
  · obtain ⟨_,e,_⟩ := mix.physical ex d hb large hm
    contradiction

theorem fits (mix : Mixed z.t cs base det wire) (layout : Layout z.t.p.length cs)
    (ex : Exposed cs (z.rootPos ∘ p) base) (d : Detours z p base det) :
    Fits z.t cs wire := by
  have valid (b : ℕ) (hb : b ∈ letters (cutWord cs)) :
      (wire b).Valid ∧ ∀ x, (wire b).hasEnd x ↔ port cs b x := by
    rcases lt_or_ge b base with small | large
    · have ord := mix.ordinary _ small hb
      exact ⟨ord.valid,ord.ends⟩
    rw [mix.same b large]
    obtain ⟨i,rfl⟩ := index_of_large ex hb large
    refine ⟨d.valid i,fun x => ?_⟩
    rw [d.ports,ex.ports _ _ large]
    exact exists_congr (fun j => and_congr eq_comm Iff.rfl)
  have dis (b c : ℕ) (hb : b ∈ letters (cutWord cs)) (hc : c ∈ letters (cutWord cs))
      (ne : b ≠ c) (small : b < base) :
      (wire b).path.support.Disjoint (wire c).path.support := by
    apply (mix.ordinary b small hb).disjoint layout (valid _ hc).1 (valid _ hc).2 ne
    exact fun hm => ne (Nat.succ.inj (mix.marker ex d hc hm).2)
  refine ⟨fun b h => (valid b h).1, fun b h => (valid b h).2,?_⟩
  intro b hb c hc ne
  rcases lt_or_ge b base with small | large
  · exact dis b c hb hc ne small
  rcases lt_or_ge c base with small | large'
  · exact (dis c b hc hb ne.symm small).symm
  rw [mix.same b large,mix.same c large']
  obtain ⟨i,rfl⟩ := index_of_large ex hb large
  obtain ⟨j,rfl⟩ := index_of_large ex hc large'
  exact d.disjoint i j ne

end Mixed
end LargeTransversals.Upper.Search.Splice.Provisional

end

section

/-!
# Single circuit with true cycle detours and temporary ordinary connections

The first physical detour contains the long complementary arc. Its length
alone pays for the required gain irrespective of the other detours.
-/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ r : ℕ} {a : ArmParams}

/-- Mixed realization, in fact for any positive even number of roots. -/
theorem even_provision (z : Arms G F X σ a) (p : Fin r → Fin a.q) (cs : List Cut)
    (base : ℕ) (layout : Layout z.t.p.length cs) (ex : Exposed cs (z.rootPos ∘ p) base)
    (hr : 2 ≤ r) (even : r%2 = 0)
    (ord : StrictMono (fun i => z.d.tail.support.idxOf (z.links.link (p i)).x)) :
    ∃ (u : V ⊕ ℕ) (c : (Over G).Walk u u), Provisional z p cs base c := by
  obtain ⟨det,d⟩ := even_detours z p base hr even ord
  obtain ⟨wire,mix⟩ := Provisional.mix layout base det
  have fit := mix.fits layout ex d
  obtain ⟨u,c,real⟩ := realize layout fit
  refine ⟨u,c,real.cycle,real.left,real.right,?_,?_,?_,real.rails,?_,?_⟩
  · intro b small i hi
    have hb := port_mem hi
    exact real.wires b hb ((mix.ordinary b small hb).edges i hi)
  · intro m hm
    rcases (real.vertices _).mp hm with e | ⟨_,_,_,e⟩ | ⟨b,hb,h⟩
    · exact Or.inl (Sum.inr.inj e)
    · contradiction
    · have eq := mix.marker ex d hb h
      exact Or.inr ⟨b,eq.1,eq.2,exists_port_iff.mpr hb⟩
  · intro x hx mem
    have away (i : ℕ) : Sum.inl x ≠ (Sum.inl (z.t.p.getVert i) : V ⊕ ℕ) :=
      fun e => hx ((Sum.inl.inj e).symm ▸ z.t.mem i)
    rcases (real.vertices _).mp mem with e | ⟨i,_,_,e⟩ | ⟨b,hb,h⟩
    · contradiction
    · exact (away i e).elim
    · rcases lt_or_ge b base with small | large
      · rcases (mix.ordinary b small hb).vertices _ h with e | ⟨i,_,e⟩
        · contradiction
        · exact (away i e).elim
      · obtain ⟨y,e,hy⟩ := mix.physical ex d hb large h
        exact (Sum.inl.inj e).symm ▸ hy
  · exact fun _ _ off => real.sound layout fit off
  · have mem : base ∈ letters (cutWord cs) := by
      let i : Fin r := ⟨0,by omega⟩
      have e : dLetter base i = base := by simp [dLetter,i]
      exact e ▸ port_mem (ex.port i)
    have length := real.length
    have long := gain_le wire mem
    rw [mix.same base le_rfl] at long
    have cover := d.gain
    omega

/-- The arities consumed by the iterated order tests. -/
theorem provision (z : Arms G F X σ a) : Provision z := by
  intro r p cs base layout ex arity ord
  exact even_provision z p cs base layout ex (by omega) (by omega) ord

end LargeTransversals.Upper.Search.Splice

end

section

/-! # Carrying every type of provisional conflict to the marked graph -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t v : V}
    {r : G.Walk s t} {T g x : ℕ} {A B : Window} {M : Mask V}
    {F H : Restore.File ℕ r} {u w : V → Prop} {u' w' : V ⊕ ℕ → Prop}

theorem Apart.over (h : Apart F H u w)
    (left : ∀ z, u' z ↔ ∃ a, u a ∧ embed G a = z)
    (right : ∀ z, w' z ↔ ∃ a, w a ∧ embed G a = z) :
    Apart F.over H.over u' w' := by
  refine ⟨h.1,?_⟩
  intro z hz hw
  obtain ⟨a,ha,rfl⟩ := (left _).mp hz
  obtain ⟨b,hb,e⟩ := (right _).mp hw
  exact h.2 _ ha (embed_injective G e ▸ hb)

theorem Head.off_over_self {a : Head r v} (h : ¬ a.Off v) : ¬ a.over.Off (.inl v) := by
  intro hv
  obtain ⟨u,hu,e⟩ := (a.overTo_off rfl _).mp hv
  exact h (Sum.inl.inj e ▸ hu)

theorem Conflict.over (h : Conflict r A B M T g) :
    Conflict (r.map (embed G)) A B (M.over G) T g := by
  cases h with
  | meet a b l h' point first second apart =>
    refine .meet a.over b.over l.over h'.over ?_
      (Head.off_over_self first) (Head.off_over_self second) ?_
    · rw [Mask.over_outside]
      exact mem_image_of_mem (embed G) point
    · exact apart.over (a.overTo_off rfl) (b.overTo_off rfl)
  | direct a b l h' apart =>
    exact .direct a.overAt b.over l.overAt h'.over
      (apart.over (a.overTo_off _) (interior_over_iff b.F))
  | bracket l b u lower middle upper xy yz short sites gap west east center apartL apartU =>
    exact .bracket l.overAt b.overAt u.overAt lower.overAt middle.overAt upper.overAt
      xy yz short sites gap west east center
      (apartL.over (l.overTo_off _) (b.overTo_off _))
      (apartU.over (u.overTo_off _) (b.overTo_off _))

theorem Test.over (h : Test r A B M T g) :
    Test (r.map (embed G)) A B (M.over G) T g :=
  ⟨h.valid.over,h.conflict.imp Conflict.over Conflict.over⟩

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Passing the current jobs to a previous generation

The initial circuit already includes the ancestor markers, whose number
and positions need not be exposed. While the current jobs are replayed,
all of those incidences and all selected starting intervals survive.
The boundary is a parameter, so it can advance after every layer.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset Splice Inherit Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {a b : V ⊕ ℕ} {p : (Over G).Walk a a} {q : (Over G).Walk b b}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band}

namespace Inherit

/-- Result after resolving a variable initial segment of marker numbers.
The next layer is responsible for the markers above this bound. -/
structure AfterAt (bound : ℕ) (t : Track G P σ) (A : Frame t) (E : Finset V) (selected : Finset Band)
    {u v : V ⊕ ℕ} (p : (Over G).Walk u u) (q : (Over G).Walk v v) (spent : ℕ) : Prop where
  cycle : q.IsCycle
  left : s(.inl t.x,.inr 0) ∈ q.edges
  right : s(.inl t.y,.inr 0) ∈ q.edges
  markers : ∀ m, .inr m ∈ q.support → m = 0 ∨ bound < m ∧ .inr m ∈ p.support
  retained : ∀ m, bound < m → ∀ e ∈ p.edges, .inr m ∈ e → e ∈ q.edges
  sound : ∀ i ≤ t.p.length, t.p.getVert i ∈ region A E →
    Sound (t.p.map (embed G)) p i → Sound (t.p.map (embed G)) q i
  keep : ∀ b ∈ selected, ∀ i, b.lo ≤ i → i < b.hi →
    Splice.railEdge t i ∈ p.edges → Splice.railEdge t i ∈ q.edges
  clear : ∀ x ∈ region A E, x ∉ P → .inl x ∈ q.support → .inl x ∈ p.support
  cost : p.length ≤ q.length + spent

variable {t : Track G P σ} {A : Frame t} {bound cut spent spent' : ℕ}
    {v : V ⊕ ℕ} {r : (Over G).Walk v v}

/-- Compose two consecutive layers. Only the higher threshold survives,
and their charges add. -/
theorem AfterAt.compose (first : AfterAt bound t A E selected p q spent)
    (second : AfterAt cut t A E selected q r spent') (le : bound ≤ cut) :
    AfterAt cut t A E selected p r (spent + spent') := by
  refine ⟨second.cycle,second.left,second.right,?_,?_,?_,?_,?_,?_⟩
  · intro m hm
    rcases second.markers m hm with e | ⟨big,mem⟩
    · exact Or.inl e
    · exact Or.inr ⟨big,((first.markers m mem).resolve_left (by omega)).2⟩
  · exact fun m big e he inc => second.retained m big e
      (first.retained m (le.trans_lt big) e he inc) inc
  · exact fun i hi mem s => second.sound i hi mem (first.sound i hi mem s)
  · exact fun b hb i lo hi mem => second.keep b hb i lo hi (first.keep b hb i lo hi mem)
  · exact fun x mem off hx => first.clear x mem off (second.clear x mem off hx)
  · have one := first.cost
    have two := second.cost
    omega

theorem AfterAt.after (h : AfterAt 12 t A E selected p q spent) :
    After t A E selected p q spent :=
  ⟨h.cycle,h.left,h.right,h.markers,h.retained,h.sound,h.keep,h.clear,h.cost⟩

theorem After.at_twelve (h : After t A E selected p q spent) :
    AfterAt 12 t A E selected p q spent :=
  ⟨h.cycle,h.left,h.right,h.markers,h.retained,h.sound,h.keep,h.clear,h.cost⟩

end Inherit

namespace Restore.Batch

/-- All jobs at a layer have marker numbers bounded by the layer's cutoff,
and together they cover all positive markers through this cutoff. -/
structure CurrentAt (bound : ℕ) (t : Track G P σ) (A : Frame t) (E : Finset V)
    (jobs : Batch t) (p : (Over G).Walk a a) : Prop where
  apart : jobs.Pairwise (Apart t)
  ready : ∀ j ∈ jobs, Ready t p j
  small : ∀ j ∈ jobs, j.1 ≤ bound
  markers : ∀ m : ℕ, 0 < m → m ≤ bound → .inr m ∈ p.support → ∃ j ∈ jobs, m = j.1
  rail : ∀ j ∈ jobs, ∀ i ≤ t.p.length, t.p.getVert i ∈ region A E →
    ¬ j.2.file.OnRail j.2.port i ∧ i ≠ j.2.stop
  external : ∀ j ∈ jobs, ∀ x ∈ region A E, x ∉ P → .inl x ∉ j.2.exterior

end Restore.Batch

variable {bound : ℕ}

namespace Restore.Batch.CurrentAt

variable {t : Track G P σ} {A : Frame t} {jobs : Batch t} {j : Job t}

theorem pop (cur : CurrentAt bound t A E (j :: jobs) p)
    (step : j.2.Result (.inr j.1) p q) : CurrentAt bound t A E jobs q := by
  have ap := List.pairwise_cons.mp cur.apart
  refine ⟨ap.2, fun k hk => (cur.ready k (List.mem_cons_of_mem j hk)).follow (ap.1 k hk) step,
    fun k hk => cur.small k (List.mem_cons_of_mem j hk), ?_,
    fun k hk => cur.rail k (List.mem_cons_of_mem j hk),
    fun k hk => cur.external k (List.mem_cons_of_mem j hk)⟩
  intro m hm small mem
  obtain ⟨old,ne⟩ := (cur.ready j List.mem_cons_self).marker_subset step mem
  obtain ⟨k,hk,e⟩ := cur.markers m hm small old
  rcases List.mem_cons.mp hk with rfl | hk'
  · exact (ne e).elim
  · exact ⟨k,hk',e⟩

theorem retain_marker (cur : CurrentAt bound t A E (j :: jobs) p)
    (step : j.2.Result (.inr j.1) p q) (m : ℕ) (big : bound < m)
    (e : Sym2 (V ⊕ ℕ)) (he : e ∈ p.edges) (hm : .inr m ∈ e) : e ∈ q.edges := by
  have small := cur.small j List.mem_cons_self
  apply step.keep_off he
  · intro hj
    have ne : (Sum.inr j.1 : V ⊕ ℕ) ≠ .inr m :=
      fun h => (Nat.ne_of_lt (small.trans_lt big)) (Sum.inr.inj h)
    obtain rfl := (Sym2.mem_and_mem_iff ne).mp ⟨hj,hm⟩
    exact p.adj_of_mem_edges he
  · exact fun h => marker_off t m (Walk.mem_support_of_mem_edges h hm)

/-- Resolve exactly the jobs of the current test. The cost in the returned
certificate is the sum of the individual allowances. -/
theorem replay (cur : CurrentAt bound t A E jobs p)
    (sites : Selected t A E coords selected)
    (hp : p.IsCycle) (left : s(.inl t.x,.inr 0) ∈ p.edges)
    (right : s(.inl t.y,.inr 0) ∈ p.edges)
    (long : (jobs.map (cost t)).sum + 2 ≤ p.length) :
    ∃ (v : V ⊕ ℕ) (q : (Over G).Walk v v),
      AfterAt bound t A E selected p q (jobs.map (cost t)).sum := by
  induction jobs generalizing a with
  | nil =>
    refine ⟨_,p,hp,left,right,?_,fun _ _ _ h _ => h,fun _ _ _ h => h,
      fun _ _ _ _ _ h => h,fun _ _ _ h => h,Nat.le_add_right _ _⟩
    intro m hm
    by_cases zero : m = 0
    · exact Or.inl zero
    by_cases small : m ≤ bound
    · obtain ⟨j,hj,_⟩ := cur.markers m (Nat.pos_of_ne_zero zero) small hm
      exact (List.not_mem_nil hj).elim
    · exact Or.inr ⟨Nat.lt_of_not_ge small,hm⟩
  | cons j rest ih =>
    rw [List.map_cons,List.sum_cons,cost] at long ⊢
    have ready := cur.ready j List.mem_cons_self
    obtain ⟨b,q,step⟩ := Work.restore _ j.2 (t.hp.map (embed_injective G))
      (ready.clean hp (by omega))
    have nz : (Sum.inr j.1 : V ⊕ ℕ) ≠ .inr 0 :=
      fun h => (Nat.ne_of_gt ready.pos) (Sum.inr.inj h)
    have l := step.keep_formal left (by simp) nz (marker_off t 0)
    have h := step.keep_formal right (by simp) nz (marker_off t 0)
    have len := step.length
    obtain ⟨v,d,ans⟩ := ih (cur.pop step) step.cycle l h (by omega)
    refine ⟨v,d,ans.cycle,ans.left,ans.right,?_,?_,?_,?_,?_,?_⟩
    · intro m hm
      exact (ans.markers m hm).imp_right fun ⟨big,mem⟩ =>
        ⟨big,(ready.marker_subset step mem).1⟩
    · exact fun m big e he hm => ans.retained m big e (cur.retain_marker step m big e he hm) hm
    · intro i hi mem ok
      have away := cur.rail j List.mem_cons_self i hi mem
      apply ans.sound i hi mem
      exact step.sound i (by rwa [Walk.length_map]) away.1 away.2 ok
    · intro band hb i li iu old
      apply ans.keep band hb i li iu
      have h' := iu.trans_le (sites.bound band hb)
      have mem : t.p.getVert i ∈ region A E :=
        sites.clean band hb (t.mem_span.mpr ⟨_,li,iu.le,rfl⟩)
      rw [← rail_edge_eq] at old ⊢
      exact step.keep_edge (t.hp.map (embed_injective G)) (marker_off t _)
        (by rwa [Walk.length_map]) old (Or.inl (cur.rail j List.mem_cons_self i h'.le mem).1)
    · intro x hx off hd
      rcases step.support _ (ans.clear x hx off hd) with h' | h' | ⟨i,_,eq⟩
      · exact h'
      · exact (cur.external j List.mem_cons_self x hx off h').elim
      · rw [Walk.getVert_map,embed_apply] at eq
        exact (off (Sum.inl.inj eq ▸ t.mem i)).elim
    · have cost := ans.cost
      omega

end Restore.Batch.CurrentAt

end LargeTransversals.Upper.Search

end

section

/-! # Composing the two groups of immediate resolutions -/

namespace LargeTransversals.Upper.Search.Inherit

open SimpleGraph Splice Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D E : Finset V}
    {σ cap spent spent' : ℕ} {t : Track G P σ} {A : Frame t} {S : Supply t A D cap}
    {selected : Finset Band} {uses : List Gate}
    {u v w : V ⊕ ℕ} {p : (Over G).Walk u u} {q : (Over G).Walk v v} {r : (Over G).Walk w w}

/-- The checkpoint reserves both the old region and the immediate parents.
After these parents have been resolved the original old region suffices. -/
theorem Checkpoint.finish (h : Checkpoint S E selected uses p q spent)
    (k : After t A E selected q r spent') : After t A E selected p r (spent + spent') := by
  have sub : region A E ⊆ shield S E uses := subset_union_left
  refine ⟨k.cycle,k.left,k.right,?_,?_,?_,?_,?_,?_⟩
  · intro m hm
    rcases k.markers m hm with e | ⟨big,mem⟩
    · exact Or.inl e
    · exact Or.inr ⟨big,((h.markers m mem).resolve_left (by omega)).2⟩
  · intro m big e he inc
    exact k.retained m big e (h.retained m (by omega) e he inc) inc
  · exact fun i hi mem s => k.sound i hi mem (h.sound i hi (sub mem) s)
  · exact fun b hb i lo hi mem => k.keep b hb i lo hi (h.keep b hb i lo hi mem)
  · exact fun x mem off hx => h.clear x (sub mem) off (k.clear x mem off hx)
  · have one := h.cost
    have two := k.cost
    omega

end LargeTransversals.Upper.Search.Inherit

end
