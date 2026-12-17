module

public import LPTLCT.Upper.Search.InheritSupply
public import LPTLCT.Upper.Search.RestoreCables

@[expose] public section

section

/-! # Separation of the current histories from older reservations -/

namespace LargeTransversals.Upper.Search.Restore.Batch

open SimpleGraph Splice Inherit

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {a : V ⊕ ℕ}

/-- The most recent group resolves exactly the active positive markers
through 12, before opening any marker of a previous generation. -/
structure Current (t : Track G P σ) (A : Frame t) (E : Finset V)
    (jobs : Batch t) (p : (Over G).Walk a a) : Prop where
  apart : jobs.Pairwise (Apart t)
  ready : ∀ j ∈ jobs, Ready t p j
  small : ∀ j ∈ jobs, j.1 ≤ 12
  markers : ∀ m : ℕ, 0 < m → m ≤ 12 → .inr m ∈ p.support → ∃ j ∈ jobs, m = j.1
  rail : ∀ j ∈ jobs, ∀ i ≤ t.p.length, t.p.getVert i ∈ region A E →
    ¬ j.2.file.OnRail j.2.port i ∧ i ≠ j.2.stop
  external : ∀ j ∈ jobs, ∀ x ∈ region A E, x ∉ P → .inl x ∉ j.2.exterior

end LargeTransversals.Upper.Search.Restore.Batch

end

section

/-! # Closing the restoration interface with the actual replay procedure -/

namespace LargeTransversals.Upper.Search.Restore

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u w : V}
    {P : Finset V} {σ : ℕ}

theorem Work.restore (r : G.Walk u w) : Work.Resolution r :=
  Work.resolve (File.resolve r)

theorem Batch.complete (t : Track G P σ) : Batch.Exclusion t :=
  Batch.exclusion (Work.restore _)

end LargeTransversals.Upper.Search.Restore

end

section

/-!
# Passing the current jobs to a previous generation

The initial circuit already includes the ancestor markers, whose number
and positions need not be exposed. While the current jobs are replayed,
all of those incidences and all selected starting intervals survive.
-/

namespace LargeTransversals.Upper.Search

open SimpleGraph Finset Splice Inherit Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {a b : V ⊕ ℕ} {p : (Over G).Walk a a} {q : (Over G).Walk b b}
    {E : Finset V} {coords : Finset ℕ} {selected : Finset Band}

namespace Restore.Batch.Current

variable {t : Track G P σ} {A : Frame t} {jobs : Batch t} {j : Job t}

theorem pop (cur : Current t A E (j :: jobs) p)
    (step : j.2.Result (.inr j.1) p q) : Current t A E jobs q := by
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

theorem retain_marker (cur : Current t A E (j :: jobs) p)
    (step : j.2.Result (.inr j.1) p q) (m : ℕ) (big : 12 < m)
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
theorem replay (cur : Current t A E jobs p)
    (res : Work.Resolution (t.p.map (embed G))) (sites : Selected t A E coords selected)
    (hp : p.IsCycle) (left : s(.inl t.x,.inr 0) ∈ p.edges)
    (right : s(.inl t.y,.inr 0) ∈ p.edges)
    (long : (jobs.map (cost t)).sum + 2 ≤ p.length) :
    ∃ (v : V ⊕ ℕ) (q : (Over G).Walk v v),
      After t A E selected p q (jobs.map (cost t)).sum := by
  induction jobs generalizing a with
  | nil =>
    refine ⟨_,p,hp,left,right,?_,fun _ _ _ h _ => h,fun _ _ _ h => h,
      fun _ _ _ _ _ h => h,fun _ _ _ h => h,Nat.le_add_right _ _⟩
    intro m hm
    by_cases zero : m = 0
    · exact Or.inl zero
    by_cases small : m ≤ 12
    · obtain ⟨j,hj,_⟩ := cur.markers m (Nat.pos_of_ne_zero zero) small hm
      exact (List.not_mem_nil hj).elim
    · exact Or.inr ⟨Nat.lt_of_not_ge small,hm⟩
  | cons j rest ih =>
    rw [List.map_cons,List.sum_cons,cost] at long ⊢
    have ready := cur.ready j List.mem_cons_self
    obtain ⟨b,q,step⟩ := res j.2 (t.hp.map (embed_injective G))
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

end Restore.Batch.Current

namespace Inherit

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {d : ArmParams}
    {z : Arms G F X σ d} {M cap r : ℕ} {pos : Fin r → ℕ} {cs : List Cut}
    {A : Frame z.t} {jobs : Batch z.t}

/-- Apply the ancestor exclusion of a trial after replaying a group of
ordinary current contacts. -/
theorem Trial.exclude_batch (trial : Trial z M cap A pos cs E coords selected p)
    (cur : Batch.Current z.t A E jobs p)
    (gain : (z.hi-z.lo) + loss cs + 12*M*cap + (jobs.map (Batch.cost z.t)).sum + σ <
      z.d.length) : False := by
  have l := trial.gain
  have le : 6*M*cap ≤ 12*M*cap := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨_,_,ans⟩ := cur.replay (Work.restore _) trial.sites trial.cycle trial.left trial.right (by omega)
  exact trial.exclude gain ans

end Inherit
end LargeTransversals.Upper.Search

end

section

/-! # Embedding a head or a pivot in the graph with temporary markers -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice

variable {V : Type*} {G : SimpleGraph V} {s t v : V}
    {r : G.Walk s t} {T g x : ℕ} {A B : Window} {M : Mask V} {z : V ⊕ ℕ}

namespace Mask

variable [DecidableEq V]

def over (G : SimpleGraph V) (M : Mask V) : Mask (V ⊕ ℕ) where
  starts := M.starts
  body := M.body
  incident := M.incident
  outside := M.outside.image (embed G)

@[simp] theorem over_starts (G : SimpleGraph V) (M : Mask V) : (M.over G).starts = M.starts := rfl
@[simp] theorem over_body (G : SimpleGraph V) (M : Mask V) : (M.over G).body = M.body := rfl
@[simp] theorem over_incident (G : SimpleGraph V) (M : Mask V) :
    (M.over G).incident = M.incident := rfl

@[simp] theorem over_track (G : SimpleGraph V) (M : Mask V) (A B : Window) :
    (M.over G).track A B = M.track A B := rfl

@[simp] theorem over_outside (G : SimpleGraph V) (M : Mask V) :
    (M.over G).outside = M.outside.image (embed G) := rfl

@[simp] theorem over_used (M : Mask V) (r : G.Walk s t) :
    (M.over G).used (r.map (embed G)) = (M.used r).image (embed G) := by
  rw [used,used,over_outside,over_starts,over_body]
  conv_rhs => rw [image_union,image_image]
  have e : (r.map (embed G)).getVert = (embed G) ∘ r.getVert :=
    funext (Walk.getVert_map _ _)
  rw [e]

@[simp] theorem over_critical (M : Mask V) (r : G.Walk s t) :
    (M.over G).critical (r.map (embed G)) = (M.critical r).image (embed G) := by
  rw [critical,critical,over_outside,over_incident,image_union,image_image]
  have e : (r.map (embed G)).getVert = (embed G) ∘ r.getVert :=
    funext (Walk.getVert_map _ _)
  rw [e]

theorem Valid.over (h : M.Valid r A B) : (M.over G).Valid (r.map (embed G)) A B where
  first := by rw [Walk.length_map]; exact h.first
  second := by rw [Walk.length_map]; exact h.second
  separate := h.separate
  issued := h.issued
  inside := h.inside
  regular := by rw [Walk.length_map]; exact h.regular
  external := by
    intro y hy mem
    rw [over_outside,mem_image] at hy
    obtain ⟨a,ha,rfl⟩ := hy
    rw [Walk.support_map,List.mem_map] at mem
    obtain ⟨b,hb,e⟩ := mem
    exact h.external a ha (embed_injective G e ▸ hb)

end Mask

variable [DecidableEq V] {F H : Restore.File ℕ r}

theorem interior_over_iff (F : Restore.File ℕ r) (z : V ⊕ ℕ) :
    Interior F.over z ↔ ∃ u, Interior F u ∧ embed G u = z := by
  constructor
  · rintro ⟨i,y,hy,mem⟩
    rw [File.over_link, Cable.overTo_inside, mem_image] at mem
    obtain ⟨a,ha,e⟩ := mem
    exact ⟨a,⟨i,y,hy,ha⟩,e⟩
  · rintro ⟨a,⟨i,y,hy,ha⟩,rfl⟩
    refine ⟨i,y,hy,?_⟩
    change embed G a ∈ ((F.link i y hy).overTo (Walk.getVert_map (embed G) r y).symm).inside
    rw [Cable.overTo_inside]
    exact mem_image_of_mem _ ha

theorem Bounds.over (h : Bounds M A T F) : Bounds (M.over G) A T F.over where
  early := h.early
  source := h.source
  ordinary := h.ordinary
  exterior := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := (interior_over_iff _ _).mp hz
    rw [Mask.over_outside]
    exact mem_image_of_mem _ (h.exterior _ hu)

namespace Head

def overTo (a : Head r v) (eq : embed G v = z) : Head (r.map (embed G)) z where
  F := a.F.over
  c := a.c.overTo eq
  budget := a.budget
  ready := a.ready.overTo eq

abbrev over (a : Head r v) : Head (r.map (embed G)) (.inl v) := a.overTo rfl

abbrev overAt (a : Head r (r.getVert x)) :
    Head (r.map (embed G)) ((r.map (embed G)).getVert x) :=
  a.overTo (Walk.getVert_map (embed G) r x).symm

@[simp] theorem overTo_file (a : Head r v) (eq : embed G v = z) : (a.overTo eq).F = a.F.over := rfl
@[simp] theorem overTo_c (a : Head r v) (eq : embed G v = z) : (a.overTo eq).c = a.c.overTo eq := rfl
@[simp] theorem overTo_budget (a : Head r v) (eq : embed G v = z) :
    (a.overTo eq).budget = a.budget := rfl

theorem overTo_off (a : Head r v) (eq : embed G v = z) (w : V ⊕ ℕ) :
    (a.overTo eq).Off w ↔ ∃ u, a.Off u ∧ embed G u = w := by
  rw [Off,overTo_c,Cable.overTo_inside,mem_image,overTo_file,interior_over_iff]
  constructor
  · rintro (⟨u,hu,e⟩ | ⟨u,hu,e⟩)
    · exact ⟨u,Or.inl hu,e⟩
    · exact ⟨u,Or.inr hu,e⟩
  · rintro ⟨u,hu,e⟩
    exact hu.imp (fun h => ⟨u,h,e⟩) (fun h => ⟨u,h,e⟩)

variable {a : Head r v}

theorem Bounded.overTo (h : a.Bounded M A T) (eq : embed G v = z) :
    (a.overTo eq).Bounded (M.over G) A T where
  toBounds := h.toBounds.over
  length := h.length
  last := by
    rw [overTo_c,Cable.overTo_inside,Mask.over_outside]
    exact image_mono _ h.last

theorem Bounded.over (h : a.Bounded M A T) : a.over.Bounded (M.over G) A T :=
  h.overTo rfl

theorem Bounded.overAt {a : Head r (r.getVert x)} (h : a.Bounded M A T) :
    a.overAt.Bounded (M.over G) A T :=
  h.overTo _

end Head

namespace Pivot

def over (a : Pivot r x) : Pivot (r.map (embed G)) x where
  F := a.F.over
  bound := by rw [Walk.length_map]; exact a.bound
  source := a.source

@[simp] theorem over_file (a : Pivot r x) : a.over.F = a.F.over := rfl

theorem Bounded.over {a : Pivot r x} (h : a.Bounded M A T g) :
    a.over.Bounded (M.over G) A T g := ⟨h.toBounds.over,h.length⟩

end Pivot
end LargeTransversals.Upper.Search.Forbid

end

section

/-! # Initial circuit for a list of provisional edges and the actual detours -/

namespace LargeTransversals.Upper.Search.Splice

open SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {σ r : ℕ} {a : ArmParams}

/-- The ordinary letters are represented by distinct, positive markers.
The remaining letters are already realized by physical detours. -/
structure Provisional (z : Arms G F X σ a) (p : Fin r → Fin a.q) (cs : List Cut)
    (base : ℕ) {u : V ⊕ ℕ} (c : (Over G).Walk u u) : Prop where
  cycle : c.IsCycle
  left : s(.inl z.t.x,.inr 0) ∈ c.edges
  right : s(.inl z.t.y,.inr 0) ∈ c.edges
  ordinary : ∀ b < base, ∀ x, port cs b x → s(.inl (z.t.p.getVert x),.inr (b+1)) ∈ c.edges
  markers : ∀ m, .inr m ∈ c.support → m = 0 ∨ ∃ b < base, m = b + 1 ∧ ∃ x, port cs b x
  outside : ∀ x, x ∉ z.P → .inl x ∈ c.support →
    x ∈ z.d.support ∨ ∃ i, x ∈ (z.links.link (p i)).verts
  rails : ∀ i < z.t.p.length, keep cs i → Splice.railEdge z.t i ∈ c.edges
  sound : ∀ i ≤ z.t.p.length, (∀ b, ¬ port cs b i) → Restore.Sound (z.t.p.map (embed G)) c i
  gain : z.t.p.length + 2 + z.d.length ≤ c.length + (z.hi-z.lo) + loss cs

def Provision (z : Arms G F X σ a) : Prop :=
  ∀ {r : ℕ} (p : Fin r → Fin a.q) (cs : List Cut) (base : ℕ),
    Layout z.t.p.length cs → Exposed cs (z.rootPos ∘ p) base →
    (r = 2 ∨ r = 4 ∨ r = 6) →
    StrictMono (fun i => z.d.tail.support.idxOf (z.links.link (p i)).x) →
    ∃ (u : V ⊕ ℕ) (c : (Over G).Walk u u), Provisional z p cs base c

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Inserting one marker for each ordinary letter

There is no fixed bound on the number of letters. Distinct letters have
different ends by the geometric ordering of the cuts, and each temporary
marker has a private positive number.
-/

namespace LargeTransversals.Upper.Search.Splice.Provisional

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
    {t : Track G P σ} {cs : List Cut} {a b base : ℕ} {wire : ℕ → Stitch t}

structure Ordinary (t : Track G P σ) (cs : List Cut) (a : ℕ) (s : Stitch t) : Prop where
  valid : s.Valid
  ends : ∀ i, s.hasEnd i ↔ port cs a i
  edges : ∀ i, port cs a i → s(.inl (t.p.getVert i),.inr (a+1)) ∈ s.path.edges
  vertices : ∀ z ∈ s.path.support, z = .inr (a+1) ∨
    ∃ i, port cs a i ∧ z = .inl (t.p.getVert i)

theorem make_ordinary (layout : Layout t.p.length cs) (ha : a ∈ letters (cutWord cs)) :
    ∃ s : Stitch t, Ordinary t cs a s := by
  obtain ⟨x,y,xy,ends⟩ := layout.pair ha
  have left := (ends x).mpr (Or.inl rfl)
  have right := (ends y).mpr (Or.inr rfl)
  have lx := layout.port_le left
  have ly := layout.port_le right
  have diff : t.p.getVert x ≠ t.p.getVert y := fun h => xy.ne (t.hp.getVert_injOn lx ly h)
  let path : (Over G).Walk (.inl (t.p.getVert x)) (.inl (t.p.getVert y)) :=
    .cons (real_marker (i := a+1)) (.cons marker_real .nil)
  let s : Stitch t := ⟨x,y,path⟩
  have support : s.path.support = [.inl (t.p.getVert x),.inr (a+1),.inl (t.p.getVert y)] := rfl
  have verts : ∀ z ∈ s.path.support, z = .inr (a+1) ∨
      ∃ i, port cs a i ∧ z = .inl (t.p.getVert i) := by
    intro z hz
    rw [support,List.mem_cons,List.mem_cons,List.mem_singleton] at hz
    exact hz.elim (fun e => Or.inr ⟨_,left,e⟩)
      (fun h => h.imp_right (fun e => ⟨_,right,e⟩))
  refine ⟨s,⟨xy.ne,lx,ly,?_,?_,?_⟩,fun i => (ends i).symm,?_,verts⟩
  · rw [Walk.isPath_def,support]
    simp [diff]
  · intro i hi hz
    rcases verts _ hz with e | ⟨j,hj,e⟩
    · contradiction
    · obtain rfl := t.hp.getVert_injOn hi (layout.port_le hj) (Sum.inl.inj e)
      exact (ends i).mp hj
  · rw [support]
    simp
  · intro i hi
    have es : s.path.edges = [s(.inl (t.p.getVert x),.inr (a+1)),
        s(.inr (a+1),.inl (t.p.getVert y))] := rfl
    rw [es,List.mem_cons,List.mem_singleton]
    rcases (ends i).mp hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr Sym2.eq_swap

/-- The detours of the physical cycle are fixed independently of the
ordinary letters. -/
structure Mixed (t : Track G P σ) (cs : List Cut) (base : ℕ)
    (det wire : ℕ → Stitch t) : Prop where
  ordinary : ∀ a, a < base → a ∈ letters (cutWord cs) → Ordinary t cs a (wire a)
  same : ∀ a, base ≤ a → wire a = det a

theorem mix (layout : Layout t.p.length cs) (base : ℕ) (det : ℕ → Stitch t) :
    ∃ wire, Mixed t cs base det wire := by
  classical
  have ex (i : ℕ) : ∃ s : Stitch t,
      (i < base → i ∈ letters (cutWord cs) → Ordinary t cs i s) ∧
      (base ≤ i → s = det i) := by
    by_cases active : i < base ∧ i ∈ letters (cutWord cs)
    · obtain ⟨s,hs⟩ := make_ordinary layout active.2
      exact ⟨s,fun _ _ => hs,fun h => (Nat.not_lt_of_ge h active.1).elim⟩
    · exact ⟨det i,fun h m => (active ⟨h,m⟩).elim,fun _ => rfl⟩
  choose wire spec using ex
  exact ⟨wire,fun i => (spec i).1,fun i => (spec i).2⟩

theorem Ordinary.disjoint {s d : Stitch t} (ord : Ordinary t cs a s)
    (layout : Layout t.p.length cs) (valid : d.Valid)
    (ends : ∀ i, d.hasEnd i ↔ port cs b i) (ne : a ≠ b)
    (fresh : .inr (a+1) ∉ d.path.support) :
    s.path.support.Disjoint d.path.support := by
  apply List.disjoint_left.mpr
  intro z hz hd
  rcases ord.vertices z hz with rfl | ⟨i,hi,rfl⟩
  · exact fresh hd
  · have other := (ends i).mp (valid.outside i (layout.port_le hi) hd)
    exact ne (layout.geometry.port_unique hi other)

end LargeTransversals.Upper.Search.Splice.Provisional

end
