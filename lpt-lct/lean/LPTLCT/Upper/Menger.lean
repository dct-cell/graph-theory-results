module

public import LPTLCT.Lower.Foundation

@[expose] public section

section

/-! # Vertex-disjoint connections, with deletion of endpoints allowed -/

namespace LargeTransversals.Upper

open Finset SimpleGraph

variable {V : Type*}

/-- An oriented A--B path that meets each terminal set only at the prescribed end.
On A ∩ B this convention allows exactly the singleton path. -/
structure Link (G : SimpleGraph V) (A B : Finset V) where
  x : V
  y : V
  hx : x ∈ A
  hy : y ∈ B
  p : G.Walk x y
  isPath : p.IsPath
  left : ∀ v ∈ A, v ∈ p.support → v = x
  right : ∀ v ∈ B, v ∈ p.support → v = y

variable {G : SimpleGraph V} {A B : Finset V}

/-- Every walk starting and ending on the indicated sets hits S. -/
def Separator (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ B → ∀ p : G.Walk x y, ∃ v ∈ S, v ∈ p.support

variable [DecidableEq V]

namespace Link

/-- The vertices of a link, including its ends. -/
def verts (l : Link G A B) : Finset V := l.p.support.toFinset

@[simp] theorem mem_verts {l : Link G A B} {v : V} :
    v ∈ l.verts ↔ v ∈ l.p.support := List.mem_toFinset

@[simp] theorem x_mem (l : Link G A B) : l.x ∈ l.verts :=
  mem_verts.mpr l.p.start_mem_support

@[simp] theorem y_mem (l : Link G A B) : l.y ∈ l.verts :=
  mem_verts.mpr l.p.end_mem_support

@[simp] theorem card_verts (l : Link G A B) : l.verts.card = l.p.length + 1 := by
  rw [verts, List.toFinset_card_of_nodup l.isPath.support_nodup, Walk.length_support]

end Link

/-- A family of k A--B paths, vertex-disjoint even at their ends. -/
structure Linkage (G : SimpleGraph V) (A B : Finset V) (k : ℕ) where
  link : Fin k → Link G A B
  disjoint : Pairwise (fun i j => Disjoint (link i).verts (link j).verts)

namespace Linkage

variable {k : ℕ}

/-- All vertices occupied by the linkage. -/
def verts (L : Linkage G A B k) : Finset V := univ.biUnion fun i => (L.link i).verts

@[simp] theorem mem_verts {L : Linkage G A B k} {v : V} :
    v ∈ L.verts ↔ ∃ i, v ∈ (L.link i).verts := by simp only [verts, mem_biUnion, mem_univ, true_and]

theorem x_injective (L : Linkage G A B k) : Function.Injective fun i => (L.link i).x := by
  intro i j h
  by_contra ne
  change (L.link i).x = (L.link j).x at h
  exact Finset.disjoint_left.mp (L.disjoint ne) (L.link i).x_mem (h.symm ▸ (L.link j).x_mem)

theorem y_injective (L : Linkage G A B k) : Function.Injective fun i => (L.link i).y := by
  intro i j h
  by_contra ne
  change (L.link i).y = (L.link j).y at h
  exact Finset.disjoint_left.mp (L.disjoint ne) (L.link i).y_mem (h.symm ▸ (L.link j).y_mem)

theorem le_separator (L : Linkage G A B k) {S : Finset V} (hs : Separator G A B S) : k ≤ S.card := by
  choose f hf hmem using fun i => hs (L.link i).hx (L.link i).hy (L.link i).p
  have hi : Function.Injective f := by
    intro i j he
    by_contra ne
    apply disjoint_left.mp (L.disjoint ne) (Link.mem_verts.mpr (hmem i))
    exact Link.mem_verts.mpr (he.symm ▸ hmem j)
  simpa using card_le_card_of_injOn f (s := (univ : Finset (Fin k))) (t := S)
    (fun i _ => hf i) hi.injOn

end Linkage
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset

/-!
# Integral min-cost flow

The capacity of each directed arc is finite or unrestricted. Balance is expressed
by testing against all integer-valued functions on the nodes. We keep a dual
potential with nonnegative reduced costs on all residual arcs. For an increase
by one unit, take a largest set of nodes with certificates of tight reachability
from the source. A positive minimum slack on its boundary can be absorbed by a
potential shift, without invalidating any of the certificates inside it.
-/

namespace Menger

/-- A directed network with nonnegative integral arc costs; `none` means
unrestricted capacity. Parallel arcs and self-loops are permitted. -/
structure Net (W E : Type*) where
  tail : E → W
  head : E → W
  cap : E → Option ℕ
  cost : E → ℕ

namespace Net

variable {W E : Type*} (N : Net W E)

/-- A forward residual arc is available. -/
def Room (e : E) (x : ℤ) : Prop :=
  ∀ c : ℕ, N.cap e = some c → x < c

/-- Capacity constraints on a single arc. -/
structure Fits (e : E) (x : ℤ) : Prop where
  lo : 0 ≤ x
  hi : ∀ c : ℕ, N.cap e = some c → x ≤ c

/-- Nonnegative reduced cost on the forward and reverse residual arcs. -/
structure Sound (p : W → ℤ) (e : E) (x : ℤ)  : Prop extends N.Fits e x where
  forward : N.Room e x → p (N.head e) - p (N.tail e) ≤ N.cost e
  backward : 0 < x → (N.cost e : ℤ) ≤ p (N.head e) - p (N.tail e)

/-- The cut has no outward residual arc. -/
structure Blocked (f : E → ℤ) (S : Finset W) : Prop where
  forward : ∀ e, N.tail e ∈ S → N.head e ∉ S → ¬N.Room e (f e)
  backward : ∀ e, N.head e ∈ S → N.tail e ∉ S → f e = 0

variable [Fintype E]

/-- The sum of potential differences, with multiplicity. -/
def test (f : E → ℤ) (h : W → ℤ) : ℤ :=
  ∑ e, f e * (h (N.head e) - h (N.tail e))

/-- Conservation at every node, with source s and sink t. -/
def Sends (s t : W) (k : ℕ) (f : E → ℤ) : Prop :=
  ∀ h : W → ℤ, N.test f h = (k : ℤ) * (h t - h s)

/-- An integral flow and a dual feasible potential. -/
structure Priced (s t : W) (k : ℕ) (f : E → ℤ) (p : W → ℤ) : Prop where
  sends : N.Sends s t k f
  sound : ∀ e, N.Sound p e (f e)

/-- Each node of S can receive one additional unit from s without altering the
flow outside S, and the same potential works for all these augmentations. -/
private structure Reached (s : W) (f : E → ℤ) (p : W → ℤ) (S : Finset W) : Prop where
  source : s ∈ S
  sound : ∀ e, N.Sound p e (f e)
  witness : ∀ v ∈ S, ∃ g : E → ℤ,
    (∀ e, N.Sound p e (g e)) ∧
    (∀ e, g e ≠ f e → N.tail e ∈ S ∧ N.head e ∈ S) ∧
    (∀ h : W → ℤ, N.test g h = N.test f h + (h v - h s))

variable {N} {s t : W} {k : ℕ} {f : E → ℤ} {p : W → ℤ} {S : Finset W}

private lemma singleton_reached (h : ∀ e, N.Sound p e (f e)) : N.Reached s f p {s} := by
  refine ⟨mem_singleton_self _, h, ?_⟩
  intro v hv
  obtain rfl := mem_singleton.mp hv
  exact ⟨f, h, fun _ ne => (ne rfl).elim, fun _ => by simp⟩

/-- Available boundary steps and their slacks. -/
private def Step (N : Net W E) (f : E → ℤ) (p : W → ℤ) (S : Finset W) (d : ℕ) : Prop :=
  ∃ e, (N.tail e ∈ S ∧ N.head e ∉ S ∧ N.Room e (f e) ∧
        (N.cost e : ℤ) - (p (N.head e) - p (N.tail e)) = d) ∨
       (N.head e ∈ S ∧ N.tail e ∉ S ∧ 0 < f e ∧
        p (N.head e) - p (N.tail e) - (N.cost e : ℤ) = d)

omit [Fintype E] in
private lemma step_exists (sound : ∀ e, N.Sound p e (f e)) (free : ¬N.Blocked f S) :
    ∃ d, N.Step f p S d := by
  by_contra no
  apply free
  constructor
  · intro e hi ho avail
    have := (sound e).forward avail
    exact no ⟨((N.cost e : ℤ) - (p (N.head e) - p (N.tail e))).toNat, e,
      Or.inl ⟨hi, ho, avail, by omega⟩⟩
  · intro e hi ho
    by_contra ne
    have pos := lt_of_le_of_ne (sound e).lo (Ne.symm ne)
    have := (sound e).backward pos
    exact no ⟨(p (N.head e) - p (N.tail e) - (N.cost e : ℤ)).toNat, e,
      Or.inr ⟨hi, ho, pos, by omega⟩⟩

private lemma shift_step (h : N.Reached s f p S) (free : ¬N.Blocked f S) :
    ∃ q, N.Reached s f q S ∧ N.Step f q S 0 := by
  classical
  have ex := step_exists h.sound free
  let d := Nat.find ex
  have least : ∀ z, N.Step f p S z → d ≤ z := fun _ hz => Nat.find_min' ex hz
  let q (v : W) := p v + if v ∈ S then 0 else (d : ℤ)
  have feasible : ∀ e, N.Sound q e (f e) := by
    intro e
    have he := h.sound e
    refine ⟨he.toFits, ?_, ?_⟩
    · intro avail
      have b := he.forward avail
      by_cases h₁ : N.tail e ∈ S
      · by_cases h₂ : N.head e ∈ S
        · simpa [q,h₁,h₂] using b
        · have hz := least ((N.cost e : ℤ) - (p (N.head e) - p (N.tail e))).toNat
            ⟨e, Or.inl ⟨h₁,h₂,avail,by omega⟩⟩
          simp only [q, ite_eq_left h₁, ite_eq_right h₂]
          omega
      · simp only [q, ite_eq_right h₁]
        split <;> omega
    · intro pos
      have b := he.backward pos
      by_cases h₁ : N.head e ∈ S
      · by_cases h₂ : N.tail e ∈ S
        · simpa [q,h₁,h₂] using b
        · have hz := least (p (N.head e) - p (N.tail e) - (N.cost e : ℤ)).toNat
            ⟨e, Or.inr ⟨h₁,h₂,pos,by omega⟩⟩
          simp only [q, ite_eq_left h₁, ite_eq_right h₂]
          omega
      · simp only [q, ite_eq_right h₁]
        split <;> omega
  refine ⟨q, ⟨h.source, feasible, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨g,good,inside,hg⟩ := h.witness v hv
    refine ⟨g,?_,inside,hg⟩
    intro e
    by_cases eq : g e = f e
    · rw [eq]
      exact feasible e
    obtain ⟨h₁,h₂⟩ := inside e eq
    exact ⟨(good e).toFits, by simpa [q,h₁,h₂] using (good e).forward,
      by simpa [q,h₁,h₂] using (good e).backward⟩
  · have step : N.Step f p S d := Nat.find_spec ex
    obtain ⟨e,⟨h₁,h₂,a,hc⟩ | ⟨h₁,h₂,a,hc⟩⟩ := step
    · refine ⟨e,Or.inl ⟨h₁,h₂,a,?_⟩⟩
      simp only [q,ite_eq_left h₁,ite_eq_right h₂]
      omega
    · refine ⟨e,Or.inr ⟨h₁,h₂,a,?_⟩⟩
      simp only [q,ite_eq_left h₁,ite_eq_right h₂]
      omega

private lemma extend_reached [DecidableEq W] (h : N.Reached s f p S)
    {u v : W} (hu : u ∈ S) (hv : v ∉ S) (e : E) (a : ℤ)
    (touch : N.tail e ∈ insert v S ∧ N.head e ∈ insert v S)
    (outer : ¬(N.tail e ∈ S ∧ N.head e ∈ S))
    (ok : N.Sound p e (f e + a))
    (eq : ∀ r : W → ℤ, a * (r (N.head e) - r (N.tail e)) = r v - r u) :
    N.Reached s f p (insert v S) := by
  classical
  refine ⟨mem_insert_of_mem h.source, h.sound, ?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · obtain ⟨g,good,inside,hg⟩ := h.witness u hu
    have he : g e = f e := by
      by_contra hne
      exact outer (inside e hne)
    let z (i : E) := g i + if i = e then a else 0
    refine ⟨z,?_,?_,?_⟩
    · intro i
      by_cases hi : i = e
      · subst i
        simpa [z,he] using ok
      · simpa [z,hi] using good i
    · intro i hne
      by_cases hi : i = e
      · exact hi.symm ▸ touch
      · obtain ⟨ha,hb⟩ := inside i (by simpa [z,hi] using hne)
        exact ⟨mem_insert_of_mem ha,mem_insert_of_mem hb⟩
    · intro r
      have hz : N.test z r = N.test g r + a * (r (N.head e) - r (N.tail e)) := by
        simp [test,z,add_mul,sum_add_distrib,ite_mul]
      rw [hz,eq,hg]
      omega
  · obtain ⟨g,good,inside,hg⟩ := h.witness w hw
    refine ⟨g,good,?_,hg⟩
    intro i hne
    exact ⟨mem_insert_of_mem (inside i hne).1,mem_insert_of_mem (inside i hne).2⟩

private lemma grow (h : N.Reached s f p S) (free : ¬N.Blocked f S) :
    ∃ T q, N.Reached s f q T ∧ S.card < T.card := by
  classical
  obtain ⟨q,hq,e,⟨hi,ho,a,hc⟩ | ⟨hi,ho,a,hc⟩⟩ := shift_step h free
  · refine ⟨insert (N.head e) S,q,?_,by simp [card_insert_of_notMem ho]⟩
    refine extend_reached hq hi ho e 1 ⟨mem_insert_of_mem hi,mem_insert_self _ _⟩
      (fun r => ho r.2) ?_ (by simp)
    have b := (hq.sound e).lo
    refine ⟨⟨by omega,?_⟩, fun _ => by omega, fun _ => by omega⟩
    intro c hcap
    have := a c hcap
    omega
  · refine ⟨insert (N.tail e) S,q,?_,by simp [card_insert_of_notMem ho]⟩
    refine extend_reached hq hi ho e (-1) ⟨mem_insert_self _ _,mem_insert_of_mem hi⟩
      (fun r => ho r.1) ?_ (fun _ => by ring)
    refine ⟨⟨by omega,?_⟩, fun _ => by omega, fun _ => by omega⟩
    intro c hcap
    have := (hq.sound e).hi c hcap
    omega

/-- An integral flow of value k with a matching potential, or a smaller
integral flow with a saturated cut. -/
theorem solve [Fintype W] (N : Net W E) (s t : W) (k : ℕ) :
    (∃ f p, N.Priced s t k f p) ∨
      ∃ m < k, ∃ f p S, N.Priced s t m f p ∧ s ∈ S ∧ t ∉ S ∧ N.Blocked f S := by
  classical
  induction k with
  | zero =>
    left
    refine ⟨fun _ => 0,fun _ => 0,fun h => by simp [test],?_⟩
    intro e
    exact ⟨⟨le_rfl,fun _ _ => by simp⟩,fun _ => by simp, by simp⟩
  | succ k ih =>
    rcases ih with ⟨f,p,H⟩ | ⟨m,lt,cut⟩
    · let pool := (univ : Finset W).powerset.filter (fun U => ∃ q, N.Reached s f q U)
      have iff_mem (U) : U ∈ pool ↔ ∃ q, N.Reached s f q U := by simp [pool]
      have live : pool.Nonempty := ⟨{s},(iff_mem _).mpr ⟨p,singleton_reached H.sound⟩⟩
      obtain ⟨S,hs,best⟩ := exists_max_image pool card live
      obtain ⟨q,hq⟩ := (iff_mem S).mp hs
      by_cases ht : t ∈ S
      · obtain ⟨g,good,_,hg⟩ := hq.witness t ht
        left
        refine ⟨g,q,?_,good⟩
        intro r
        rw [hg,H.sends,Nat.cast_succ,add_mul,one_mul]
      · right
        refine ⟨k,Nat.lt_succ_self _,f,q,S,⟨H.sends,hq.sound⟩,hq.source,ht,?_⟩
        by_contra free
        obtain ⟨T,r,hr,bigger⟩ := grow hq free
        exact bigger.not_ge (best T ((iff_mem T).mpr ⟨r,hr⟩))
    · exact Or.inr ⟨m,lt.trans (Nat.lt_succ_self _),cut⟩

/-- A boundary saturated outward and empty inward precludes a larger flow. -/
theorem Blocked.maximal (cut : N.Blocked f S) (hs : s ∈ S) (ht : t ∉ S)
    (hf : N.Sends s t k f) {l : ℕ} {g : E → ℤ}
    (hg : N.Sends s t l g) (fit : ∀ e, N.Fits e (g e)) : l ≤ k := by
  classical
  let r (v : W) : ℤ := if v ∈ S then 0 else 1
  have h : N.test g r ≤ N.test f r := by
    apply sum_le_sum
    intro e _
    by_cases hi : N.tail e ∈ S <;> by_cases ho : N.head e ∈ S
    · simp [r,hi,ho]
    · simp only [r,ite_eq_left hi,ite_eq_right ho,sub_zero,mul_one]
      have sat := cut.forward e hi ho
      by_contra! lt
      exact sat (fun c hc => lt.trans_le ((fit e).hi _ hc))
    · have lo := (fit e).lo
      simp [r,hi,ho,cut.backward e ho hi,lo]
    · simp [r,hi,ho]
  rw [hg,hf] at h
  simpa [r,hs,ht] using h

/-- Reduced-cost optimality implies ordinary integral cost optimality. -/
theorem Priced.minimal (opt : N.Priced s t k f p) {g : E → ℤ}
    (hg : N.Sends s t k g) (fit : ∀ e, N.Fits e (g e)) :
    ∑ e, f e * (N.cost e : ℤ) ≤ ∑ e, g e * (N.cost e : ℤ) := by
  have h : (∑ e, f e * (N.cost e : ℤ)) - N.test f p ≤
      (∑ e, g e * (N.cost e : ℤ)) - N.test g p := by
    rw [test, test, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_sub,← mul_sub]
    rcases lt_trichotomy (f e) (g e) with lt|eq|gt
    · exact mul_le_mul_of_nonneg_right lt.le <| sub_nonneg.mpr <|
        (opt.sound e).forward (fun _ hc => lt.trans_le ((fit e).hi _ hc))
    · rw [eq]
    · exact mul_le_mul_of_nonpos_right gt.le <| sub_nonpos.mpr <|
        (opt.sound e).backward ((fit e).lo.trans_lt gt)
  rw [hg,opt.sends] at h
  omega

end Net
end Menger
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

namespace Menger

/-! # The split-vertex network -/

/-- Its left ports are inputs (including the sink); right ports are outputs
(including the source). -/
abbrev Port (V : Type*) := Option V ⊕ Option V

/-- A split arc at a vertex, or an unrestricted connecting wire. -/
abbrev Pipe (V : Type*) := V ⊕ (Option V × Option V)

abbrev source {V : Type*} : Port V := .inr none
abbrev sink {V : Type*} : Port V := .inl none
abbrev input {V : Type*} (v : V) : Port V := .inl (some v)
abbrev output {V : Type*} (v : V) : Port V := .inr (some v)

/-- A path-packing problem, allowing a set of forbidden vertices. -/
structure Query (V : Type*) where
  G : SimpleGraph V
  A : Finset V
  B : Finset V
  avoid : Finset V

variable {V : Type*} {k : ℕ}

namespace Query

/-- A permitted wire from an output to an input. -/
def Allowed (Q : Query V) : Option V → Option V → Prop
  | none, none => False
  | none, some y => y ∈ Q.A ∧ y ∉ Q.avoid
  | some x, none => x ∈ Q.B ∧ x ∉ Q.avoid
  | some x, some y => Q.G.Adj x y ∧ x ∉ Q.avoid ∧ y ∉ Q.avoid

/-- Each split arc has unit capacity and cost. Other arcs have zero cost. -/
noncomputable def network (Q : Query V) : Net (Port V) (Pipe V) := by
  classical
  exact {
    tail := Sum.elim input (fun a => .inr a.1)
    head := Sum.elim output (fun a => .inl a.2)
    cap := Sum.elim (fun _ => some 1)
      (fun a => if Q.Allowed a.1 a.2 then none else some 0)
    cost := Sum.elim (fun _ => 1) (fun _ => 0) }

theorem room_wire (Q : Query V) (x y : Option V) (z : ℤ) (h : Q.Allowed x y) :
    Q.network.Room (.inr (x,y)) z := by
  simp [Net.Room,network,h]

theorem allowed_wire (Q : Query V) {x y : Option V} {z : ℤ}
    (fit : Q.network.Fits (.inr (x,y)) z) (pos : 0 < z) : Q.Allowed x y := by
  by_contra no
  exact pos.not_ge (by simpa using fit.hi 0 (by simp [network,no]))

end Query

variable [Fintype V] {Q : Query V}

/-- A priced integral flow in the split-vertex network. -/
structure System (Q : Query V) (k : ℕ) where
  f : Pipe V → ℤ
  p : Port V → ℤ
  cert : Q.network.Priced source sink k f p

namespace System

variable (R : System Q k)

abbrev use (v : V) := R.f (.inl v)
abbrev wire (u v : Option V) := R.f (.inr (u,v))
abbrev Live (u v : Option V) := 0 < R.wire u v

theorem nonneg (u v) : 0 ≤ R.wire u v := (R.cert.sound _).lo

theorem use_le_one (v : V) : R.use v ≤ 1 := by
  simpa only [Nat.cast_one] using (R.cert.sound (.inl v)).hi 1 rfl

theorem allowed {u v} (h : R.Live u v) : Q.Allowed u v :=
  Q.allowed_wire (R.cert.sound _).toFits h

theorem wire_le {u v} (h : Q.Allowed u v) : R.p (.inl v) ≤ R.p (.inr u) := by
  have hc := (R.cert.sound _).forward (Q.room_wire u v (R.wire u v) h)
  change R.p (.inl v) - R.p (.inr u) ≤ ((0 : ℕ) : ℤ) at hc
  omega

theorem wire_eq {u v} (h : R.Live u v) : R.p (.inl v) = R.p (.inr u) := by
  have hc := (R.cert.sound (.inr (u,v))).backward h
  change ((0 : ℕ) : ℤ) ≤ R.p (.inl v) - R.p (.inr u) at hc
  have := R.wire_le (R.allowed h)
  omega

theorem split_lt {v} (pos : 0 < R.use v) : R.p (input v) < R.p (output v) := by
  have hc := (R.cert.sound (.inl v)).backward pos
  change ((1 : ℕ) : ℤ) ≤ R.p (output v) - R.p (input v) at hc
  omega

/-- The incidence identity separated into split and wire terms. -/
theorem balance (a b : Option V → ℤ) :
    (∑ v, R.use v * (b (some v) - a (some v))) +
    (∑ u, ∑ v, R.wire u v * (a v - b u)) = k * (a none - b none) := by
  have h := R.cert.sends (Sum.elim a b)
  rw [Net.test, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  exact h

theorem into (v : V) : ∑ u, R.wire u (some v) = R.use v := by
  classical
  have h := R.balance (fun z => if z = some v then 1 else 0) (fun _ => 0)
  simp [mul_ite, sum_ite_eq', mul_neg] at h
  rw [Fintype.sum_option]
  omega

theorem outof (v : V) : ∑ u, R.wire (some v) u = R.use v := by
  classical
  have h := R.balance (fun _ => 0) (fun z => if z = some v then 1 else 0)
  rw [sum_comm (f := fun u y => R.wire u y * ((0 : ℤ) - if u = some v then 1 else 0))] at h
  simp [mul_ite, sum_ite_eq', mul_neg] at h
  rw [Fintype.sum_option]
  omega

theorem total : ∑ v : V, R.wire none (some v) = k := by
  classical
  have h := R.balance (fun _ => 0) (fun z => if z = none then 1 else 0)
  have z : R.wire none none = 0 := by
    by_contra ne
    exact R.allowed (lt_of_le_of_ne (R.nonneg _ _) (Ne.symm ne))
  rw [sum_comm (f := fun u v => R.wire u v * ((0 : ℤ) - if u = none then 1 else 0))] at h
  simp [mul_ite, sum_ite_eq', mul_neg,Fintype.sum_option,z] at h
  omega

theorem into_le (u : Option V) (v : V) : R.wire u (some v) ≤ R.use v := by
  rw [← R.into]
  exact single_le_sum (fun i _ => R.nonneg i _) (mem_univ _)

theorem outof_le (v : V) (u : Option V) : R.wire (some v) u ≤ R.use v := by
  rw [← R.outof]
  exact single_le_sum (fun i _ => R.nonneg _ i) (mem_univ _)

theorem in_unique {u w : Option V} {v : V} (hu : R.Live u (some v))
    (hw : R.Live w (some v)) : u = w := by
  by_contra ne
  have h := add_le_sum (s := univ) (fun i _ => R.nonneg i (some v))
    (mem_univ _) (mem_univ _) ne
  rw [R.into] at h
  have := R.use_le_one v
  unfold Live at *
  omega

theorem out_unique {u w : Option V} {v : V} (hu : R.Live (some v) u)
    (hw : R.Live (some v) w) : u = w := by
  by_contra ne
  have h := add_le_sum (s := univ) (fun i _ => R.nonneg (some v) i)
    (mem_univ _) (mem_univ _) ne
  rw [R.outof] at h
  have := R.use_le_one v
  unfold Live at *
  omega

theorem prev {v : V} (pos : 0 < R.use v) : ∃ u, R.Live u (some v) := by
  obtain ⟨u,_,ne⟩ := exists_ne_zero_of_sum_ne_zero ((R.into v).trans_ne pos.ne')
  exact ⟨u,lt_of_le_of_ne (R.nonneg _ _) (Ne.symm ne)⟩

theorem next {v : V} (pos : 0 < R.use v) : ∃ u, R.Live (some v) u := by
  obtain ⟨u,_,ne⟩ := exists_ne_zero_of_sum_ne_zero ((R.outof v).trans_ne pos.ne')
  exact ⟨u,lt_of_le_of_ne (R.nonneg _ _) (Ne.symm ne)⟩

def starts : Finset V := univ.filter fun v => R.Live none (some v)

@[simp] theorem mem_starts {v} : v ∈ R.starts ↔ R.Live none (some v) := by simp [starts]

theorem starts_card : R.starts.card = k := by
  have h : ∑ v : V, R.wire none (some v) =
      ∑ v : V, if R.Live none (some v) then (1 : ℤ) else 0 := by
    apply sum_congr rfl
    intro v _
    have := (R.into_le none v).trans (R.use_le_one v)
    have := R.nonneg none (some v)
    unfold Live
    split <;> omega
  rw [R.total,sum_boole] at h
  exact_mod_cast h.symm

end System
end Menger
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

namespace Menger

/-!
# Reading a linkage from a flow

Every occupied vertex has a unique incoming and outgoing positive wire.
Their potentials telescope, strictly increasing on each split vertex.
This removes any possibility of a circulating component.
-/

namespace System

variable {V : Type*} [Fintype V] {Q : Query V} {k : ℕ}
variable (R : System Q k)

/-- A positive chain starting at an actual source wire. -/
inductive From (x : V) : V → Prop
  | first (h : R.Live none (some x)) : From x x
  | more {v z} (hv : From x v) (h : R.Live (some v) (some z)) : From x z

/-- A walk following the positive wires until an actual sink wire. -/
inductive Trace : {x y : V} → Q.G.Walk x y → Prop
  | nil {x} (h : R.Live (some x) none) : Trace (.nil : Q.G.Walk x x)
  | cons {x v y} {a : Q.G.Adj x v} {p : Q.G.Walk v y}
      (h : R.Live (some x) (some v)) (t : Trace p) : Trace (.cons a p)

variable {R} {x y z : V} {p : Q.G.Walk x y}

theorem From.unique (h : R.From x z) (g : R.From y z) : x = y := by
  induction h with
  | first h =>
    cases g with
    | first => rfl
    | more _ h' => cases R.in_unique h h'
  | more _ h ih =>
    cases g with
    | first h' => cases R.in_unique h h'
    | more g' h' =>
      have he := Option.some.inj (R.in_unique h h')
      exact ih (he.symm ▸ g')

theorem has_origin (R : System Q k) {v} (pos : 0 < R.use v) : ∃ x, R.From x v := by
  classical
  by_contra no
  let bad := univ.filter (fun z => 0 < R.use z ∧ ¬∃ x, R.From x z)
  obtain ⟨z,hz,best⟩ := exists_min_image bad (fun u => R.p (input u))
    ⟨v,mem_filter.mpr ⟨mem_univ _,pos,no⟩⟩
  obtain ⟨_,hp,miss⟩ := mem_filter.mp hz
  obtain ⟨_|u,h⟩ := R.prev hp
  · exact miss ⟨z,.first h⟩
  · have hu := lt_of_lt_of_le h (R.outof_le u (some z))
    have lt : R.p (input u) < R.p (input z) :=
      (R.split_lt hu).trans_eq (R.wire_eq h).symm
    apply lt.not_ge
    refine best u (mem_filter.mpr ⟨mem_univ _,hu,?_⟩)
    rintro ⟨x,hx⟩
    exact miss ⟨x,.more hx h⟩

theorem has_trace (R : System Q k) {v} (pos : 0 < R.use v) :
    ∃ y, ∃ p : Q.G.Walk v y, R.Trace p := by
  classical
  by_contra no
  let bad := univ.filter (fun z => 0 < R.use z ∧ ¬∃ y, ∃ p : Q.G.Walk z y, R.Trace p)
  obtain ⟨z,hz,best⟩ := exists_max_image bad (fun u => R.p (input u))
    ⟨v,mem_filter.mpr ⟨mem_univ _,pos,no⟩⟩
  obtain ⟨_,hp,miss⟩ := mem_filter.mp hz
  obtain ⟨_|u,h⟩ := R.next hp
  · exact miss ⟨z, .nil, .nil h⟩
  · have hu := lt_of_lt_of_le h (R.into_le (some z) u)
    have lt : R.p (input z) < R.p (input u) :=
      (R.split_lt hp).trans_eq (R.wire_eq h).symm
    apply lt.not_ge
    refine best u (mem_filter.mpr ⟨mem_univ _,hu,?_⟩)
    rintro ⟨y,p,hp'⟩
    exact miss ⟨y,.cons (R.allowed h).1 p,.cons h hp'⟩

namespace Trace

theorem finish (t : R.Trace p) : R.Live (some y) none := by
  induction t with
  | nil h => exact h
  | cons _ _ ih => exact ih

theorem used (t : R.Trace p) : 0 < R.use x := by
  cases t with
  | nil h => exact lt_of_lt_of_le h (R.outof_le _ _)
  | cons h _ => exact lt_of_lt_of_le h (R.outof_le _ _)

theorem clean (t : R.Trace p) (hz : z ∈ p.support) : z ∉ Q.avoid := by
  induction t with
  | nil h =>
    simp only [Walk.support_nil,List.mem_singleton] at hz
    subst z
    exact (R.allowed h).2
  | cons h _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (R.allowed h).2.1
    · exact ih hz

theorem left (t : R.Trace p) (hz : z ∈ p.support) :
    z = x ∨ R.p (input x) < R.p (input z) := by
  induction t with
  | nil => exact Or.inl (by simpa using hz)
  | @cons x v y a p h t ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · have lt : R.p (input x) < R.p (input v) :=
        (R.split_lt (lt_of_lt_of_le h (R.outof_le _ _))).trans_eq (R.wire_eq h).symm
      right
      rcases ih hz with rfl | gt
      · exact lt
      · exact lt.trans gt

theorem right (t : R.Trace p) (hz : z ∈ p.support) :
    z = y ∨ R.p (output z) < R.p (output y) := by
  induction t generalizing z with
  | nil => exact Or.inl (by simpa using hz)
  | @cons x v y a p h t ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · right
      have lt : R.p (output z) < R.p (output v) :=
        (R.wire_eq h).symm.trans_lt (R.split_lt t.used)
      rcases ih p.start_mem_support with eq | gt
      · exact eq ▸ lt
      · exact lt.trans gt
    · exact ih hz

theorem path (t : R.Trace p) : p.IsPath := by
  induction t with
  | nil => exact .nil
  | @cons x v y a p h t ih =>
    apply ih.cons
    intro hx
    rcases t.left hx with eq | lt
    · exact a.ne eq
    · exact lt.not_ge ((R.split_lt (lt_of_lt_of_le h (R.outof_le _ _))).le.trans_eq
        (R.wire_eq h).symm)

theorem origin (t : R.Trace p) {u} (root : R.From u x) (hz : z ∈ p.support) :
    R.From u z := by
  induction t with
  | nil =>
    simp only [Walk.support_nil,List.mem_singleton] at hz
    exact hz.symm ▸ root
  | cons h _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact root
    · exact ih (.more root h) hz

theorem closed (t : R.Trace p) {u} (hu : u ∈ p.support)
    (h : R.Live (some u) (some z)) : z ∈ p.support := by
  induction t with
  | nil e =>
    simp only [Walk.support_nil,List.mem_singleton] at hu
    subst u
    cases R.out_unique h e
  | @cons x v y a p e t ih =>
    rw [Walk.support_cons,List.mem_cons]
    right
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Option.some.inj (R.out_unique h e)]
      exact p.start_mem_support
    · exact ih hu

theorem from_mem (t : R.Trace p) (root : R.From x z) : z ∈ p.support := by
  induction root with
  | first => exact p.start_mem_support
  | more _ h ih => exact t.closed ih h

/-- The first and last vertices are the only ones on their respective
terminal sets, because the split arcs strictly increase the potential. -/
def link (t : R.Trace p) (h : R.Live none (some x)) : Link Q.G Q.A Q.B where
  x := x
  y := y
  hx := (R.allowed h).1
  hy := (R.allowed t.finish).1
  p := p
  isPath := t.path
  left := by
    intro v hv hz
    rcases t.left hz with eq | lt
    · exact eq
    have l := R.wire_le (u := none) (v := some v) ⟨hv,t.clean hz⟩
    exact (lt.not_ge (l.trans_eq (R.wire_eq h).symm)).elim
  right := by
    intro v hv hz
    rcases t.right hz with eq | lt
    · exact eq
    have l := R.wire_le (u := some v) (v := none) ⟨hv,t.clean hz⟩
    exact (lt.not_ge ((R.wire_eq t.finish).symm.trans_le l)).elim

end Trace

theorem From.start (h : R.From x z) : R.Live none (some x) := by
  induction h with
  | first e => exact e
  | more _ _ ih => exact ih

/-- Extract each unit separately, with the coverage needed for duality. -/
theorem extract [DecidableEq V] (R : System Q k) :
    ∃ L : Linkage Q.G Q.A Q.B k,
      (∀ i, R.Live none (some (L.link i).x)) ∧
      (∀ i, R.Trace (L.link i).p) ∧
      (∀ v, 0 < R.use v → v ∈ L.verts) := by
  let e := (Finset.equivFinOfCardEq R.starts_card).symm
  let x (i) := (e i).val
  have root (i) : R.Live none (some (x i)) := R.mem_starts.mp (e i).property
  choose y p active using fun i => R.has_trace (lt_of_lt_of_le (root i) (R.into_le _ _))
  let l (i) := (active i).link (root i)
  have apart : Pairwise fun i j => Disjoint (l i).verts (l j).verts := by
    intro i j ne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    have hi' := (active i).origin (.first (root i)) (Link.mem_verts.mp hi)
    have hj' := (active j).origin (.first (root j)) (Link.mem_verts.mp hj)
    exact ne (e.injective (Subtype.ext (hi'.unique hj')))
  refine ⟨⟨l,apart⟩,root,active,?_⟩
  intro v pos
  obtain ⟨u,hu⟩ := R.has_origin pos
  obtain ⟨i,hi⟩ := e.surjective ⟨u,R.mem_starts.mpr hu.start⟩
  have eq : x i = u := congrArg Subtype.val hi
  exact Linkage.mem_verts.mpr ⟨i, Link.mem_verts.mpr ((active i).from_mem (eq.symm ▸ hu))⟩

end System
end Menger
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset
open SimpleGraph

namespace Menger

/-! # A cut in the split network gives a genuine vertex separator. -/

variable {V : Type*} [Fintype V] [DecidableEq V] {Q : Query V} {k : ℕ}

/-- Vertices for which the unit-capacity arc crosses the cut. -/
def boundary (S : Finset (Port V)) :=
  univ.filter (fun v => input v ∈ S ∧ output v ∉ S)

@[simp] theorem mem_boundary {S : Finset (Port V)} {v : V} :
    v ∈ boundary S ↔ input v ∈ S ∧ output v ∉ S := by simp [boundary]

namespace System

variable {R : System Q k} {S : Finset (Port V)}

omit [DecidableEq V] in
theorem wire_closed (cut : Q.network.Blocked R.f S) {u v : Option V}
    (h : Q.Allowed u v) (hu : Sum.inr u ∈ S) : Sum.inl v ∈ S := by
  by_contra ho
  exact cut.forward (.inr (u,v)) hu ho (Q.room_wire _ _ _ h)

theorem boundary_separator (cut : Q.network.Blocked R.f S) (hs : source ∈ S) (ht : sink ∉ S) :
    Separator Q.G Q.A Q.B (Q.avoid ∪ boundary S) := by
  have walk {x y} (p : Q.G.Walk x y)
      (clear : ∀ v ∈ p.support, v ∉ Q.avoid ∧ v ∉ boundary S)
      (hin : input x ∈ S) : output y ∈ S := by
    induction p with
    | @nil v =>
      by_contra hout
      exact (clear v (Walk.start_mem_support _)).2 (mem_boundary.mpr ⟨hin,hout⟩)
    | @cons u v z h p ih =>
      have hu := clear u (Walk.start_mem_support _)
      have sub : ∀ t ∈ p.support, t ∉ Q.avoid ∧ t ∉ boundary S :=
        fun t ht => clear t (List.mem_cons_of_mem _ ht)
      have out : output u ∈ S := by
        by_contra no
        exact hu.2 (mem_boundary.mpr ⟨hin,no⟩)
      exact ih sub (wire_closed cut (u := some u) (v := some v)
        ⟨h,hu.1,(sub v p.start_mem_support).1⟩ out)
  intro x y hx hy p
  by_contra no
  have clear (v) (h : v ∈ p.support) : v ∉ Q.avoid ∧ v ∉ boundary S :=
    ⟨fun hv => no ⟨v,mem_union_left _ hv,h⟩,fun hv => no ⟨v,mem_union_right _ hv,h⟩⟩
  have hin := wire_closed cut (u := none) (v := some x) ⟨hx,(clear x p.start_mem_support).1⟩ hs
  exact ht (wire_closed cut (u := some y) (v := none) ⟨hy,(clear y p.end_mem_support).1⟩
    (walk p clear hin))

theorem boundary_card (cut : Q.network.Blocked R.f S) (hs : source ∈ S) (ht : sink ∉ S) :
    (boundary S).card = k := by
  let a (z : Option V) : ℤ := if Sum.inl z ∈ S then 0 else 1
  let b (z : Option V) : ℤ := if Sum.inr z ∈ S then 0 else 1
  have h := R.balance a b
  have hw (u v) : R.wire u v * (a v - b u) = 0 := by
    by_cases zero : R.wire u v = 0
    · rw [zero,zero_mul]
    have allowed := R.allowed (lt_of_le_of_ne (R.nonneg _ _) (Ne.symm zero))
    have iff : Sum.inl v ∈ S ↔ Sum.inr u ∈ S :=
      ⟨fun hv => by
        by_contra no
        exact zero (cut.backward (.inr (u,v)) hv no), wire_closed cut allowed⟩
    simp [a,b,iff]
  have split (v : V) : R.use v * (b (some v) - a (some v)) =
      if input v ∈ S ∧ output v ∉ S then (1 : ℤ) else 0 := by
    change R.use v * ((if output v ∈ S then 0 else 1) -
      (if input v ∈ S then 0 else 1)) = _
    by_cases hi : input v ∈ S <;> by_cases ho : output v ∈ S
    · simp [hi,ho]
    · simp only [hi,ho,not_false_eq_true,and_self,ite_true,ite_false,sub_zero,mul_one]
      have up := R.use_le_one v
      by_contra ne
      apply cut.forward (.inl v) hi ho
      intro c hc
      change some 1 = some c at hc
      obtain rfl := Option.some.inj hc
      change R.use v < ((1 : ℕ) : ℤ)
      omega
    · have zero : R.use v = 0 := cut.backward (.inl v) ho hi
      simp [hi,zero]
    · simp [hi,ho]
  have ha : a none = 1 := by simp only [a,ite_eq_right (show Sum.inl none ∉ S from ht)]
  have hb : b none = 0 := by simp only [b,ite_eq_left (show Sum.inr none ∈ S from hs)]
  simp only [hw,split,ha,hb,sum_const_zero,add_zero,sub_zero,mul_one,sum_boole] at h
  exact_mod_cast h

end System

/-- For every problem, either a full flow with integral prices exists or
a smaller set of allowed vertices together with the forbidden set separates. -/
theorem solve (Q : Query V) (k : ℕ) :
    Nonempty (System Q k) ∨
      ∃ T : Finset V, T.card < k ∧ Separator Q.G Q.A Q.B (Q.avoid ∪ T) := by
  rcases Q.network.solve source sink k with ⟨f,p,h⟩ | ⟨m,lt,f,p,S,h,hs,ht,cut⟩
  · exact Or.inl ⟨⟨f,p,h⟩⟩
  · let R : System Q m := ⟨f,p,h⟩
    exact Or.inr ⟨boundary S,(System.boundary_card (R := R) cut hs ht).trans_lt lt,
      System.boundary_separator (R := R) cut hs ht⟩

end Menger
end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset

open SimpleGraph

/-! # Menger's theorem, including singletons on the intersection of the ends -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {A B S : Finset V} {k : ℕ}

/-- Menger's theorem after removing S. The paths are walks of the original
graph, so no transport from an induced graph is necessary. -/
theorem linkage_avoiding
    (h : ∀ T, Separator G A B (S ∪ T) → k ≤ T.card) :
    ∃ L : Linkage G A B k, ∀ i, Disjoint (L.link i).verts S := by
  rcases Menger.solve ⟨G,A,B,S⟩ k with yes | ⟨T,lt,cut⟩
  · obtain ⟨R⟩ := yes
    obtain ⟨L,_,active,_⟩ := R.extract
    refine ⟨L,fun i => Finset.disjoint_left.mpr ?_⟩
    intro v hv
    exact (active i).clean (Link.mem_verts.mp hv)
  · exact (lt.not_ge (h T cut)).elim

/-- The endpoint-deletion version of Menger's theorem. -/
theorem linkage_of_separators (h : ∀ S, Separator G A B S → k ≤ S.card) :
    Nonempty (Linkage G A B k) := by
  obtain ⟨L,_⟩ := linkage_avoiding (S := ∅) (G := G) (A := A) (B := B) (k := k)
    (fun T hT => h T (by simpa using hT))
  exact ⟨L⟩

/-- Either k vertex-disjoint paths exist or fewer than k vertices hit every
A--B walk. The alternatives are mutually exclusive by `Linkage.le_separator`. -/
theorem menger (G : SimpleGraph V) (A B : Finset V) (k : ℕ) :
    Nonempty (Linkage G A B k) ∨ ∃ S : Finset V, S.card < k ∧ Separator G A B S := by
  by_cases h : ∀ S, Separator G A B S → k ≤ S.card
  · exact Or.inl (linkage_of_separators h)
  push Not at h
  obtain ⟨S,hit,small⟩ := h
  exact Or.inr ⟨S,small,hit⟩

theorem linkage_iff_separators :
    Nonempty (Linkage G A B k) ↔ ∀ S, Separator G A B S → k ≤ S.card :=
  ⟨fun ⟨L⟩ _ hs => L.le_separator hs, linkage_of_separators⟩

end LargeTransversals.Upper

end

section

namespace LargeTransversals.Upper

open Finset

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V} {k : ℕ}

/-!
# Integer vertex prices and potential intervals

The length of an interval at v is the unit price of using v plus its
nonnegative congestion toll. The selected links tile the full priced distance.
-/

/-- A dual certificate for a linkage, in interval form. -/
structure Prices [DecidableEq V] (L : Linkage G A B k) where
  price : V → ℕ
  lo : V → ℕ
  hi : V → ℕ
  value : ℕ
  width : ∀ v, hi v = lo v + (1 + price v)
  off : ∀ v, v ∉ L.verts → price v = 0
  source : ∀ x ∈ A, lo x = 0
  sink : ∀ y ∈ B, value ≤ hi y
  overlap : ∀ {x y}, G.Adj x y → lo y ≤ hi x
  tight : ∀ i, (L.link i).p.support.IsChain (fun u v => hi u = lo v)
  finish : ∀ i, hi (L.link i).y = value

namespace Menger.System

variable [Fintype V] {Q : Query V} {x y : V} (R : System Q k)

/-- Excess of the potential rise across a split arc over the unit cost. -/
def toll (v : V) : ℕ := (R.p (output v) - R.p (input v) - 1).toNat

/-- The left endpoint is truncated at zero outside the routed flow. -/
def low (v : V) : ℕ := (R.p (input v) - R.p source).toNat

def high (v : V) : ℕ := R.low v + (1 + R.toll v)

def level : ℕ := (R.p sink - R.p source).toNat

theorem toll_used {v} (h : R.toll v ≠ 0) : 0 < R.use v := by
  by_contra! no
  have room : Q.network.Room (.inl v) (R.use v) := by
    intro c hc
    change some 1 = some c at hc
    obtain rfl := Option.some.inj hc
    omega
  have hc := (R.cert.sound _).forward room
  change R.p (output v) - R.p (input v) ≤ ((1 : ℕ) : ℤ) at hc
  unfold toll at h
  omega

theorem low_zero (h : x ∈ Q.A) (hx : x ∉ Q.avoid) : R.low x = 0 := by
  have b : R.p (input x) ≤ R.p source := R.wire_le (u := none) (v := some x) ⟨h,hx⟩
  unfold low
  omega

theorem upper (v) : R.p (output v) - R.p source ≤ (R.high v : ℤ) := by
  unfold high low toll
  omega

theorem high_sink (h : y ∈ Q.B) (hy : y ∉ Q.avoid) : R.level ≤ R.high y := by
  have b : R.p sink ≤ R.p (output y) := R.wire_le (u := some y) (v := none) ⟨h,hy⟩
  have := R.upper y
  unfold level
  omega

theorem overlap (a : Q.G.Adj x y) (hx : x ∉ Q.avoid) (hy : y ∉ Q.avoid) :
    R.low y ≤ R.high x := by
  have b : R.p (input y) ≤ R.p (output x) :=
    R.wire_le (u := some x) (v := some y) ⟨a,hx,hy⟩
  have := R.upper x
  unfold low
  omega

theorem high_eq {v} (pos : 0 < R.use v) (h : R.p source ≤ R.p (input v)) :
    R.high v = (R.p (output v) - R.p source).toNat := by
  have := R.split_lt pos
  unfold high low toll
  omega

variable {R} {p : Q.G.Walk x y}

theorem Trace.intervals (t : R.Trace p) (pos : R.p source ≤ R.p (input x)) :
    p.support.IsChain (fun u v => R.high u = R.low v) ∧ R.high y = R.level := by
  induction t with
  | @nil x h =>
    have e : R.p sink = R.p (output x) := R.wire_eq h
    refine ⟨by simp,?_⟩
    rw [R.high_eq (lt_of_lt_of_le h (R.outof_le _ _)) pos,level,e]
  | @cons x v y a p h t ih =>
    have live := lt_of_lt_of_le h (R.outof_le _ _)
    have e : R.p (input v) = R.p (output x) := R.wire_eq h
    obtain ⟨chain,finish⟩ := ih ((pos.trans (R.split_lt live).le).trans_eq e.symm)
    refine ⟨?_,finish⟩
    rw [Walk.support_cons, ← p.cons_tail_support,List.isChain_cons_cons]
    refine ⟨?_,by rwa [p.cons_tail_support]⟩
    rw [R.high_eq live pos,low,e]

end Menger.System

variable [Fintype V] [DecidableEq V]

/-- An integral vertex-price certificate can be chosen whenever there
are k disjoint links, including k = 0 and overlapping terminal sets. -/
theorem priced_linkage (h : Nonempty (Linkage G A B k)) :
    ∃ L : Linkage G A B k, Nonempty (Prices L) := by
  rcases Menger.solve ⟨G,A,B,∅⟩ k with yes | ⟨T,lt,cut⟩
  · obtain ⟨R⟩ := yes
    obtain ⟨L,starts,active,cover⟩ := R.extract
    have chains (i) := (active i).intervals (R.wire_eq (starts i)).symm.le
    refine ⟨L, ⟨⟨R.toll,R.low,R.high,R.level,fun _ => rfl,?_,?_,?_,?_,
      fun i => (chains i).1,fun i => (chains i).2⟩⟩⟩
    · intro v hv
      by_contra ne
      exact hv (cover v (R.toll_used ne))
    · exact fun x hx => R.low_zero hx (notMem_empty _)
    · exact fun y hy => R.high_sink hy (notMem_empty _)
    · exact fun a => R.overlap a (notMem_empty _) (notMem_empty _)
  · obtain ⟨M⟩ := h
    exact (lt.not_ge (M.le_separator (by simpa using cut : Separator G A B T))).elim

end LargeTransversals.Upper

end
