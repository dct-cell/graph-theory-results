module

public import LPTLCT.Lower.Foundation

@[expose] public section

section

/-!
# Breaking the graph of changes into short paths

This file proves the parity and covering step of §5 for the edge-indexed
network of §6. An incidence at either end of an edge counts towards degree.
The two optional path ends may be in the very same block. In that case
the decomposition keeps the singleton at that block.
-/

namespace LargeTransversals.Switching.Network
open Finset Comparison

variable {E V : Type*} {g : Network E V} {x y z v : V}
    {l a b : List E} {e : E} {ℓ : ℕ}

section Vertices
variable [DecidableEq V]

/-- The degree of a vertex in the network restricted to the edges in `F`.
Loops contribute twice. -/
def cutDegree (g : Network E V) (F : Finset E) (v : V) : ℕ :=
  (F.filter (fun e => g.left e = v)).card + (F.filter (fun e => g.right e = v)).card

/-- Endpoint multiplicities. A closed competitor has no ends. -/
def endDegree (ends : Option (V × V)) (v : V) : ℕ :=
  match ends with
  | none => 0
  | some (x,y) => (if x = v then 1 else 0) + (if y = v then 1 else 0)

/-- The list of vertices traced by a run, starting at `x`. -/
def runList (g : Network E V) (x : V) : List E → List V
  | [] => [x]
  | e::l => x :: g.runList (if g.left e = x then g.right e else g.left e) l

theorem runList_step (h : g.step e x y) (l : List E) :
    g.runList x (e::l) = x :: g.runList y l := by
  rw [runList]
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · simp [hx,hy]
  rw [hx,hy]
  split <;> simp_all

@[simp] theorem runList_length (g : Network E V) (x : V) (l : List E) :
    (g.runList x l).length = l.length + 1 := by
  induction l generalizing x <;> simp_all [runList]

theorem runList_start (g : Network E V) (x : V) (l : List E) : x ∈ g.runList x l := by
  cases l <;> simp [runList]

theorem Run.finish_mem (p : g.Run x y l) : y ∈ g.runList x l := by
  induction p with
  | nil => simp [runList]
  | cons h _ ih => rw [runList_step h]; exact List.mem_cons_of_mem _ ih

theorem Run.pivot (p : g.Run x y l) (hv : v ∈ g.runList x l) :
    ∃ a b, l = a ++ b ∧ g.Run x v a ∧ g.Run v y b := by
  induction p with
  | nil =>
    simp [runList] at hv
    subst v
    exact ⟨[],[],rfl,.nil,.nil⟩
  | @cons x y z e l h w ih =>
    rw [runList_step h,List.mem_cons] at hv
    rcases hv with rfl | hm
    · exact ⟨[],_,rfl,.nil,.cons h w⟩
    obtain ⟨a,b,rfl,u,t⟩ := ih hm
    exact ⟨e::a,b,rfl,.cons h u,t⟩

/-- An edge-simple run up to the girth threshold is vertex-simple as well. -/
theorem Run.simple_of_short (p : g.Run x y l) (nd : l.Nodup)
    (short : l.length ≤ ℓ) (clear : g.Clear ℓ) : (g.runList x l).Nodup := by
  induction p with
  | nil => simp [runList]
  | @cons x y z e l h w ih =>
    rw [runList_step h,List.nodup_cons]
    refine ⟨?_,ih (List.nodup_cons.mp nd).2 (by simp at short; omega)⟩
    intro hm
    obtain ⟨a,b,rfl,u,_⟩ := w.pivot hm
    have fresh : ((e::a) ++ b).Nodup := nd
    refine clear e ⟨x,e::a,.cons h u,fresh.of_append_left,by simp,?_⟩
    simp only [List.length_cons,List.length_append] at short ⊢
    omega

theorem Run.mem_runList (p : g.Run x y l) :
    v ∈ g.runList x l ↔ v = x ∨ ∃ e ∈ l, g.left e = v ∨ g.right e = v := by
  induction p with
  | nil => simp [runList]
  | @cons x y z e l h _ ih =>
    rw [runList_step h,List.mem_cons,ih]
    constructor
    · rintro (rfl | rfl | ⟨f,hf,hv⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨e,by simp,?_⟩
        exact h.elim (fun a => .inr a.2) (fun a => .inl a.2)
      · exact Or.inr ⟨f,List.mem_cons_of_mem _ hf,hv⟩
    rintro (rfl | ⟨f,hf,hv⟩)
    · exact Or.inl rfl
    rcases List.mem_cons.mp hf with rfl | hfl
    · rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases hv with rfl | rfl <;> simp_all
    exact Or.inr (.inr ⟨f,hfl,hv⟩)

end Vertices

/-- One short trail. The theorem `ShortRoute.simple` gives a simple path under
the same clearance hypothesis as the decomposition. -/
structure ShortRoute (g : Network E V) (ℓ : ℕ) where
  start : V
  finish : V
  edges : List E
  run : g.Run start finish edges
  nodup : edges.Nodup
  short : edges.length ≤ ℓ

namespace ShortRoute
variable [DecidableEq V] (R : g.ShortRoute ℓ)

def vertices : List V := g.runList R.start R.edges

def verts : Finset V := R.vertices.toFinset

theorem simple (clear : g.Clear ℓ) : R.vertices.Nodup :=
  R.run.simple_of_short R.nodup R.short clear

theorem mem_verts : v ∈ R.verts ↔
    v = R.start ∨ ∃ e ∈ R.edges, g.left e = v ∨ g.right e = v := by
  rw [verts,List.mem_toFinset]
  exact R.run.mem_runList

theorem verts_eq [DecidableEq E] : R.verts =
    insert R.start ((R.edges.toFinset.image g.left) ∪ (R.edges.toFinset.image g.right)) := by
  ext v
  simp only [mem_verts,mem_insert,mem_union,mem_image,List.mem_toFinset]
  constructor
  · rintro (rfl | ⟨e,he,hv | hv⟩)
    · exact Or.inl rfl
    · exact Or.inr (.inl ⟨e,he,hv⟩)
    exact Or.inr (.inr ⟨e,he,hv⟩)
  rintro (rfl | ⟨e,he,hv⟩ | ⟨e,he,hv⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨e,he,.inl hv⟩
  exact Or.inr ⟨e,he,.inr hv⟩

theorem start_mem : R.start ∈ R.verts := R.mem_verts.mpr (.inl rfl)

theorem finish_mem : R.finish ∈ R.verts := List.mem_toFinset.mpr R.run.finish_mem

theorem left_mem (h : e ∈ R.edges) : g.left e ∈ R.verts :=
  R.mem_verts.mpr (.inr ⟨e,h,.inl rfl⟩)

theorem right_mem (h : e ∈ R.edges) : g.right e ∈ R.verts :=
  R.mem_verts.mpr (.inr ⟨e,h,.inr rfl⟩)

theorem card_verts : R.verts.card ≤ R.edges.length + 1 := by
  simpa only [verts,vertices,runList_length] using R.vertices.toFinset_card_le

theorem card_verts_eq (clear : g.Clear ℓ) : R.verts.card = R.edges.length + 1 := by
  rw [verts,List.toFinset_card_of_nodup (R.simple clear),vertices,runList_length]

end ShortRoute

/-- The lengths, the exact count of short routes, and their coverage.
Every edge of each short route belongs to the input edge set. -/
structure Covering [DecidableEq V] (g : Network E V) (ℓ : ℕ) (F : Finset E)
    (ends : Option (V × V)) where
  cut : Cuts ℓ
  tally : cut.edges = F.card
  mode : cut.oddPath = ends.isSome
  route : Fin cut.count → g.ShortRoute ℓ
  edgeCover : ∀ e ∈ F, ∃ i, e ∈ (route i).edges
  partition : ((List.ofFn route).flatMap ShortRoute.edges).Nodup
  internal : ∀ i, ∀ e ∈ (route i).edges, e ∈ F
  endCover : ∀ x y, ends = some (x,y) →
    ∃ i j, x ∈ (route i).verts ∧ y ∈ (route j).verts
  shortEnds : F.card < ℓ → ∀ x y, ends = some (x,y) →
    ∃ i, (route i).start = x ∧ (route i).finish = y

section Peeling
variable [DecidableEq V] [DecidableEq E] {F : Finset E}

/-- Removing an edge flips parity at its two ends, counted with multiplicity. -/
private theorem erase_degree (he : e ∈ F) (hs : g.step e x z) (v : V) :
    g.cutDegree F v = g.cutDegree (F.erase e) v +
      ((if x = v then 1 else 0) + (if z = v then 1 else 0)) := by
  have count (f : E → V) :
      (F.filter fun a => f a = v).card = ((F.erase e).filter fun a => f a = v).card +
        (if f e = v then 1 else 0) := by
    have fresh : e ∉ (F.erase e).filter (fun a => f a = v) := by simp
    conv_lhs => rw [← insert_erase he,filter_insert]
    split <;> simp [*,card_insert_of_notMem fresh]
  unfold cutDegree
  rw [count g.left,count g.right]
  rcases hs with ⟨hx,hz⟩ | ⟨hx,hz⟩ <;> rw [hx,hz] <;> omega

private theorem erase_parity (he : e ∈ F) (hs : g.step e x z)
    (par : ∀ v, g.cutDegree F v % 2 = endDegree (some (x,y)) v % 2) :
    ∀ v, g.cutDegree (F.erase e) v % 2 = endDegree (some (z,y)) v % 2 := by
  intro v
  specialize par v
  rw [erase_degree he hs v,endDegree] at par
  rw [endDegree]
  split_ifs at * <;> omega

/-- A trail between specified ends leaving only even degrees. -/
private structure Peeled (g : Network E V) (F : Finset E) (x y : V) where
  trail : List E
  rest : Finset E
  run : g.Run x y trail
  nodup : trail.Nodup
  even : ∀ v, g.cutDegree rest v % 2 = 0
  size : trail.length + rest.card = F.card
  members : ∀ e, e ∈ F ↔ e ∈ trail ∨ e ∈ rest

private theorem peel_step (he : e ∈ F) (hs : g.step e x z)
    (a : g.Peeled (F.erase e) z y) :
    ∃ b : g.Peeled F x y, 0 < b.trail.length := by
  have fresh : e ∉ a.trail := fun h =>
    (Finset.notMem_erase e F) ((a.members e).mpr (Or.inl h))
  have size : (e::a.trail).length + a.rest.card = F.card := by
    rw [List.length_cons]
    have := a.size
    have := card_erase_add_one he
    omega
  have members (f : E) : f ∈ F ↔ f ∈ e::a.trail ∨ f ∈ a.rest := by
    rw [List.mem_cons,or_assoc,← a.members,mem_erase]
    by_cases eq : f = e
    · subst f
      simp [he]
    simp [eq]
  exact ⟨⟨e::a.trail,a.rest,.cons hs a.run,List.nodup_cons.mpr ⟨fresh,a.nodup⟩,
    a.even,size,members⟩,Nat.succ_pos _⟩

/-- Keep stepping from the current open end along unused edges. Until it
equals the target, its residual degree is odd, so the trail cannot get stuck. -/
private theorem peel (F : Finset E) (x y : V)
    (par : ∀ v, g.cutDegree F v % 2 = endDegree (some (x,y)) v % 2) :
    Nonempty (g.Peeled F x y) := by
  induction F using Finset.strongInductionOn generalizing x with
  | _ F ih =>
    by_cases eq : y = x
    · subst y
      refine ⟨⟨[],F,.nil,by simp,?_,by simp,by simp⟩⟩
      intro v
      rw [par,endDegree]
      split <;> decide
    have pos : 0 < g.cutDegree F x := by
      specialize par x
      simp [endDegree,eq] at par
      omega
    obtain ⟨e,he,z,hs⟩ : ∃ e ∈ F, ∃ z, g.step e x z := by
      unfold cutDegree at pos
      by_cases h : 0 < (F.filter (fun a => g.left a = x)).card
      · obtain ⟨e,he⟩ := Finset.card_pos.mp h
        obtain ⟨hm,hx⟩ := mem_filter.mp he
        exact ⟨e,hm,_,Or.inl ⟨hx,rfl⟩⟩
      have hr : 0 < (F.filter (fun a => g.right a = x)).card := by omega
      obtain ⟨e,he⟩ := Finset.card_pos.mp hr
      obtain ⟨hm,hx⟩ := mem_filter.mp he
      exact ⟨e,hm,_,Or.inr ⟨hx,rfl⟩⟩
    obtain ⟨a⟩ := ih _ (erase_ssubset he) z (erase_parity he hs par)
    obtain ⟨b,_⟩ := peel_step he hs a
    exact ⟨b⟩

private theorem peel_closed (he : e ∈ F) (even : ∀ v, g.cutDegree F v % 2 = 0) :
    ∃ a : g.Peeled F (g.left e) (g.left e), 0 < a.trail.length := by
  have same : ∀ v, g.cutDegree F v % 2 = endDegree (some (g.left e,g.left e)) v % 2 := by
    intro v
    rw [even,endDegree]
    split <;> decide
  have hs : g.step e (g.left e) (g.right e) := .inl ⟨rfl,rfl⟩
  obtain ⟨a⟩ := peel _ _ _ (erase_parity he hs same)
  exact peel_step he hs a

end Peeling

section Cutting

private theorem split_run (p : g.Run x y (a ++ b)) :
    ∃ z, g.Run x z a ∧ g.Run z y b := by
  induction a generalizing x with
  | nil => exact ⟨x,.nil,p⟩
  | cons e a ih =>
    cases p with
    | cons h w =>
      obtain ⟨z,u,t⟩ := ih w
      exact ⟨z,.cons h u,t⟩

private theorem fit_chunks (hℓ : 0 < ℓ) (n : ℕ) : n ≤ ℓ * chunks ℓ n := by
  unfold chunks
  have sum := Nat.div_add_mod (n+ℓ-1) ℓ
  have small := Nat.mod_lt (n+ℓ-1) hℓ
  omega

/-- Divide a trail into `n` parts of length at most `ℓ`. For the intended
choice of `n`, only a singleton open component produces an empty part. -/
private theorem cut_trail (p : g.Run x y l) (nd : l.Nodup)
    (n : ℕ) (pos : 0 < n) (fit : l.length ≤ ℓ * n) :
    ∃ rs : List (g.ShortRoute ℓ), rs.length = n ∧
      rs.flatMap ShortRoute.edges = l ∧
      (∃ r ∈ rs, r.start = x) ∧ (∃ r ∈ rs, r.finish = y) := by
  induction n generalizing x l with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.mul_one] at fit
      let r : g.ShortRoute ℓ := ⟨x,y,l,p,nd,fit⟩
      refine ⟨[r],rfl,?_,⟨r,by simp,rfl⟩,⟨r,by simp,rfl⟩⟩
      simp [r]
    | succ n =>
      have full : g.Run x y (l.take ℓ ++ l.drop ℓ) := by
        rw [List.take_append_drop]
        exact p
      have fresh : (l.take ℓ ++ l.drop ℓ).Nodup := by rwa [List.take_append_drop]
      obtain ⟨z,u,t⟩ := split_run full
      have small : (l.drop ℓ).length ≤ ℓ * (n+1) := by
        rw [List.length_drop]
        rw [Nat.mul_succ] at fit
        omega
      obtain ⟨rs,hnum,mem,_,last⟩ := ih t fresh.of_append_right (Nat.succ_pos _) small
      let r : g.ShortRoute ℓ := ⟨x,z,l.take ℓ,u,fresh.of_append_left,List.length_take_le _ _⟩
      obtain ⟨r',hr',end'⟩ := last
      refine ⟨r::rs,by simp [hnum],?_,⟨r,by simp,rfl⟩,
        ⟨r',List.mem_cons_of_mem _ hr',end'⟩⟩
      rw [List.flatMap_cons,mem]
      exact List.take_append_drop ℓ l

end Cutting

section Assembly
variable [DecidableEq V] [DecidableEq E] {F : Finset E}

/-- Decompose an even edge set by successively removing a nonempty closed trail.
It suffices to know that a closed trail is long. Its shorter pieces are then
simple by clearance. -/
private theorem cut_even (hℓ : 0 < ℓ) (clear : g.Clear ℓ) (F : Finset E)
    (even : ∀ v, g.cutDegree F v % 2 = 0) :
    ∃ (lengths : List ℕ) (rs : List (g.ShortRoute ℓ)),
      lengths.sum = F.card ∧ (∀ n ∈ lengths, ℓ < n) ∧
      rs.length = (lengths.map (chunks ℓ)).sum ∧
      (rs.flatMap ShortRoute.edges).length = F.card ∧
      ∀ e, e ∈ F ↔ e ∈ rs.flatMap ShortRoute.edges := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨e,he⟩
    · exact ⟨[],[],by simp⟩
    obtain ⟨a,pos⟩ := peel_closed he even
    have long : ℓ < a.trail.length := by
      by_contra! short
      obtain ⟨f,hf⟩ := List.exists_mem_of_length_pos pos
      exact clear f ⟨_,a.trail,a.run,a.nodup,hf,short⟩
    have strict : a.rest ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf => (a.members f).mpr (.inr hf),?_⟩
      have := a.size
      exact fun eq => by have := congrArg Finset.card eq; omega
    obtain ⟨ns,rs,sum,big,len,total,mem⟩ := ih a.rest strict a.even
    have fit := fit_chunks hℓ a.trail.length
    have cpos : 0 < chunks ℓ a.trail.length := by
      by_contra! zero
      rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at fit
      omega
    obtain ⟨first,count,splitTrail,_,_⟩ := cut_trail a.run a.nodup _ cpos fit
    refine ⟨a.trail.length::ns,first ++ rs,?_,?_,?_,?_,?_⟩
    · rw [List.sum_cons,sum,a.size]
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact long
      exact big n hn
    · rw [List.length_append,count,len,List.map_cons,List.sum_cons]
    · rw [List.flatMap_append,splitTrail,List.length_append,total,a.size]
    intro f
    rw [List.flatMap_append,splitTrail,List.mem_append,a.members,mem]

private theorem of_list {ends : Option (V × V)} (cut : Cuts ℓ)
    (tally : cut.edges = F.card) (mode : cut.oddPath = ends.isSome)
    (rs : List (g.ShortRoute ℓ)) (count : rs.length = cut.count)
    (total : (rs.flatMap ShortRoute.edges).length = F.card)
    (mem : ∀ e, e ∈ F ↔ e ∈ rs.flatMap ShortRoute.edges)
    (tips : ∀ x y, ends = some (x,y) →
      (∃ r ∈ rs, r.start = x) ∧ (∃ r ∈ rs, r.finish = y)) :
    Nonempty (g.Covering ℓ F ends) := by
  let route := fun i : Fin cut.count => rs.get (i.cast count.symm)
  have listed (r : g.ShortRoute ℓ) : r ∈ rs ↔ ∃ i, route i = r := by
    constructor
    · intro hr
      obtain ⟨i,rfl⟩ := List.get_of_mem hr
      exact ⟨i.cast count,rfl⟩
    rintro ⟨i,rfl⟩
    exact rs.get_mem _
  have marks (x y : V) (h : ends = some (x,y)) :
      ∃ i j, (route i).start = x ∧ (route j).finish = y := by
    obtain ⟨⟨r,hr,hx⟩,⟨s,hs,hy⟩⟩ := tips x y h
    obtain ⟨i,rfl⟩ := (listed r).mp hr
    obtain ⟨j,rfl⟩ := (listed s).mp hs
    exact ⟨i,j,hx,hy⟩
  refine ⟨⟨cut,tally,mode,route,?_,?_,?_,?_,?_⟩⟩
  · intro e he
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ((mem e).mp he)
    obtain ⟨i,rfl⟩ := (listed r).mp hr
    exact ⟨i,h⟩
  · have list_eq : List.ofFn route = rs :=
      (List.ofFn_congr count rs.get).symm.trans (List.ofFn_get _)
    rw [list_eq]
    have cover : (rs.flatMap ShortRoute.edges).toFinset = F := by
      ext e
      rw [List.mem_toFinset,mem]
    have uniq : (rs.flatMap ShortRoute.edges).toFinset.card =
        (rs.flatMap ShortRoute.edges).length := by rw [cover,total]
    exact (Multiset.toFinset_card_eq_card_iff_nodup
      (m := (rs.flatMap ShortRoute.edges : Multiset E))).mp uniq
  · intro i e he
    exact (mem e).mpr (List.mem_flatMap.mpr ⟨route i,(listed _).mpr ⟨i,rfl⟩,he⟩)
  · intro x y h
    obtain ⟨i,j,rfl,rfl⟩ := marks x y h
    exact ⟨i,j,(route i).start_mem,(route j).finish_mem⟩
  intro small x y h
  obtain ⟨i,j,hx,hy⟩ := marks x y h
  have c : cut.count = 1 := by rw [cut.count_small (tally.symm ▸ small),mode,h]; rfl
  have ij : i = j := Fin.ext (by omega)
  subst j
  exact ⟨i,hx,hy⟩

/-- The graph of changes admits a decomposition into closed trails and one
optional open trail, cut into simple paths of length at most `ℓ`. A singleton
is included if the two prescribed ends agree. -/
theorem decompose (hℓ : 0 < ℓ) (clear : g.Clear ℓ) (F : Finset E)
    (ends : Option (V × V))
    (par : ∀ v, g.cutDegree F v % 2 = endDegree ends v % 2) :
    Nonempty (g.Covering ℓ F ends) := by
  cases ends with
  | none =>
    obtain ⟨ns,rs,sum,big,len,total,mem⟩ := cut_even hℓ clear F par
    let cut : Cuts ℓ := ⟨ns,false,0,fun _ => rfl,big⟩
    exact of_list cut sum rfl rs len total mem (by simp)
  | some ends =>
    obtain ⟨x,y⟩ := ends
    obtain ⟨a⟩ := peel F x y par
    obtain ⟨ns,rs,sum,big,len,total,mem⟩ := cut_even hℓ clear a.rest a.even
    let cut : Cuts ℓ := ⟨ns,true,a.trail.length,by simp,big⟩
    have fit : a.trail.length ≤ ℓ * max 1 (chunks ℓ a.trail.length) :=
      (fit_chunks hℓ _).trans (Nat.mul_le_mul_left _ (le_max_right _ _))
    obtain ⟨ts,n,hTrail,first,last⟩ := cut_trail a.run a.nodup _ (by omega) fit
    refine of_list cut ?_ rfl (rs ++ ts) ?_ ?_ ?_ ?_
    · change ns.sum + a.trail.length = F.card
      rw [sum,add_comm,a.size]
    · rw [List.length_append,len,n]
      rfl
    · rw [List.flatMap_append,hTrail,List.length_append,total,add_comm,a.size]
    · intro e
      rw [List.flatMap_append,hTrail,List.mem_append,a.members,mem,or_comm]
    rintro u v h
    cases h
    obtain ⟨p,hp,px⟩ := first
    obtain ⟨q,hq,qy⟩ := last
    exact ⟨⟨p,List.mem_append.mpr (.inr hp),px⟩,⟨q,List.mem_append.mpr (.inr hq),qy⟩⟩

end Assembly
end LargeTransversals.Switching.Network

end

section

/-!
# Incidence parity and the three covering counts

Passage to a symmetric difference with an even subgraph preserves the parity
hypothesis of `Network.decompose`. The resulting coverage supplies the three
finite-set sums used in `Comparison.Account.LocalCover`.
-/

namespace LargeTransversals.Switching.Network
open Finset Comparison
open scoped symmDiff

variable {E V : Type*} [DecidableEq V] {g : Network E V} {ℓ : ℕ}
    {F : Finset E} {ends : Option (V × V)} {v : V}

/-- All blocks incident with changed edges, together with the endpoint blocks.
The latter still contribute one block if both endpoints coincide. -/
def changedVertices (g : Network E V) (F : Finset E) (ends : Option (V × V)) :=
  (F.image g.left ∪ F.image g.right) ∪
  match ends with
  | none => ∅
  | some (x,y) => {x,y}

theorem mem_changedVertices :
    v ∈ g.changedVertices F ends ↔ 0 < g.cutDegree F v ∨ 0 < endDegree ends v := by
  have viaEdge : v ∈ (F.image g.left ∪ F.image g.right) ↔ 0 < g.cutDegree F v := by
    have plus (n m : ℕ) : 0 < n + m ↔ 0 < n ∨ 0 < m := by omega
    simp only [mem_union,mem_image,cutDegree,plus,Finset.card_pos,Finset.Nonempty,
      mem_filter]
  cases ends with
  | none => simp [changedVertices,viaEdge,endDegree]
  | some p =>
    rcases p with ⟨x,y⟩
    rw [changedVertices,mem_union,viaEdge,endDegree]
    simp only [mem_insert,mem_singleton]
    by_cases hx : x = v
    · simp [hx]
    by_cases hy : y = v
    · simp [hy]
    simp [hx,hy,Ne.symm hx,Ne.symm hy]

section Difference
variable [DecidableEq E]

private theorem count_diff (F A : Finset E) (P : E → Prop) [DecidablePred P] :
    ((F ∆ A).filter P).card + 2 * ((F ∩ A).filter P).card =
      (F.filter P).card + (A.filter P).card := by
  have diff (B C : Finset E) : (B.filter P) \ C = (B \ C).filter P := by
    ext e
    simp only [mem_filter,mem_sdiff,and_right_comm]
  have x := card_sdiff_add_card_inter (F.filter P) A
  have y := card_sdiff_add_card_inter (A.filter P) F
  rw [filter_inter,diff] at x
  rw [filter_inter,diff,inter_comm A F] at y
  have separate : Disjoint ((F \ A).filter P) ((A \ F).filter P) := by
    rw [disjoint_left]
    intro e he ha
    exact (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_sdiff.mp (mem_filter.mp ha).1).1
  rw [Finset.symmDiff_def,filter_union,card_union_of_disjoint separate]
  omega

theorem cutDegree_symmDiff (g : Network E V) (F A : Finset E) (v : V) :
    g.cutDegree (F ∆ A) v + 2 * g.cutDegree (F ∩ A) v =
    g.cutDegree F v + g.cutDegree A v := by
  unfold cutDegree
  have := count_diff F A (fun e => g.left e = v)
  have := count_diff F A (fun e => g.right e = v)
  omega

theorem parity_symmDiff (g : Network E V) (F A : Finset E) (v : V)
    (even : g.cutDegree A v % 2 = 0) :
    g.cutDegree (F ∆ A) v % 2 = g.cutDegree F v % 2 := by
  have := g.cutDegree_symmDiff F A v
  omega

/-- A version in which the even part, e.g. the union of selected tours, need
not already have been removed from the edge set of the competitor. -/
theorem decomposeChange (hℓ : 0 < ℓ) (clear : g.Clear ℓ) (F A : Finset E)
    (ends : Option (V × V))
    (par : ∀ v, g.cutDegree F v % 2 = endDegree ends v % 2)
    (even : ∀ v, g.cutDegree A v % 2 = 0) :
    Nonempty (g.Covering ℓ (F ∆ A) ends) :=
  g.decompose hℓ clear _ _ (fun v => (g.parity_symmDiff F A v (even v)).trans (par v))

end Difference

namespace Covering
variable (c : g.Covering ℓ F ends)

theorem covers (hv : v ∈ g.changedVertices F ends) : ∃ i, v ∈ (c.route i).verts := by
  unfold changedVertices at hv
  rw [mem_union] at hv
  rcases hv with edge | endpt
  · rcases mem_union.mp edge with left | right
    · obtain ⟨e,he,rfl⟩ := mem_image.mp left
      obtain ⟨i,hi⟩ := c.edgeCover e he
      exact ⟨i,(c.route i).left_mem hi⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp right
    obtain ⟨i,hi⟩ := c.edgeCover e he
    exact ⟨i,(c.route i).right_mem hi⟩
  cases ends with
  | none => exact (notMem_empty v endpt).elim
  | some pair =>
    rcases pair with ⟨x,y⟩
    obtain ⟨i,j,hi,hj⟩ := c.endCover x y rfl
    simp only [mem_insert,mem_singleton] at endpt
    rcases endpt with rfl | rfl
    · exact ⟨i,hi⟩
    exact ⟨j,hj⟩

theorem cover_subset :
    g.changedVertices F ends ⊆ univ.biUnion (fun i => (c.route i).verts) := by
  intro v hv
  obtain ⟨i,hi⟩ := c.covers hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

theorem cover_size :
    (g.changedVertices F ends).card ≤ ∑ i, ((c.route i).edges.length + 1) :=
  (card_le_card c.cover_subset).trans
    (card_biUnion_le.trans (sum_le_sum fun i _ => (c.route i).card_verts))

theorem filter_size (P : V → Prop) [DecidablePred P] :
    ((g.changedVertices F ends).filter P).card ≤ ∑ i, ((c.route i).verts.filter P).card := by
  have sub := filter_subset_filter P c.cover_subset
  rw [filter_biUnion] at sub
  exact (card_le_card sub).trans card_biUnion_le

/-- Translate the three bounds for short routes into the integer data used by
the score comparison. The two predicates select the extra ordinary blocks
and the terminal blocks, respectively. -/
theorem localCover {s : Scale} (c : g.Covering s.len F ends) (u : Account s)
    (extra terminal : V → Prop) [DecidablePred extra] [DecidablePred terminal]
    (touched : u.vertices ≤ (g.changedVertices F ends).card)
    (added : u.b ≤ ((g.changedVertices F ends).filter extra).card)
    (tips : u.visited ≤ ((g.changedVertices F ends).filter terminal).card)
    (few : ∀ R : g.ShortRoute s.len, (R.verts.filter extra).card ≤ 3*(u.y+2))
    (separate : ∀ R : g.ShortRoute s.len, (R.verts.filter terminal).card ≤ 2) :
    Nonempty (u.LocalCover c.cut.count) := by
  exact ⟨{
    length := fun i => (c.route i).edges.length
    extras := fun i => ((c.route i).verts.filter extra).card
    terminals := fun i => ((c.route i).verts.filter terminal).card
    short := fun i => (c.route i).short
    few := fun i => few (c.route i)
    separated := fun i => separate (c.route i)
    covers := touched.trans c.cover_size
    coversExtras := added.trans (c.filter_size extra)
    coversEnds := tips.trans (c.filter_size terminal) }⟩

end Covering
end LargeTransversals.Switching.Network

end
