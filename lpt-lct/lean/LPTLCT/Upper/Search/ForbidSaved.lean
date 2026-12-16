module

public import LPTLCT.Upper.Search.ClockBillNext
public import LPTLCT.Upper.Search.RestoreParallel
public import LPTLCT.Upper.Search.IntactCheckpoint

@[expose] public section

section

/-!
# Resolving the selected side of a temporary bracket

Here w is the one chosen endpoint. Its earlier history need not know
anything about the other possible delivery. In particular, the other
delivery may belong to the same exterior tree.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t m u : V}
  {r : G.Walk s t} {T g α β w y : ℕ} {A B : Window} {M : Mask V}

structure Branch (r : G.Walk s t) (A B : Window) (M : Mask V) (T : ℕ)
    {w y : ℕ} (h : Head r (r.getVert w)) (k : Head r (r.getVert y)) : Prop where
  valid : M.Valid r A B
  hr : r.IsPath
  first : h.Bounded M A T
  second : k.Bounded M B T
  wsite : w ∈ M.incident
  ysite : y ∈ M.incident
  region : ∀ i, Between y w i → i ∈ M.body
  firstFree : ¬ Places h.F w ∧ ¬ Places h.F y
  nextFree : ¬ Places k.F w ∧ ¬ Places k.F y
  apart : Apart h.F k.F h.Off k.Off

structure Opened (r : G.Walk s t) (g α β w y : ℕ) (m : V)
    (p : G.Walk (r.getVert α) (r.getVert β))
    (q : G.Walk (r.getVert α) (r.getVert w)) : Prop where
  simple : q.IsPath
  left : s(r.getVert β,m) ∈ q.edges
  right : s(r.getVert y,m) ∈ q.edges
  retained : ∀ e ∈ p.edges, (∀ i, Cross y w i → e ≠ edge r i) → e ∈ q.edges
  vertices : ∀ v ∈ q.support, v ∈ p.support ∨ v = m ∨
    ∃ i, Between y w i ∧ r.getVert i = v
  length : p.length + 2 ≤ q.length + g
  sound : ∀ i, i ≤ r.length → i ≠ w → i ≠ y →
    Restore.Sound r p i → Restore.Sound r q i

namespace Branch

variable {h : Head r (r.getVert w)} {k : Head r (r.getVert y)}
  {p : G.Walk (r.getVert α) (r.getVert β)}
  {q : G.Walk (r.getVert α) (r.getVert w)}
  (b : Branch r A B M T h k) (fr : Frames r A B M T g α β m p)
  (op : Opened r g α β w y m p q)

include b in
theorem wbound : w ≤ r.length := (b.valid.regular w (b.valid.inside b.wsite)).1

include b in
theorem ybound : y ≤ r.length := (b.valid.regular y (b.valid.inside b.ysite)).1

include b fr in
theorem different : r.getVert β ≠ r.getVert y := by
  intro eq
  have hb := b.valid.right fr.east
  have e := b.hr.getVert_injOn (hb.2.trans b.valid.second.2) b.ybound eq
  exact (b.valid.regular y (b.valid.inside b.ysite)).2.2 (e ▸ hb)

include b op in
theorem start (i : ℕ) (hi : i < r.length) (e : edge r i ∈ p.edges)
    (free : i ∉ M.body) : edge r i ∈ q.edges := by
  refine op.retained _ e fun j hj eq => ?_
  have lj := b.region j ⟨hj.1,hj.2.le⟩
  have jl := hj.2.trans_le (max_le b.ybound b.wbound)
  exact free ((edge_injective b.hr hi jl eq).symm ▸ lj)

include b fr op in
theorem clear (v : V) (hv : v ∈ M.outside) : v ∉ q.support := by
  intro mem
  rcases op.vertices _ mem with h | rfl | ⟨i,hi,rfl⟩
  · exact fr.free v hv h
  · exact fr.marker_clear hv
  · exact b.valid.external _ hv (r.getVert_mem_support _)

include b fr op in
theorem initial : h.F.Open α A.width h.budget h.c q := by
  have sub : Restore.Intact r q A.lo A.hi := by
    intro i hl hu
    exact b.start op i (hu.trans_le b.valid.first.2) (fr.first i hl hu)
      (fun hi => (b.valid.regular _ hi).2.1 ⟨hl,hu.le⟩)
  refine ⟨op.simple,?_,b.first.toBounds.free_of b.valid fr.west sub ?_ ?_,?_⟩
  · have := b.first.length
    have := fr.long
    have := op.length
    omega
  · intro i ci
    have mem := b.valid.inside (b.first.ordinary i ci)
    exact op.sound i (b.valid.regular i mem).1
      (fun e => b.firstFree.1 (Eq.mp (congrArg (Places h.F) e) (Or.inr ci)))
      (fun e => b.firstFree.2 (Eq.mp (congrArg (Places h.F) e) (Or.inr ci))) (fr.sound i mem)
  · exact fun v hv => b.clear fr op v (b.first.exterior _ hv)
  · exact disjoint_left.mpr fun v hv hq =>
      b.clear fr op v (b.first.last hv) (List.mem_toFinset.mp hq)

variable {sites : Finset V} {c : G.Walk u u}
  (res : h.F.Result α A.width h.budget h.c q sites c)

include fr op res in
theorem markers : s(r.getVert β,m) ∈ c.edges ∧ s(r.getVert y,m) ∈ c.edges := by
  have marker (x : ℕ) : ¬ h.F.UsedEdge α s(r.getVert x,m) := by
    rintro ⟨i,_,e,_,_⟩
    exact edge_avoids fr.marker_off i (e ▸ Sym2.mem_iff.mpr (Or.inr rfl))
  exact ⟨res.keep _ op.left (marker β),res.keep _ op.right (marker y)⟩

include b fr res in
theorem avoid (i : ℕ) (hi : k.F.OnRail β i) : r.getVert i ∉ sites := by
  intro mem
  have kx := b.second.toBounds.track b.valid.swap fr.east hi
  have ih := b.valid.swap.track_le kx
  rcases (Head.sites_used res mem).rail b.first b.valid fr.west b.wsite b.hr ih with eq | h'
  · subst i
    rcases b.second.toBounds.onRail b.valid.swap fr.east hi with inB | _
    · exact (b.valid.regular _ (b.valid.inside b.wsite)).2.2 inB
    rcases hi with ⟨x,hx,hxx⟩ | ho
    · exact (b.valid.regular _ (b.valid.inside b.wsite)).2.2
        ((b.valid.right fr.east).between (b.second.source _ hx).1 hxx)
    · exact b.nextFree.1 (Or.inr ho)
  exact b.first.toBounds.independent b.valid fr.west fr.east b.second.toBounds b.apart i h' hi

include b fr op res in
theorem off (v : V) (hv : k.Off v) : v ∉ c.support := by
  intro mem
  rcases Head.new_used res mem with prev | now
  · exact b.clear fr op v (b.second.off hv) prev
  · exact b.apart.2 v (now.off (b.valid.external v (b.second.off hv))) hv

include b fr op res in
theorem intact : Restore.Intact r c B.lo B.hi := by
  intro i il iu
  have inB : B.contains i := ⟨il,iu.le⟩
  have le := iu.trans_le b.valid.second.2
  refine res.keep _ (b.start op i le (fr.second _ il iu)
    (fun hi => (b.valid.regular _ hi).2.2 inB)) ?_
  rintro ⟨j,jl,eq,hi,_⟩
  obtain rfl := edge_injective b.hr le jl eq
  exact b.first.toBounds.other b.valid fr.west hi inB

variable {p' : G.Walk (r.getVert β) (r.getVert y)}
  (cut : ExactCut c m p')

include b fr op res cut in
theorem next : k.F.Open β B.width k.budget k.c p' := by
  have off (v : V) (hv : k.Off v) : v ∉ p'.support := by
    intro mem
    have mem' := List.mem_toFinset.mpr mem
    rw [cut.2.2.1,mem_erase,List.mem_toFinset] at mem'
    exact b.off fr op res v hv mem'.2
  have ib : Restore.Intact r p' B.lo B.hi :=
    (b.intact fr op res).cut_marker fr.marker_off cut.2.2.2
  refine ⟨cut.1,?_,b.second.toBounds.free_of b.valid.swap fr.east ib ?_ ?_,?_⟩
  · have := b.first.length
    have := b.second.length
    have := fr.long
    have := op.length
    have := res.length
    have := cut.2.1
    omega
  · intro i ci
    have mem := b.valid.inside (b.second.ordinary i ci)
    have le := (b.valid.regular i mem).1
    have s₀ := op.sound i le (fun e => b.nextFree.1 (Eq.mp (congrArg (Places k.F) e) (Or.inr ci)))
      (fun e => b.nextFree.2 (Eq.mp (congrArg (Places k.F) e) (Or.inr ci))) (fr.sound i mem)
    have s₁ := res.sound i le (b.avoid fr res i (Or.inr ci)) s₀
    exact s₁.cut_marker fr.marker_off cut.2.2.1 cut.2.2.2
  · exact fun v hv => off _ (Or.inr hv)
  · exact disjoint_left.mpr fun v hv hp =>
      off v (Or.inl hv) (List.mem_toFinset.mp hp)

end Branch
end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Accounting for an entire temporary-bracket resolution

Only the two exposed ends of the temporary gap and the actual sites in
the two delivery traces enter the obstacle set.
-/

namespace LargeTransversals.Upper.Search.Forbid.Branch

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t m u v : V}
  {r : G.Walk s t} {T g α β w y : ℕ} {A B : Window} {M : Mask V}
  {h : Head r (r.getVert w)} {k : Head r (r.getVert y)}
  {p : G.Walk (r.getVert α) (r.getVert β)}
  {q : G.Walk (r.getVert α) (r.getVert w)}
  {c : G.Walk u u} {sites rest : Finset V}
  {p' : G.Walk (r.getVert β) (r.getVert y)}
  {c' : G.Walk v v}
  (b : Branch r A B M T h k) (fr : Frames r A B M T g α β m p)
  (op : Opened r g α β w y m p q)
  (res : h.F.Result α A.width h.budget h.c q sites c)
  (cut : ExactCut c m p')
  (out : k.F.Result β B.width k.budget k.c p' rest c')

def changes (r : G.Walk s t) (w y : ℕ) (sites rest : Finset V) :=
  insert (r.getVert w) (insert (r.getVert y) (sites ∪ rest))

include b fr op res cut out

theorem finish : Result r A B M T g α β m p (changes r w y sites rest) c' where
  cycle := out.cycle
  length := by
    have := b.first.length
    have := b.second.length
    have := op.length
    have := res.length
    have := cut.2.1
    have := out.length
    omega
  small := by
    have s₁ := Head.limit_sites b.first res
    have s₂ := Head.limit_sites b.second out
    unfold changes
    refine (card_insert_le _ _).trans ?_
    have se := card_insert_le (r.getVert y) (sites ∪ rest)
    have sb := card_union_le sites rest
    omega
  touched x hx := by
    right
    simp only [changes,mem_insert,mem_union] at hx
    rcases hx with rfl | rfl | h₁ | h₂
    · exact Or.inl (mem_union_right _ (mem_image_of_mem _ b.wsite))
    · exact Or.inl (mem_union_right _ (mem_image_of_mem _ b.ysite))
    · rcases (Head.sites_used res h₁).focus b.first b.valid fr.west b.wsite with
        here | ⟨i,hi,rfl⟩
      · exact Or.inl here
      · exact Or.inr ⟨i,Or.inl hi,rfl⟩
    · rcases (Head.sites_used out h₂).focus b.second b.valid.swap fr.east b.ysite with
        here | ⟨i,hi,rfl⟩
      · exact Or.inl here
      · exact Or.inr ⟨i,Or.inr hi,rfl⟩
  keep e he safe := by
    have ev := op.retained e he (by
      intro i hi eq
      apply safe
      have il := b.region i ⟨hi.1,hi.2.le⟩
      have iu := b.region (i+1) ⟨hi.1.trans (Nat.le_succ i),hi.2⟩
      exact ⟨i,hi.2.trans_le (max_le b.ybound b.wbound),eq,
        Mask.mem_track.mpr (Or.inr (Or.inr il)),Mask.mem_track.mpr (Or.inr (Or.inr iu))⟩)
    have keep := res.keep e ev (fun h₁ => safe (b.first.toBounds.used b.valid fr.west h₁))
    have em : m ∉ e := fun hm => fr.fresh (p.mem_support_of_mem_edges he hm)
    exact out.keep _ ((cut.2.2.2 e).mpr ⟨keep,em⟩)
      (fun h₂ => safe (Mask.cuts_swap.mpr (b.second.toBounds.used b.valid.swap fr.east h₂)))
  removed hm := by
    rcases Head.new_used out hm with h₀ | h₁
    · have mem := List.mem_toFinset.mpr h₀
      rw [cut.2.2.1,mem_erase] at mem
      exact mem.1 rfl
    · exact fr.swap.not_used b.second h₁
  sound i il clear hs := by
    simp only [changes,mem_insert,mem_union,not_or] at clear
    have h₀ := op.sound i il (fun eq => clear.1 (congrArg r.getVert eq))
      (fun eq => clear.2.1 (congrArg r.getVert eq)) hs
    have h₁ := res.sound i il clear.2.2.1 h₀
    exact out.sound i il clear.2.2.2 (h₁.cut_marker fr.marker_off cut.2.2.1 cut.2.2.2)
  support x hx := by
    rcases Head.new_used out hx with prev | now
    · have mem := List.mem_toFinset.mpr prev
      rw [cut.2.2.1,mem_erase,List.mem_toFinset] at mem
      rcases Head.new_used res mem.2 with start | mid
      · rcases op.vertices x start with old | eq | ⟨i,hi,rfl⟩
        · exact Or.inl old
        · exact (mem.1 eq).elim
        · exact Or.inr (Or.inr ⟨_,Mask.mem_track.mpr (Or.inr (Or.inr (b.region i hi))),rfl⟩)
      · exact Or.inr (mid.support b.first b.valid fr.west b.wsite)
    · rw [Mask.track_swap M A B]
      exact Or.inr (now.support b.second b.valid.swap fr.east b.ysite)

  physical x hx off := by
    rcases out.support x hx with prev | use | ⟨i,_,rfl⟩
    · have mem := List.mem_toFinset.mpr prev
      rw [cut.2.2.1,mem_erase,List.mem_toFinset] at mem
      rcases res.support x mem.2 with start | use | ⟨i,_,rfl⟩
      · rcases op.vertices x start with old | eq | ⟨i,_,rfl⟩
        · exact Or.inl old
        · exact (mem.1 eq).elim
        · exact (off (r.getVert_mem_support _)).elim
      · exact Or.inr (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ use)))
      · exact (off (r.getVert_mem_support _)).elim
    · exact Or.inr (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ use)))
    · exact (off (r.getVert_mem_support _)).elim

end LargeTransversals.Upper.Search.Forbid.Branch

end

section

/-! # Simultaneous resolution of an extra temporary bracket -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t m : V}
  {r : G.Walk s t} {T g α β w x y z : ℕ} {A B : Window} {M : Mask V}
  {h : Head r (r.getVert w)} {k : Head r (r.getVert y)}
  {p : G.Walk (r.getVert α) (r.getVert β)} {keep : V → Bool}

/-- Once the direction has been fixed, each of the two synchronizations
can be run with the same word throughout the order class. -/
theorem Branch.synchronize (b : Branch r A B M T h k)
    (fr : Frames r A B M T g α β m p) (on : ∀ i ∈ M.track A B, keep (r.getVert i) = true)
    (word : List V)
    (opening : ∀ p' : G.Walk (r.getVert α) (r.getVert β), Frames r A B M T g α β m p' →
      p'.support.filter keep = p.support.filter keep →
      ∃ q : G.Walk (r.getVert α) (r.getVert w),
        Opened r g α β w y m p' q ∧ q.support.filter (mark keep m) = word) :
    ∃ sites : Finset V, ∀ p' : G.Walk (r.getVert α) (r.getVert β),
      Frames r A B M T g α β m p' → p'.support.filter keep = p.support.filter keep →
      ∃ (z : V) (q : G.Walk z z), Result r A B M T g α β m p' sites q := by
  obtain ⟨q,op,eq⟩ := opening p fr rfl
  let key := mark keep m
  have seen (i : ℕ) (hi : i ∈ M.track A B) : key (r.getVert i) = true :=
    mark_keep (on i hi) m
  obtain ⟨sites,u,data,one⟩ := Restore.File.synchronize r ℕ h.F h.c q key b.hr
    (b.first.toBounds.fits b.valid fr.west) h.ready (b.initial fr op)
    (fun i hi => seen i (b.first.toBounds.track b.valid fr.west hi))
  obtain ⟨c,res,order⟩ := one q (b.initial fr op) rfl
  obtain ⟨left,right⟩ := Branch.markers fr op res
  obtain ⟨next,cut⟩ := cut_marker_exact res.cycle (b.different fr) left right
  have openNext := b.next fr op res cut
  obtain ⟨rest,u',data',two⟩ := Restore.File.synchronize r ℕ k.F k.c next key b.hr
    (b.second.toBounds.fits b.valid.swap fr.east) k.ready openNext (by
      intro i hi
      apply seen
      rw [Mask.track_swap M A B]
      exact b.second.toBounds.track b.valid.swap fr.east hi)
  refine ⟨changes r w y sites rest,?_⟩
  intro p' fr' eq'
  obtain ⟨q',op',ord'⟩ := opening p' fr' eq'
  obtain ⟨c',res',order'⟩ := one q' (b.initial fr' op') (ord'.trans eq.symm)
  obtain ⟨left',right'⟩ := Branch.markers fr' op' res'
  obtain ⟨next',cut'⟩ := cut_marker_exact res'.cycle (b.different fr') left' right'
  have beta := seen β (Mask.mem_track.mpr (Or.inr (Or.inl (b.valid.right fr.east))))
  have yy := seen y (Mask.mem_track.mpr (Or.inr (Or.inr (b.valid.inside b.ysite))))
  have same : next'.support.filter key = next.support.filter key :=
    filter_marker_full res'.cycle res.cycle (order'.trans order.symm) (b.different fr)
      left' right' left right (mark_self _ _) beta yy cut' cut
  obtain ⟨c'',done,_⟩ := two next' (b.next fr' op' res' cut') same
  exact ⟨_,_,b.finish fr' op' res' cut' done⟩

theorem bracket_parallel (hr : r.IsPath) (valid : M.Valid r A B)
    (l : Head r (r.getVert x)) (b : Head r (r.getVert y)) (u : Head r (r.getVert z))
    (lower : l.Bounded M A T) (middle : b.Bounded M B T) (upper : u.Bounded M A T)
    (xy : x < y) (yz : y < z) (short : z - x ≤ g)
    (sites : x ∈ M.incident ∧ y ∈ M.incident ∧ z ∈ M.incident)
    (gap : ∀ i, x ≤ i → i ≤ z → i ∈ M.body)
    (west : ∀ i, x ≤ i → i < z → ¬ Places l.F i)
    (east : ∀ i, x < i → i ≤ z → ¬ Places u.F i)
    (center : ∀ i, x ≤ i → i ≤ z → ¬ Places b.F i)
    (apartL : Apart l.F b.F l.Off b.Off)
    (apartU : Apart u.F b.F u.Off b.Off) : Parallel r A B M T g := by
  intro α β m p keep fr on
  have hz := (valid.regular z (valid.inside sites.2.2)).1
  have whole {p' : G.Walk (r.getVert α) (r.getVert β)}
      (f : Frames r A B M T g α β m p') :
      Restore.Intact r p' x z ∨ Absent r p' x z :=
    intact_or_absent (xy.trans yz).le hz (fun i il iu => f.sound i (gap i il iu))
  have key (i : ℕ) (hi : i ∈ M.incident) : mark keep m (r.getVert i) = true :=
    mark_keep (on i (Mask.mem_track.mpr (Or.inr (Or.inr (valid.inside hi))))) _
  have ne : r.getVert β ≠ r.getVert y := by
    intro eq
    have hb := valid.right fr.east
    have e := hr.getVert_injOn (hb.2.trans valid.second.2) (yz.le.trans hz) eq
    exact (valid.regular y (valid.inside sites.2.1)).2.2 (e ▸ hb)
  obtain ⟨w,side,word,step⟩ := bracketStep_of_three hr xy yz hz fr.simple (whole fr)
    fr.marker_off (fr.rail _ (r.getVert_mem_support _))
    (fr.rail _ (r.getVert_mem_support _)).symm ne
    (key _ sites.1) (key _ sites.2.1) (key _ sites.2.2)
  have choose : ∃ a : Head r (r.getVert w), Branch r A B M T a b := by
    rcases side with rfl | rfl
    · refine ⟨l,valid,hr,lower,middle,sites.1,sites.2.1,?_,
        ⟨west _ le_rfl (xy.trans yz),west _ xy.le yz⟩,
        ⟨center _ le_rfl (xy.trans yz).le,center _ xy.le yz.le⟩,apartL⟩
      intro i hi
      unfold Between at hi
      exact gap i (by omega) (by omega)
    · refine ⟨u,valid,hr,upper,middle,sites.2.2,sites.2.1,?_,
        ⟨east _ (xy.trans yz) le_rfl,east _ xy yz.le⟩,
        ⟨center _ (xy.trans yz).le le_rfl,center _ xy.le yz.le⟩,apartU⟩
      intro i hi
      unfold Between at hi
      exact gap i (by omega) (by omega)
  obtain ⟨a,branch⟩ := choose
  refine branch.synchronize fr on word ?_
  intro p' fr' same
  obtain ⟨q,out⟩ := step p' fr'.simple (whole fr') fr'.fresh (mark_same same fr.fresh fr'.fresh)
  refine ⟨q,⟨out.simple,out.terminal,?_,out.retained,out.between,?_,?_⟩,out.filtered⟩
  · rw [Sym2.eq_swap]
    exact out.pivot
  · exact out.length.trans (Nat.add_le_add_left short _)
  · exact fun i hi iw iy => out.keptSound i hi iy iw

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # All three types of test have the same resolution guarantee -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t m : V}
  {r : G.Walk s t} {T g α β : ℕ} {A B : Window} {M : Mask V}

theorem Conflict.parallel (hr : r.IsPath) (valid : M.Valid r A B)
    (h : Conflict r A B M T g) : Parallel r A B M T g := by
  cases h with
  | meet a b left right point first second apart =>
    exact meet_parallel hr valid a b left right point first second apart
  | direct a b left right apart =>
    exact Parallel.swap (direct_parallel hr valid a b left right apart)
  | bracket l b u lower middle upper xy yz short sites gap west east center apartL apartU =>
    exact bracket_parallel hr valid l b u lower middle upper xy yz short sites gap
      west east center apartL apartU

theorem Test.parallel (hr : r.IsPath) (h : Test r A B M T g) : Parallel r A B M T g :=
  by
    rcases h.conflict with l | r
    · exact l.parallel hr h.valid
    · exact Parallel.swap (r.parallel hr h.valid.swap)

theorem Test.resolve (hr : r.IsPath) (h : Test r A B M T g)
    {p : G.Walk (r.getVert α) (r.getVert β)} (fr : Frames r A B M T g α β m p) :
    ∃ sites : Finset V, ∃ z : V, ∃ q : G.Walk z z, Result r A B M T g α β m p sites q := by
  obtain ⟨sites,act⟩ := h.parallel hr p (fun _ => true) fr (fun _ _ => rfl)
  exact ⟨sites,act p fr rfl⟩

end LargeTransversals.Upper.Search.Forbid

end

section

/-! # Interface of the robust exclusion in a later generation -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern

universe u

def Prohibition : Prop :=
  ∀ {V : Type u} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
    {M cap j J T g Z B n growth : ℕ} {rev gatesFirst : Bool}
    {R : Finset V} {good fixed : Finset ℕ} {win : ℕ → ℕ → Window}
    {block sector : ℕ → ℕ}
    (z : Arms G F X 0 a) (A : Frame z.t) (S : Supply z.t A z.d.support.toFinset cap),
    Realization z M cap j A → j ≤ M →
    Land (oriented z.t rev) R good fixed win block cap J →
    Sector S rev gatesFirst R good fixed sector →
    Budget M cap T g Z B z.d.length (z.hi-z.lo) S.pool.card →
    ∀ sel : Selection good sector
      (certificates (oriented z.t rev) win z.d.support.toFinset R fixed block T g) n growth J B,
    Exclusion (oriented z.t rev) sel.Y (win sel.j) sel.pool sel.S z.d.support.toFinset R
      fixed block T g Z 3

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Opening and resolving a marker in a physical circuit

The preconditions are local to the two starts and the given mask. The
result records actual exterior usage and actual changed incidences. In
particular, it is unnecessary to expose whole histories to an older test.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
  {σ : ℕ} {t : Track G P σ} {A B : Window} {M : Mask V}
  {T g α β mark : ℕ} {u v : V ⊕ ℕ} {p : (Over G).Walk u u}
  {q : (Over G).Walk v v}

abbrev rail (t : Track G P σ) := t.p.map (embed G)

@[simp] theorem rail_get (t : Track G P σ) (i : ℕ) :
    (rail t).getVert i = .inl (t.p.getVert i) := Walk.getVert_map _ _ _

@[simp] theorem rail_len (t : Track G P σ) : (rail t).length = t.p.length :=
  Walk.length_map _ _

theorem rail_path (t : Track G P σ) : (rail t).IsPath :=
  t.hp.map (embed_injective G)

theorem marker_off (t : Track G P σ) (mark : ℕ) : .inr mark ∉ (rail t).support := by
  rw [rail,Walk.support_map,List.mem_map]
  rintro ⟨_,_,h⟩
  cases h

theorem off_rail {x : V} (hx : x ∉ P) : Sum.inl x ∉ (rail t).support := by
  rw [rail,Walk.support_map,List.mem_map]
  rintro ⟨y,hy,eq⟩
  obtain rfl := Sum.inl.inj eq
  exact hx (t.verts.le (List.mem_toFinset.mpr hy))

theorem rail_mem {x : V} (hx : x ∈ P) : Sum.inl x ∈ (rail t).support := by
  rw [rail,Walk.support_map,List.mem_map]
  exact ⟨x,List.mem_toFinset.mp (t.verts.ge hx),rfl⟩

/-- Conditions at the current marker before it is opened. -/
structure Loaded (t : Track G P σ) (A B : Window) (M : Mask V)
    (T g α β mark : ℕ) {u : V ⊕ ℕ} (p : (Over G).Walk u u) : Prop where
  cycle : p.IsCycle
  long : A.width + B.width + 2*T + g + 12 ≤ p.length
  west : A.endAt α
  east : B.endAt β
  left : s(.inl (t.p.getVert α),.inr mark) ∈ p.edges
  right : s(.inl (t.p.getVert β),.inr mark) ∈ p.edges
  first : Restore.Intact (rail t) p A.lo A.hi
  second : Restore.Intact (rail t) p B.lo B.hi
  sound : ∀ i ∈ M.body, Restore.Sound (rail t) p i
  clear : ∀ v ∈ M.outside, .inl v ∉ p.support

/-- What has changed during this resolution. The marker has gone.
No new real exterior point outside 'sites' can be present. -/
structure Action (t : Track G P σ) (A B : Window) (M : Mask V)
    (T g mark : ℕ) {u v : V ⊕ ℕ} (p : (Over G).Walk u u)
    (q : (Over G).Walk v v) (sites : Finset V) : Prop where
  cycle : q.IsCycle
  length : p.length ≤ q.length + (A.width + B.width + 2*T + g + 7)
  small : sites.card ≤ 12*T + 20
  touched : ∀ x ∈ sites, x ∈ M.critical t.p ∨
    ∃ i, (A.contains i ∨ B.contains i) ∧ t.p.getVert i = x
  keep : ∀ i < t.p.length, Restore.edge (rail t) i ∈ p.edges →
    (i ∉ M.track A B ∨ i+1 ∉ M.track A B) → Restore.edge (rail t) i ∈ q.edges
  markers : ∀ j, .inr j ∈ q.support → j ≠ mark ∧ .inr j ∈ p.support
  retained : ∀ j, j ≠ mark → ∀ e ∈ p.edges, .inr j ∈ e → e ∈ q.edges
  sound : ∀ i ≤ t.p.length, t.p.getVert i ∉ sites →
    Restore.Sound (rail t) p i → Restore.Sound (rail t) q i
  exterior : ∀ x, x ∉ P → .inl x ∈ q.support → .inl x ∈ p.support ∨ x ∈ sites

namespace Loaded

variable (h : Loaded t A B M T g α β mark p)

include h in
theorem open_at (valid : M.Valid t.p A B) :
    ∃ w : (Over G).Walk ((rail t).getVert α) ((rail t).getVert β),
      ExactCut p (.inr mark) w ∧ Frames (rail t) A B (M.over G) T g α β (.inr mark) w := by
  have ne : (rail t).getVert α ≠ (rail t).getVert β := by
    intro eq
    have ub := (valid.left h.west).2.trans valid.first.2
    have vb := (valid.right h.east).2.trans valid.second.2
    rw [rail_get,rail_get] at eq
    exact valid.distinct h.west h.east (t.hp.getVert_injOn ub vb (Sum.inl.inj eq))
  have left : s((rail t).getVert α,.inr mark) ∈ p.edges := by rw [rail_get]; exact h.left
  have right : s((rail t).getVert β,.inr mark) ∈ p.edges := by rw [rail_get]; exact h.right
  obtain ⟨w,hw,wl,vs,es⟩ := cut_marker_exact h.cycle ne left right
  have off := marker_off t mark
  refine ⟨w,⟨hw,wl,vs,es⟩,hw,?_,h.west,h.east,h.first.cut_marker off es,
    h.second.cut_marker off es,fun i hi => (h.sound i hi).cut_marker off vs es,?_,?_,?_,?_⟩
  · have := h.long
    omega
  · intro x hx hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have mem := List.mem_toFinset.mpr hw
    rw [vs,mem_erase,List.mem_toFinset] at mem
    exact h.clear y hy mem.2
  · intro mem
    have b := List.mem_toFinset.mpr mem
    rw [vs,mem_erase] at b
    exact b.1 rfl
  · intro x hx
    rw [rail,Walk.support_map,List.mem_map] at hx
    obtain ⟨_,_,rfl⟩ := hx
    exact real_marker
  · intro x hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact real_marker

end Loaded

/-- Recover a change statement on the real circuit from the exact cut
and the resolution on its remaining path. -/
theorem action_of_open
    {w : (Over G).Walk ((rail t).getVert α) ((rail t).getVert β)}
    {sites : Finset (V ⊕ ℕ)} (cut : ExactCut p (.inr mark) w)
    (res : Result (rail t) A B (M.over G) T g α β (.inr mark) w sites q) :
    Action t A B M T g mark p q sites.toLeft where
  cycle := res.cycle
  length := by
    have := res.length
    have := cut.2.1
    omega
  small := card_toLeft_le.trans res.small
  touched x hx := by
    rcases res.touched _ (mem_toLeft.mp hx) with eq | h | ⟨i,hi,e⟩
    · cases eq
    · rw [rail,Mask.over_critical,mem_image] at h
      obtain ⟨z,hz,e⟩ := h
      exact Or.inl ((Sum.inl.inj e) ▸ hz)
    · rw [rail_get] at e
      exact Or.inr ⟨i,hi,Sum.inl.inj e⟩
  keep i hi he side := by
    refine res.keep _ ((cut.2.2.2 _).mpr ⟨he,edge_avoids (marker_off t mark) i⟩) ?_
    rintro ⟨j,le,eq,hx,hy⟩
    have il : i < (rail t).length := by rwa [rail_len]
    have ij := Restore.edge_injective (rail_path t) il le eq
    subst j
    exact side.elim (fun h => h hx) (fun h => h hy)
  markers j hj := by
    have ne : j ≠ mark := fun eq => res.removed (eq ▸ hj)
    refine ⟨ne,?_⟩
    rcases res.support _ hj with hx | hx | ⟨i,_,e⟩
    · have hs := List.mem_toFinset.mpr hx
      rw [cut.2.2.1,mem_erase,List.mem_toFinset] at hs
      exact hs.2
    · obtain ⟨_,_,e⟩ := mem_image.mp hx
      cases e
    · rw [rail_get] at e
      cases e
  retained j ne e he hj := by
    have off : (.inr mark : V ⊕ ℕ) ∉ e := by
      intro hm
      have both : e = s((.inr j : V ⊕ ℕ),.inr mark) := by
        induction e using Sym2.inductionOn with
        | _ x y =>
          rcases Sym2.mem_iff.mp hj with h₁ | h₁ <;>
            rcases Sym2.mem_iff.mp hm with h₂ | h₂
          · exact (ne (Sum.inr.inj (h₁.trans h₂.symm))).elim
          · rw [← h₁,← h₂]
          · rw [← h₁,← h₂,Sym2.eq_swap]
          · exact (ne (Sum.inr.inj (h₁.trans h₂.symm))).elim
      rw [both] at he
      exact over_marker (p.adj_of_mem_edges he)
    refine res.keep e ((cut.2.2.2 _).mpr ⟨he,off⟩) ?_
    rintro ⟨i,_,rfl,_⟩
    exact edge_avoids (marker_off t j) i hj
  sound i hi out snd := by
    refine res.sound _ (by rwa [rail_len]) ?_
      (snd.cut_marker (marker_off t mark) cut.2.2.1 cut.2.2.2)
    rw [rail_get,← mem_toLeft]
    exact out
  exterior x off mem := by
    rcases res.physical _ mem (off_rail off) with prev | hit
    · have hv := List.mem_toFinset.mpr prev
      rw [cut.2.2.1,mem_erase,List.mem_toFinset] at hv
      exact Or.inl hv.2
    exact Or.inr (mem_toLeft.mpr hit)

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Physical obstacle sets for a moving earlier gate

The provisional marker is removed before reading the order of the
positions used by the conflict. The chosen real sites do not depend on
which particular opening of the marker is obtained.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice Clock

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {s t a b z m : V}
  {r : G.Walk s t} {Q D : Finset ℕ} {i : ℕ}

theorem Visible.cut_marker {p : G.Walk z z} {q : G.Walk a b}
    (h : Visible r Q D i p) (off : m ∉ r.support) (cut : ExactCut p m q) :
    Visible r Q D i q where
  present x hx := by
    rw [← List.mem_toFinset,cut.2.2.1,mem_erase,List.mem_toFinset]
    exact ⟨fun e => off (e ▸ r.getVert_mem_support x), h.present x hx⟩
  full x hx y hy xy side fixed := (h.full x hx y hy xy side fixed).cut_marker off cut.2.2.2

variable {P : Finset V} {σ : ℕ} {t : Track G P σ} {A B : Window} {M : Mask V}
  {T g Z α β mark : ℕ} {u : V ⊕ ℕ} {p : (Over G).Walk u u}

theorem Test.apply_direct (h : Test t.p A B M T g)
    (load : Loaded t A B M T g α β mark p) :
    ∃ sites : Finset V, ∃ v : V ⊕ ℕ, ∃ q : (Over G).Walk v v,
      Action t A B M T g mark p q sites := by
  obtain ⟨w,cut,fr⟩ := load.open_at h.valid
  obtain ⟨sites,v,q,res⟩ := h.over.resolve (rail_path t) fr
  exact ⟨_,_,_,action_of_open cut res⟩

/-- A plan chosen before selecting the earlier gate and its certificate.
The moving coordinate will be the base of that earlier gate. -/
def Protected (t : Track G P σ) (A B : Window) (M : Mask V) (T g α β mark : ℕ)
    (block : ℕ → ℕ) (U : Finset ℕ) (D : ℕ → Finset ℕ) (W : Finset V) : Prop :=
  ∀ j ∈ U, ∀ i, Station block t.p.length i → A.hi < i → B.hi < i →
    ∀ {u : V ⊕ ℕ} {p : (Over G).Walk u u}, Loaded t A B M T g α β mark p →
      Visible (rail t) (M.track A B) (D j) i p →
      ∃ sites ⊆ W, ∃ v : V ⊕ ℕ, ∃ q : (Over G).Walk v v, Action t A B M T g mark p q sites

theorem Test.protect (h : Test t.p A B M T g)
    {block : ℕ → ℕ} (convex : Clear.Convex block t.p.length)
    (size : (M.body.image block).card ≤ 2*(Z+1)+1)
    (α β mark : ℕ) (U : Finset ℕ) (D : ℕ → Finset ℕ)
    (d : ℕ) (bound : ∀ u ∈ U, (D u).card ≤ d) :
    ∃ W : Finset V, W.card ≤ U.card * ((2*(Z+1)+4) * LevelPick.orderCost d) * (12*T+20) ∧
      Protected t A B M T g α β mark block U D W := by
  have c : Clear.Convex block (rail t).length := by rwa [rail_len]
  obtain ⟨S,card,all⟩ := Parallel.obstacles (h.over.parallel (rail_path t))
    (rail_path t) h.valid.over c size α β (.inr mark) U D d bound
  refine ⟨S.toLeft,card_toLeft_le.trans card,?_⟩
  intro j hj i fixed first second u p load vis
  obtain ⟨w,cut,fr⟩ := load.open_at h.valid
  have atGate : Station block (rail t).length i := by rwa [rail_len]
  obtain ⟨sites,sub,v,q,res⟩ := all j hj i atGate first second w fr
    (vis.cut_marker (marker_off t mark) cut)
  exact ⟨_,toLeft_subset_toLeft sub,_,_,action_of_open cut res⟩

end LargeTransversals.Upper.Search.Forbid

end

section

/-!
# Keeping earlier parents available

On an old issuing interval every rail edge is protected. An old ordinary
slot instead needs unchanged incidences at whichever points survive.
The latter property is preserved even when a whole slot disappears.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P H : Finset V}
  {σ : ℕ} {t : Track G P σ} {A B : Window} {M : Mask V}
  {T g mark cap : ℕ} {u v w : V ⊕ ℕ}
  {p : (Over G).Walk u u} {q : (Over G).Walk v v} {r : (Over G).Walk w w}
  {walls : ℕ → Prop} {sites : Finset V}

/-- The current histories are allowed to reach the old reservation only
across complete slots whose ends and pivot are not reserved owners. -/
structure Guard (t : Track G P σ) (H : Finset V) (walls : ℕ → Prop)
    (A B : Window) (M : Mask V) : Prop where
  first : ∀ i, A.contains i → t.p.getVert i ∉ H
  second : ∀ i, B.contains i → t.p.getVert i ∉ H
  clean : Disjoint (M.critical t.p) H
  free : ∀ i ∈ M.track A B, ¬ walls i

/-- The part of a checkpoint that is preserved transitively. -/
structure Saved (t : Track G P σ) (H : Finset V) (walls : ℕ → Prop)
    {u v : V ⊕ ℕ} (p : (Over G).Walk u u) (q : (Over G).Walk v v)
    (spent : ℕ) : Prop where
  cycle : q.IsCycle
  markers : ∀ j, .inr j ∈ q.support → .inr j ∈ p.support
  fixed : ∀ j, j = 0 ∨ 6 < j → ∀ e ∈ p.edges, .inr j ∈ e → e ∈ q.edges
  sound : ∀ i ≤ t.p.length, t.p.getVert i ∈ H →
    Restore.Sound (rail t) p i → Restore.Sound (rail t) q i
  intact : ∀ i < t.p.length, walls i → Splice.railEdge t i ∈ p.edges → Splice.railEdge t i ∈ q.edges
  clear : ∀ x ∈ H, x ∉ P → .inl x ∈ q.support → .inl x ∈ p.support
  cost : p.length ≤ q.length + spent

theorem Saved.trans {i j : ℕ} (a : Saved t H walls p q i)
    (b : Saved t H walls q r j) : Saved t H walls p r (i+j) where
  cycle := b.cycle
  markers m hm := a.markers m (b.markers m hm)
  fixed m hm e he hv := b.fixed m hm e (a.fixed m hm e he hv) hv
  sound x hx hv hs := b.sound x hx hv (a.sound x hx hv hs)
  intact x hx hw he := b.intact x hx hw (a.intact x hx hw he)
  clear x hx hp hv := a.clear x hx hp (b.clear x hx hp hv)
  cost := by have := a.cost; have := b.cost; omega

theorem edge_eq_railEdge (t : Track G P σ) (i : ℕ) : edge (rail t) i = Splice.railEdge t i := by
  rw [Restore.edge,Splice.railEdge,rail_get,rail_get]

theorem Guard.not_touched (h : Guard t H walls A B M)
    (act : Action t A B M T g mark p q sites) {x : V} (hx : x ∈ H) :
    x ∉ sites := by
  intro mem
  rcases act.touched x mem with ht | ⟨i,hi,rfl⟩
  · exact disjoint_left.mp h.clean ht hx
  · exact hi.elim (fun a => h.first i a hx) (fun b => h.second i b hx)

theorem Action.saved (act : Action t A B M T g mark p q sites)
    (guard : Guard t H walls A B M) (live : 0 < mark) (small : mark ≤ 6)
    (first : A.width ≤ cap) (second : B.width ≤ cap) (horizon : T+g+10 ≤ cap) :
    Saved t H walls p q (6*cap) where
  cycle := act.cycle
  markers j hm := (act.markers j hm).2
  fixed j hj := act.retained j (by omega)
  sound i hi hv hs := act.sound i hi (guard.not_touched act hv) hs
  intact i hi hw he := by
    rw [← edge_eq_railEdge] at he ⊢
    exact act.keep i hi he (Or.inl fun mem => guard.free i mem hw)
  clear x hx hp hv := (act.exterior x hp hv).resolve_right (guard.not_touched act hx)
  cost := by have := act.length; omega

theorem Action.short (act : Action t A B M T g mark p q sites)
    (first : A.width ≤ cap) (second : B.width ≤ cap) (horizon : T+g+10 ≤ cap) :
    p.length ≤ q.length + 6*cap := by have := act.length; omega

theorem Action.other (act : Action t A B M T g mark p q sites)
    {i j : ℕ} (ne : j ≠ mark)
    (he : s(.inl (t.p.getVert i),.inr j) ∈ p.edges) :
    s(.inl (t.p.getVert i),.inr j) ∈ q.edges :=
  act.retained j ne _ he (Sym2.mem_iff.mpr (Or.inr rfl))

/-- The second set of occupied ranges needed after the first resolution
avoids the actual charged sites. Their initial trim is kept separately. -/
theorem Loaded.after {A' B' : Window} {M' : Mask V} {α β j : ℕ}
    (ld : Loaded t A' B' M' T g α β j p)
    (act : Action t A B M T g mark p q sites)
    (ne : j ≠ mark) (valid : M'.Valid t.p A' B') (safe : Disjoint (M'.used t.p) sites)
    (first : ∀ i, A'.contains i → i ∉ M.track A B)
    (second : ∀ i, B'.contains i → i ∉ M.track A B)
    (long : A'.width + B'.width + 2*T + g + 12 ≤ q.length) :
    Loaded t A' B' M' T g α β j q where
  cycle := act.cycle
  long := long
  west := ld.west
  east := ld.east
  left := act.other ne ld.left
  right := act.other ne ld.right
  first i hi hi' := act.keep i (hi'.trans_le valid.first.2) (ld.first _ hi hi')
    (Or.inl (first i ⟨hi,hi'.le⟩))
  second i hi hi' := act.keep i (hi'.trans_le valid.second.2) (ld.second _ hi hi')
    (Or.inl (second i ⟨hi,hi'.le⟩))
  sound i hi := act.sound i (valid.regular _ hi).1
    (disjoint_left.mp safe (mem_union_right _ (mem_image_of_mem _ (mem_union_right _ hi))))
    (ld.sound _ hi)
  clear x hx hv := by
    have off : x ∉ P := fun h =>
      valid.external x hx (List.mem_toFinset.mp (t.verts.ge h))
    exact (act.exterior x off hv).elim (ld.clear x hx)
      (disjoint_left.mp safe (mem_union_left _ hx))

end LargeTransversals.Upper.Search.Forbid

end
