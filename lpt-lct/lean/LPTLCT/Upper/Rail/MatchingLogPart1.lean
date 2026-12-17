module

public import LPTLCT.Upper.Rail.Cells
public import LPTLCT.Upper.Rail.Matching

@[expose] public section

section

noncomputable section

namespace PolyRail

open Finset SimpleGraph LargeTransversals.Upper.Rail
open scoped Sym2

/-- The path keeps both ends of the first rail. The set `T` certifies the
matching edges it actually traverses. -/
def MatchingGoal : Prop :=
  ∀ {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {a b d e : V} {P : G.Walk a b} {Q : G.Walk d e}
    {l r : I → V} {L : ℕ},
    2 ≤ Fintype.card I → 1 ≤ L → Fintype.card I ≤ 2^L →
    P.IsPath → Q.IsPath → Disjoint P.support.toFinset Q.support.toFinset →
    (∀ i, l i ∈ P.support) → (∀ i, r i ∈ Q.support) →
    Function.Injective l → Function.Injective r → (∀ i, G.Adj (l i) (r i)) →
    ∃ (p : G.Walk a b) (T : Finset I), p.IsPath ∧
      p.support.toFinset ⊆ P.support.toFinset ∪ Q.support.toFinset ∧
      (∀ u v, s(u,v) ∈ p.edges →
        s(u,v) ∈ P.edges ∨ s(u,v) ∈ Q.edges ∨ ∃ i ∈ T, s(l i,r i) = s(u,v)) ∧
      (∀ i ∈ T, s(l i,r i) ∈ p.edges) ∧ Fintype.card I ≤ 10^7 * L^4 * T.card

namespace Matching

/-- A chosen pair of matching edges per label. On the first rail their
positions are woven. On the other rail different pairs span disjoint intervals. -/
structure Schedule {I : Type} (u v : I → ℕ) (J : Type) [Fintype J] where
  idx : J × Fin 2 → I
  inj : Function.Injective idx
  woven : Woven (u ∘ idx)
  apart : ∀ i j : J, i ≠ j →
    (∀ c c', v (idx (i,c)) < v (idx (j,c'))) ∨
    (∀ c c', v (idx (j,c)) < v (idx (i,c')))

end Matching
end PolyRail

end

end

section

noncomputable section

namespace PolyRail.Matching

open Finset LargeTransversals.Upper.Rail

variable {I : Type} [Fintype I]

/-- Consecutive full blocks, ordered by position on the second rail. -/
private theorem blocks {k h : ℕ} {v : I → ℕ} (inj : Function.Injective v)
    (fit : k*h ≤ Fintype.card I) :
    ∃ f : Fin k × Fin h → I, Function.Injective f ∧
      ∀ i j : Fin k, i < j → ∀ a b, v (f (i,a)) < v (f (j,b)) := by
  let A := univ.image v
  have size : A.card = Fintype.card I :=
    (card_image_of_injective univ inj).trans card_univ
  have pick (p : Fin (Fintype.card I)) : ∃ i, v i = A.orderEmbOfFin size p := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (A.orderEmbOfFin_mem size p)
    exact ⟨i,hi⟩
  choose name val using pick
  let key (p : Fin k × Fin h) : Fin (Fintype.card I) :=
    ⟨p.1.val * h + p.2.val, by
      calc
        _ < p.1.val * h + h := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * h := (Nat.succ_mul _ _).symm
        _ ≤ k * h := Nat.mul_le_mul_right h p.1.isLt
        _ ≤ _ := fit⟩
  let f := name ∘ key
  have lt (i j : Fin k) (hj : i < j) (a b : Fin h) : v (f (i,a)) < v (f (j,b)) := by
    change v (name _) < v (name _)
    rw [val,val]
    apply (A.orderEmbOfFin size).strictMono
    change i.val*h+a.val < j.val*h+b.val
    calc
      _ < i.val*h+h := Nat.add_lt_add_left a.isLt _
      _ = (i.val+1)*h := (Nat.succ_mul _ _).symm
      _ ≤ j.val*h := Nat.mul_le_mul_right h hj
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨f,?_,lt⟩
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have ve := congrArg v e
  rcases lt_trichotomy i j with l | rfl | l
  · exact ((lt i j l a b).ne ve).elim
  · change v (name (key (i,a))) = v (name (key (i,b))) at ve
    rw [val,val] at ve
    have same : i.val*h+a.val = i.val*h+b.val :=
      congrArg Fin.val ((A.orderEmbOfFin size).injective ve)
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel same))
  · exact ((lt j i l b a).ne ve.symm).elim

private theorem one_woven {z : Fin 1 × Fin 2 → ℕ} (inj : Function.Injective z) :
    Woven z := by
  intro c b test i
  obtain ⟨p,_,hp⟩ := exists_min_image univ z univ_nonempty
  have first : before univ z (z p + 1) = {p} := by
    ext x
    rw [mem_before, mem_singleton]
    exact ⟨fun hx => inj (le_antisymm (Nat.le_of_lt_succ hx.2) (hp x (mem_univ _))),
      by rintro rfl; exact ⟨mem_univ _,Nat.lt_succ_self _⟩⟩
  have only := test (z p + 1) (by simp [first])
  rw [first, count, sum_singleton, bit_mod] at only
  rw [Subsingleton.elim i p.1]
  exact bit_equal.mp only

private theorem bound {n h L s : ℕ} (pos : 0 < h) (large : h ≤ n)
    (size : h = 128 * L^2) (main : n/h ≤ 10^4 * L^2 * s) :
    n ≤ 10^7 * L^4 * s := by
  have one : 1 ≤ n/h := Nat.div_pos large pos
  calc
    n ≤ h * (n/h + 1) := (Nat.lt_mul_div_succ n pos).le
    _ ≤ h * (2 * (10^4 * L^2 * s)) := Nat.mul_le_mul_left h (by omega)
    _ = 2560000 * L^4 * s := by rw [size]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem schedule (main : ManyPattern) {u v : I → ℕ} (iu : Function.Injective u)
    (iv : Function.Injective v) {L : ℕ}
    (two : 2 ≤ Fintype.card I) (one : 1 ≤ L) (limit : Fintype.card I ≤ 2^L) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Schedule u v J) ∧
      Fintype.card I ≤ 10^7 * L^4 * Fintype.card J := by
  let h := 128 * L^2
  by_cases large : h ≤ Fintype.card I
  · let k := Fintype.card I / h
    have fit : k*h ≤ Fintype.card I := Nat.div_mul_le_self _ _
    obtain ⟨f,inj,ord⟩ := blocks iv fit
    obtain ⟨p,mass⟩ := main (u ∘ f) (iu.comp inj) one (le_refl h)
      (by rw [Fintype.card_fin]; exact fit.trans limit)
    let select (x : p.used × Fin 2) := (x.1.val,p.take x.1.val x.2)
    have distinct : Function.Injective select := by
      rintro ⟨i,a⟩ ⟨j,b⟩ e
      have links := Prod.mk.inj e
      have same : i = j := Subtype.ext links.1
      subst j
      exact Prod.ext rfl (p.distinct _ i.property links.2)
    refine ⟨↥p.used,inferInstance,⟨⟨f ∘ select,inj.comp distinct,p.woven,?_⟩⟩,?_⟩
    · intro i j ne
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Subtype.ext e)) with l | l
      · exact Or.inl fun a b => ord _ _ l _ _
      · exact Or.inr fun a b => ord _ _ l _ _
    · rw [Fintype.card_coe]
      rw [Fintype.card_fin] at mass
      exact bound (by unfold h; positivity) large rfl mass
  obtain ⟨f,inj,_⟩ := blocks (k := 1) (h := 2) iv (by simpa using two)
  refine ⟨Fin 1,inferInstance,⟨⟨f,inj,one_woven (iu.comp inj),?_⟩⟩,?_⟩
  · exact fun i j ne => (ne (Subsingleton.elim i j)).elim
  rw [Fintype.card_fin,mul_one]
  exact (le_of_not_ge large).trans
    (Nat.mul_le_mul (by decide : 128 ≤ 10^7) (pow_le_pow_right₀ one (by decide)))

end PolyRail.Matching

end

end

section

noncomputable section

namespace PolyRail.Matching

open Finset SimpleGraph LargeTransversals LargeTransversals.Upper.Rail Wire
open scoped Sym2 Classical

variable {V J : Type} [DecidableEq V] {G : SimpleGraph V}
    {x y : V} {P : G.Walk x y} {w : ℕ}

/-- Keep the chosen route as data, since edge membership is required and an
arbitrary witness for a detour might use a shortcut in the ambient graph. -/
structure Roads (D : Detours P J 2 w) where
  road : ∀ i, G.Walk (D.contact i 0) (D.contact i 1)
  path : ∀ i, (road i).IsPath
  inside : ∀ i, (road i).support.toFinset ⊆
    insert (D.contact i 0) (insert (D.contact i 1) (D.outer i))

namespace Roads

variable {D : Detours P J 2 w} (R : Roads D) {v : V}

private theorem ends (i : J) (a : Fin 2) :
    D.contact i a ∈ (R.road i).support.toFinset := by
  fin_cases a
  · exact List.mem_toFinset.mpr (R.road i).start_mem_support
  · exact List.mem_toFinset.mpr (R.road i).end_mem_support

private theorem touches (onP : v ∈ P.support) {i : J}
    (hv : v ∈ (R.road i).support.toFinset) : ∃ a, D.contact i a = v := by
  have off : v ∉ D.outer i :=
    fun h => Finset.disjoint_left.mp (D.off i) h (List.mem_toFinset.mpr onP)
  rcases mem_insert.mp (R.inside i hv) with e | h
  · exact ⟨0,e.symm⟩
  exact ⟨1,((mem_insert.mp h).resolve_right off).symm⟩

private theorem outer (offP : v ∉ P.support) {i : J}
    (hv : v ∈ (R.road i).support.toFinset) : v ∈ D.outer i := by
  have ne (a : Fin 2) : v ≠ D.contact i a := fun h => offP (h.symm ▸ D.onPath i a)
  exact (mem_insert.mp ((mem_insert.mp (R.inside i hv)).resolve_left
    (ne 0))).resolve_left (ne 1)

private theorem unique {i j : J} (hi : v ∈ (R.road i).support.toFinset)
    (hj : v ∈ (R.road j).support.toFinset) : i = j := by
  by_cases onP : v ∈ P.support
  · obtain ⟨a,ha⟩ := R.touches onP hi
    obtain ⟨b,hb⟩ := R.touches onP hj
    have e : (i,a) = (j,b) := D.inj (ha.trans hb.symm)
    exact (Prod.mk.inj e).1
  exact by_contra fun ne =>
    Finset.disjoint_left.mp (D.apart i j ne) (R.outer onP hi) (R.outer onP hj)

variable [Fintype J]

private def added : Flux V := ∑ i, (Route.read (R.road i)).wt
private def extra : Finset V := univ.biUnion fun i => (R.road i).support.toFinset
private def used : Finset V :=
  (P.support.toFinset.filter fun v => Attach.Active D (P.support.idxOf v)) ∪ R.extra

private theorem extra_on (hv : v ∈ P.support) :
    v ∈ R.extra ↔ Attach.Contact D v := by
  constructor
  · intro m
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact ⟨i,R.touches hv h⟩
  · rintro ⟨i,a,rfl⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,R.ends i a⟩

private theorem within : R.used ⊆ D.allowed := by
  intro v hv
  by_cases onP : v ∈ P.support
  · exact mem_union_left _ (List.mem_toFinset.mpr onP)
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp ((mem_union.mp hv).resolve_left
    fun m => onP (List.mem_toFinset.mp (mem_filter.mp m).1))
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,R.outer onP h⟩)

variable [DecidableEq J]

private theorem united (woven : Woven D.pos) :
    United (Attach.strip D + R.added) R.used := by
  intro C closed
  obtain ⟨left,right⟩ := take_closed closed
  have same (i : J) (v : V) (hv : v ∈ (R.road i).support.toFinset) :
      C (D.contact i 0) ↔ C v := by
    have all := Route.read_united (R.road i) C
      (mono_closed right (among (fun i => (Route.read (R.road i)).wt) i))
    exact ⟨all _ (R.ends i 0) _ hv,all _ hv _ (R.ends i 0)⟩
  have flat := Attach.common_colour D woven C (fun i => C (D.contact i 0))
    (Attach.strip_tracks D left) fun i a => same i _ (R.ends i a)
  have const (v : V) (hv : v ∈ R.used) : C v ↔ C x := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨m,active⟩ := mem_filter.mp h
      exact flat.2 v (List.mem_toFinset.mp m) active
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact (same i _ hi).symm.trans (flat.1 i)
  exact fun u hu v hv => (const v hv).mpr ∘ (const u hu).mp

variable [Fintype V]

omit [DecidableEq J] in
private theorem degree (v : V) :
    row R.added v = if v ∈ R.extra then if v ∈ P.support then 1 else 2 else 0 := by
  have empty (i : J) (hv : v ∉ (R.road i).support.toFinset) :
      row (Route.read (R.road i)).wt v = 0 := by
    have h := Route.read_path _ (R.path i) v
    rw [ite_eq_right (show v ∉ (Route.read (R.road i)).verts from hv)] at h
    omega
  rw [added,row_many]
  by_cases hv : v ∈ R.extra
  · obtain ⟨i,hi,m⟩ := mem_biUnion.mp hv
    rw [ite_eq_left hv,sum_eq_single_of_mem i hi]
    · have h := Route.read_path _ (R.path i) v
      rw [ite_eq_left (show v ∈ (Route.read (R.road i)).verts from m),tip] at h
      by_cases onP : v ∈ P.support
      · rw [ite_eq_left onP]
        obtain ⟨a,e⟩ := R.touches onP m
        have ne := Attach.distinct D i
        fin_cases a
        · change D.contact i 0 = v at e
          rw [ite_eq_left e,ite_eq_right (show D.contact i 1 ≠ v from
            fun f => ne (e.trans f.symm))] at h
          omega
        · change D.contact i 1 = v at e
          rw [ite_eq_right (show D.contact i 0 ≠ v from
            fun f => ne (f.trans e.symm)),ite_eq_left e] at h
          omega
      · have ne (a : Fin 2) : D.contact i a ≠ v := fun e => onP (e ▸ D.onPath i a)
        rw [ite_eq_right (ne 0),ite_eq_right (ne 1)] at h
        rw [ite_eq_right onP]
        omega
    · exact fun j _ ne => empty j fun e => ne (R.unique e m)
  rw [ite_eq_right hv]
  exact sum_eq_zero fun i hi => empty i fun e => hv (mem_biUnion.mpr ⟨i,hi,e⟩)

private theorem balanced (hp : P.IsPath) :
    Balanced (Attach.strip D + R.added) R.used (some (x,y)) := by
  intro v
  rw [row_add,R.degree]
  by_cases onP : v ∈ P.support
  · have b := Attach.balanced D hp v
    have same : v ∈ R.extra ↔ v ∈ Attach.installed D :=
      (R.extra_on onP).trans (Attach.installed_on D onP).symm
    simp only [row_add,Attach.row_inserted,Attach.kept,mem_union] at b
    simp only [used,mem_union,same]
    exact b
  · have h := Attach.strip_off D onP
    have e : v ∈ R.used ↔ v ∈ R.extra := by simp [used,onP]
    simp only [e,onP,↓reduceIte]
    omega

omit [Fintype V] [Fintype J] [DecidableEq J] [DecidableEq V] in
private theorem contributes {K : Type} [Fintype K] (f : K → Flux V)
    {u v : V} (h : 0 < (∑ j, f j) u v) : ∃ j, 0 < f j u v := by
  by_contra! no
  apply h.ne'
  simp only [Finset.sum_apply]
  exact sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (no i)

omit [Fintype V] [Fintype J] [DecidableEq J] [DecidableEq V] in
private theorem step_edge (p : G.Walk x y) {i : ℕ} (h : i < p.length) :
    s(p.getVert i,p.getVert (i+1)) ∈ p.edges := by
  induction p generalizing i with
  | nil => simp at h
  | cons e q ih =>
    cases i with
    | zero => simp
    | succ j =>
      rw [Walk.edges_cons,Walk.getVert_cons_succ,Walk.getVert_cons_succ]
      exact List.mem_cons_of_mem _ (ih (by simpa using h))

omit [Fintype V] [DecidableEq J] in
private theorem strip_edge {u v : V} (h : 0 < Attach.strip D u v) : s(u,v) ∈ P.edges := by
  obtain ⟨j,pos⟩ := contributes (fun j : Fin P.length => Attach.segment D j.val) h
  unfold Attach.segment at pos
  split at pos
  · rw [← bar_iff.mp pos]
    exact step_edge P j.isLt
  exact False.elim ((Nat.lt_irrefl _) pos)

/-- The usual woven overlay with explicit control in both directions:
no unlisted edge is used and every specified route is traversed in full. -/
theorem overlay (hp : P.IsPath) (woven : Woven D.pos) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset ⊆ D.allowed ∧
      (∀ u v, s(u,v) ∈ p.edges → s(u,v) ∈ P.edges ∨ ∃ i, s(u,v) ∈ (R.road i).edges) ∧
      (∀ i u v, s(u,v) ∈ (R.road i).edges → s(u,v) ∈ p.edges) := by
  have legal : Legal G R.added := many_legal fun _ => Route.read_legal _
  obtain ⟨p,path,vertices,edges⟩ := path_with_edges
    (add_legal (Attach.strip_legal D) legal) (R.united woven) (R.balanced hp)
  refine ⟨p,path,vertices.le.trans R.within,?_,?_⟩
  · intro u v h
    rcases Nat.add_pos_iff_pos_or_pos.mp ((edges u v).mp h) with rail | extra
    · exact Or.inl (strip_edge rail)
    obtain ⟨i,hi⟩ := contributes (fun j => (Route.read (R.road j)).wt) extra
    exact Or.inr ⟨i,List.mem_toFinset.mp (Route.wt_pos.mp hi)⟩
  intro i u v h
  apply (edges u v).mpr
  exact Nat.add_pos_right _ (lt_of_lt_of_le
    (Route.wt_pos.mpr (List.mem_toFinset.mpr h) : 0 < (Route.read (R.road i)).wt u v)
    (among (fun j => (Route.read (R.road j)).wt) i u v))

end Roads

end PolyRail.Matching

end

end
