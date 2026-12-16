module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Large transversals of longest paths and cycles at prescribed connectivity

Lean 4.35.0 with mathlib. This is a partial formalization of LowerBound.tex.
The construction is adapted from the supplied manuscript
“Transversals of longest paths and cycles in highly connected graphs”.

## Reading guide

* Sections 01–03 prove the sharp hitting numbers of the pair system.
  Pairs.completeFamily_exact is unconditional.
* Sections 04–10 prove the score bounds and derive all equality cases
  for the hitting argument, the exact original vertices, and the two
  terminal orders, from local block data on actual walks.
* The three parts of 08a–08c prove both assertions of the switching
  lemma for finite permutation systems, including loops and double edges.
* Sections 11–13 isolate connectivity, girth, and the size estimates.
* Sections 14–15 state the graph-theoretic input and derive the bounds.
  The last graph theorems take an explicit argument of type Construction.
  This file does not prove that argument. In particular it does not
  construct the random auxiliary graphs, realize the traversals, or
  verify the geometric hypotheses on all pieces of the assembled graph.
* The commands at the end print axiom dependencies. They are not a
  replacement for inspecting the assumptions in each theorem's type.
-/

/-! ## 01  Pair labels and simultaneous multiple hitting -/

namespace LargeTransversals

open Finset

namespace Pairs

variable {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

/-- All labels for the complete graph on I. -/
def labels (I : Type*) [Fintype I] [DecidableEq I] : Finset (Finset I) :=
  powersetCard 2 univ

@[simp] theorem label_iff {e : Finset I} : e ∈ labels I ↔ e.card = 2 := by
  simp [labels]

@[simp] theorem labels_card : (labels I).card = (Fintype.card I).choose 2 := by
  simp [labels]

/-- At least j different objects on each member. -/
def Hits (j : ℕ) (F : Set (Finset A)) (S : Finset A) : Prop :=
  ∀ Q ∈ F, j ≤ (S ∩ Q).card

/-- S is a minimum j-fold transversal, of size m. -/
def Minimum (j m : ℕ) (F : Set (Finset A)) (S : Finset A) : Prop :=
  Hits j F S ∧ S.card = m ∧ ∀ T, Hits j F T → m ≤ T.card

/-- Every forbidden set of indices has a witness avoiding its pairs. -/
def Avoids (k : ℕ) (lab : A → Finset I) (F : Set (Finset A)) : Prop :=
  ∀ X : Finset I, X.card = 2*k → ∃ Q ∈ F, ∀ a ∈ Q, ¬lab a ⊆ X

/-- Every member contains a full set of marks outside the pairs of some X. -/
def Forces (k : ℕ) (mark : Finset I → A) (F : Set (Finset A)) : Prop :=
  ∀ Q ∈ F, ∃ X : Finset I, X.card = 2*k ∧
    ∀ e ∈ labels I, ¬e ⊆ X → mark e ∈ Q

/-- Choose disjoint pairs covering a given set of even cardinality. -/
theorem partition (n : ℕ) (X : Finset I) (size : X.card = 2*n) :
    ∃ M : Finset (Finset I), M.card = n ∧ M ⊆ labels I ∧
      (↑M : Set (Finset I)).PairwiseDisjoint id ∧ M.biUnion id = X := by
  induction n generalizing X with
  | zero =>
    have e : X = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by simp [e]⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨y, hy, hyx⟩ := exists_mem_ne (s := X) (by omega) x
    have hxy : x ≠ y := Ne.symm hyx
    have hy' : y ∈ X.erase x := mem_erase.mpr ⟨hyx,hy⟩
    have hsize : ((X.erase x).erase y).card = 2*n := by
      rw [card_erase_of_mem hy',card_erase_of_mem hx]
      omega
    obtain ⟨M, count, sub, dis, cov⟩ := ih _ hsize
    have apart : ∀ e ∈ M, Disjoint ({x, y} : Finset I) e := by
      intro e he
      apply disjoint_left.mpr
      intro i hi h
      have h' : i ∈ (X.erase x).erase y := by
        rw [← cov]
        exact mem_biUnion.mpr ⟨e,he,h⟩
      simp only [mem_erase] at h'
      simp only [mem_insert, mem_singleton] at hi
      exact hi.elim h'.2.1 h'.1
    have notin : ({x,y} : Finset I) ∉ M := by
      intro h
      exact disjoint_left.mp (apart _ h) (by simp : x ∈ ({x,y} : Finset I)) (by simp)
    refine ⟨insert {x,y} M, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem notin, count]
    · exact insert_subset (by simp [hxy]) sub
    · intro e he f hf ne
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
      · exact (ne rfl).elim
      · exact apart f hf
      · exact (apart e he).symm
      · exact dis he hf ne
    · rw [biUnion_insert, cov]
      ext i
      simp only [id_eq,mem_union,mem_insert,mem_singleton,mem_erase]
      grind

theorem matching (n : ℕ) (size : 2*n ≤ Fintype.card I) :
    ∃ M : Finset (Finset I), M.card = n ∧ M ⊆ labels I ∧
      (↑M : Set (Finset I)).PairwiseDisjoint id := by
  obtain ⟨X,_,_,h⟩ := exists_subsuperset_card_eq
    (empty_subset (univ : Finset I)) (by simp : (∅ : Finset I).card ≤ 2*n)
      (by simpa using size)
  obtain ⟨M,hm,hs,hd,_⟩ := partition n X h
  exact ⟨M,hm,hs,hd⟩

variable {k j : ℕ} {F G : Set (Finset A)}
    {lab : A → Finset I} {mark : Finset I → A}

/-- The lower bound, allowing labels of size at most two. -/
theorem lower (pos : 0 < j) (size : 2*k ≤ Fintype.card I)
    (pairs : ∀ a, (lab a).card ≤ 2) (witness : Avoids k lab F)
    (T : Finset A) (hT : Hits j F T) : k+j ≤ T.card := by
  obtain ⟨S,_,st,hs⟩ := exists_subsuperset_card_eq (empty_subset T)
    (by simp : (∅ : Finset A).card ≤ min k T.card) (min_le_right k T.card)
  have small : (S.biUnion lab).card ≤ 2*k :=
    (card_biUnion_le_card_mul S lab 2 (fun a _ => pairs a)).trans (by omega)
  obtain ⟨X,hX,_,he⟩ := exists_subsuperset_card_eq (subset_univ _) small (by simpa using size)
  obtain ⟨Q,hQ,avoid⟩ := witness X he
  have sub : T ∩ Q ⊆ T \ S := by
    intro a ha
    obtain ⟨atT,atQ⟩ := mem_inter.mp ha
    exact mem_sdiff.mpr ⟨atT, fun h => avoid a atQ
      (fun _ hv => hX (mem_biUnion.mpr ⟨a,h,hv⟩))⟩
  have h := (hT Q hQ).trans (card_le_card sub)
  rw [card_sdiff_of_subset st] at h
  omega

theorem upper {M : Finset (Finset I)} (hm : M.card = k+j)
    (sub : M ⊆ labels I) (dis : (↑M : Set (Finset I)).PairwiseDisjoint id)
    (right : ∀ e ∈ labels I, lab (mark e) = e) (all : Forces k mark F) :
    Hits j F (M.image mark) := by
  intro Q hQ
  obtain ⟨X,hX,require⟩ := all Q hQ
  let bad := M.filter (fun e => e ⊆ X)
  have bs : bad ⊆ M := filter_subset _ _
  have small : bad.card ≤ k := by
    have cov : bad.biUnion id ⊆ X := by
      intro a ha
      obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp he).2 h
    have n := card_le_card cov
    rw [card_biUnion (dis.subset (show (↑bad : Set (Finset I)) ⊆ (↑M : Set (Finset I)) from fun _ he => bs he))] at n
    have eq : ∑ e ∈ bad, (id e).card = bad.card * 2 := by
      calc
        _ = ∑ _e ∈ bad, 2 := sum_congr rfl (fun _ h => label_iff.mp (sub (bs h)))
        _ = _ := by simp
    rw [eq] at n
    omega
  have inj : Set.InjOn mark (↑(M \ bad) : Set _) := by
    intro e he f hf h
    rw [← right e (sub (mem_sdiff.mp he).1), ← right f (sub (mem_sdiff.mp hf).1), h]
  have below : (M \ bad).image mark ⊆ M.image mark ∩ Q := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨em,eb⟩ := mem_sdiff.mp he
    exact mem_inter.mpr ⟨mem_image_of_mem _ em,
      require e (sub em) (fun ee => eb (mem_filter.mpr ⟨em,ee⟩))⟩
  have n := card_le_card below
  rw [card_image_iff.mpr inj,card_sdiff_of_subset bs] at n
  omega

/-- The same minimum hitting set works for both families and their union. -/
theorem common (pos : 0 < j) (size : 2*(k+j) ≤ Fintype.card I)
    (pairs : ∀ a, (lab a).card ≤ 2)
    (right : ∀ e ∈ labels I, lab (mark e) = e)
    (f₁ : Avoids k lab F) (f₂ : Forces k mark F)
    (g₁ : Avoids k lab G) (g₂ : Forces k mark G) :
    ∃ S : Finset A, Minimum j (k+j) F S ∧ Minimum j (k+j) G S ∧
      Minimum j (k+j) (F ∪ G) S := by
  obtain ⟨M,hm,sub,dis⟩ := matching (k+j) size
  have hf := upper hm sub dis right f₂
  have hg := upper hm sub dis right g₂
  have lf := lower pos (by omega) pairs f₁
  have lg := lower pos (by omega) pairs g₁
  have eq : (M.image mark).card = k+j := le_antisymm
    (card_image_le.trans hm.le) (lf _ hf)
  refine ⟨M.image mark, ⟨hf,eq,lf⟩, ⟨hg,eq,lg⟩, ?_,eq,?_⟩
  · intro Q h
    exact h.elim (hf Q) (hg Q)
  · intro T ht
    exact lf T (fun Q hQ => ht Q (Or.inl hQ))

end Pairs
end LargeTransversals

/-! ## 02  Fractional transversals by double counting -/

namespace LargeTransversals.Pairs

open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-! ## Fractional transversals. The two sums count the same incidence relation. -/

theorem containing {e : Finset I} (he : e.card = 2) {n : ℕ} (hn : 2 ≤ n) :
    ((powersetCard n univ).filter (fun X : Finset I => e ⊆ X)).card =
      (Fintype.card I - 2).choose (n-2) := by
  let B := powersetCard (n-2) (univ \ e)
  have eq : B.image (fun U => U ∪ e) =
      (powersetCard n univ).filter (fun X : Finset I => e ⊆ X) := by
    ext X
    constructor
    · intro h
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      obtain ⟨hu,eq⟩ := mem_powersetCard.mp hU
      have dis : Disjoint U e :=
        disjoint_left.mpr (fun _ ha => (mem_sdiff.mp (hu ha)).2)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint dis]
      omega
    · intro h
      obtain ⟨hx,sub⟩ := mem_filter.mp h
      have size := (mem_powersetCard.mp hx).2
      exact mem_image.mpr ⟨X \ e,mem_powersetCard.mpr
        ⟨fun a ha => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩,
          by rw [card_sdiff_of_subset sub,he,size]⟩,sdiff_union_of_subset sub⟩
  have recover : ∀ U ∈ B, (U ∪ e) \ e = U := by
    intro U hu
    ext x
    have nmem : x ∈ U → x ∉ e :=
      fun h => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  have inj : Set.InjOn (fun U => U ∪ e) (B : Set (Finset I)) := by
    intro U hU V hV same
    rw [← recover U hU, ← recover V hV, show U ∪ e = V ∪ e from same]
  rw [← eq,card_image_iff.mpr inj]
  unfold B
  rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,he]

def FractionalCover (F : Set (Finset A)) (w : A → ℝ) : Prop :=
  (∀ a, 0 ≤ w a) ∧ ∀ Q ∈ F, 1 ≤ ∑ a ∈ Q, w a

def ExactFractional (F : Set (Finset A)) (c : ℝ) : Prop :=
  (∃ w : A → ℝ, FractionalCover F w ∧ ∑ a, w a = c) ∧
  ∀ w : A → ℝ, FractionalCover F w → c ≤ ∑ a, w a

noncomputable def fraction (m k : ℕ) : ℝ :=
  (m.choose 2 : ℝ) / ((m.choose 2 : ℝ) - ((2*k).choose 2 : ℝ))

theorem choose_gap {m k : ℕ} (hk : 0 < k) (hm : 2*k < m) :
    (2*k).choose 2 < m.choose 2 := by
  have aux := Nat.choose_le_choose 2 (show (2*k).succ ≤ m by omega)
  have eq : (2*k).succ.choose 2 = 2*k + (2*k).choose 2 := by
    simpa using Nat.choose_succ_succ (2*k) 1
  rw [eq] at aux
  omega

theorem fractional {k : ℕ} {lab : A → Finset I} {mark : Finset I → A}
    {F : Set (Finset A)} (hk : 0 < k) (hm : 2*k < Fintype.card I)
    (pairs : ∀ a, (lab a).card = 2) (right : ∀ e ∈ labels I, lab (mark e) = e)
    (witness : Avoids k lab F) (forced : Forces k mark F) :
    ExactFractional F (fraction (Fintype.card I) k) := by
  let m := Fintype.card I
  let N : ℝ := m.choose 2
  let B : ℝ := (2*k).choose 2
  have lt : B < N := by
    unfold B N m
    exact_mod_cast choose_gap hk hm
  have hN : 0 < N := lt_of_le_of_lt (by unfold B; positivity) lt
  have gap : 0 < N-B := sub_pos.mpr lt
  change ExactFractional F (N/(N-B))
  constructor
  · let marks := (labels I).image mark
    have inj : Set.InjOn mark (↑(labels I) : Set (Finset I)) := by
      intro e he f hf h
      rw [← right e he,← right f hf,h]
    have cm : (marks.card : ℝ) = N := by
      rw [show marks.card = (labels I).card from card_image_iff.mpr inj, labels_card]
    let w := fun a => if a ∈ marks then (N-B)⁻¹ else (0 : ℝ)
    have total : ∀ Q, ∑ a ∈ Q, w a = ((Q ∩ marks).card : ℝ) * (N-B)⁻¹ := by
      intro Q
      unfold w
      rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    refine ⟨w, ⟨?_,?_⟩, ?_⟩
    · intro a
      unfold w
      split <;> positivity
    · intro Q hQ
      obtain ⟨X,hx,hit⟩ := forced Q hQ
      let outside := labels I \ powersetCard 2 X
      have bad : powersetCard 2 X ⊆ labels I := powersetCard_mono (subset_univ _)
      have sub : outside.image mark ⊆ Q ∩ marks := by
        intro a ha
        obtain ⟨e,he,rfl⟩ := mem_image.mp ha
        obtain ⟨eg,en⟩ := mem_sdiff.mp he
        exact mem_inter.mpr ⟨hit e eg (fun h => en
          (mem_powersetCard.mpr ⟨h,label_iff.mp eg⟩)),mem_image_of_mem _ eg⟩
      have h := card_le_card sub
      have inj' : Set.InjOn mark (↑outside : Set (Finset I)) :=
        inj.mono (fun _ he => (mem_sdiff.mp he).1)
      rw [card_image_iff.mpr inj'] at h
      unfold outside at h
      rw [card_sdiff_of_subset bad,labels_card,card_powersetCard,hx] at h
      have req : N-B ≤ ((Q ∩ marks).card : ℝ) := by
        unfold N B m
        rw [← Nat.cast_sub (choose_gap hk hm).le]
        exact_mod_cast h
      rw [total]
      exact (le_of_eq (mul_inv_cancel₀ gap.ne').symm).trans
        (mul_le_mul_of_nonneg_right req (by positivity))
    · rw [total, univ_inter,cm,div_eq_mul_inv]
  · intro w hw
    let choices := powersetCard (2*k) (univ : Finset I)
    let L : ℝ := choices.card
    let H : ℝ := (m-2).choose (2*k-2)
    have hL : 0 < L := by
      unfold L choices
      rw [card_powersetCard,card_univ]
      exact_mod_cast Nat.choose_pos hm.le
    have balance : L*B = N*H := by
      unfold L choices B N H m
      rw [card_powersetCard,card_univ]
      exact_mod_cast Nat.choose_mul (n := Fintype.card I) (k := 2*k)
        (s := 2) (by omega)
    let val := fun (X : Finset I) (a : A) => if lab a ⊆ X then 0 else w a
    have one : ∀ X ∈ choices, 1 ≤ ∑ a, val X a := by
      intro X hX
      obtain ⟨Q,hQ,avoids⟩ := witness X (mem_powersetCard.mp hX).2
      have sub : Q ⊆ univ.filter (fun a => ¬lab a ⊆ X) :=
        fun a ha => mem_filter.mpr ⟨mem_univ _,avoids a ha⟩
      have mass := (hw.2 Q hQ).trans
        (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => hw.1 a))
      simpa [sum_filter,val] using mass
    have sumVal : ∀ a, ∑ X ∈ choices, val X a = L*w a - H*w a := by
      intro a
      have cols : (choices.filter (fun X => lab a ⊆ X)).card =
          (m-2).choose (2*k-2) := containing (pairs a) (by omega)
      calc
        _ = ∑ X ∈ choices, (w a - if lab a ⊆ X then w a else 0) := by
          refine sum_congr rfl ?_
          intro X _
          unfold val
          split <;> simp
        _ = _ := by
          rw [sum_sub_distrib, ← sum_filter,sum_const,sum_const,cols,nsmul_eq_mul,
            nsmul_eq_mul]
    have cover : L ≤ L * (∑ a, w a) - H * (∑ a, w a) := by
      calc
        L = ∑ _X ∈ choices, (1 : ℝ) := by simp [L]
        _ ≤ ∑ X ∈ choices, ∑ a, val X a := sum_le_sum one
        _ = _ := by
          rw [sum_comm]
          simp_rw [sumVal]
          rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
    apply (div_le_iff₀ gap).mpr
    apply le_of_mul_le_mul_left _ hL
    calc
      L*N ≤ (L*(∑ a,w a) - H*(∑ a,w a))*N := mul_le_mul_of_nonneg_right cover hN.le
      _ = _ := by
        linarith only [congrArg (fun u : ℝ => u * ∑ a, w a) balance]

end LargeTransversals.Pairs

/-! ## 03  The complete pair family -/

open Finset
namespace LargeTransversals.Pairs

/-! ## A completely explicit extremal set system, without graph hypotheses -/

def completeFamily (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    Set (Finset (Finset I)) :=
  {Q | ∃ X : Finset I, X.card = 2*k ∧ Q = labels I \ powersetCard 2 X}

theorem completeFamily_exact (I : Type*) [Fintype I] [DecidableEq I]
    (k j : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (many : 2*(k+j) ≤ Fintype.card I) :
    (∃ M, Minimum j (k+j) (completeFamily I k) M) ∧
      ExactFractional (completeFamily I k) (fraction (Fintype.card I) k) := by
  obtain ⟨defaultPair,hd⟩ := card_pos.mp (show 0 < (labels I).card by
    rw [labels_card]
    exact Nat.choose_pos (by omega))
  let lab := fun e : Finset I => if e.card = 2 then e else defaultPair
  have pair : ∀ e, (lab e).card = 2 := by
    intro e
    unfold lab
    split
    · assumption
    · exact label_iff.mp hd
  have right : ∀ e ∈ labels I, lab (id e) = e := by
    intro e he
    simp [lab,label_iff.mp he]
  have no : Avoids k lab (completeFamily I k) := by
    intro X hx
    refine ⟨labels I \ powersetCard 2 X, ⟨X,hx,rfl⟩,?_⟩
    intro e he subset
    obtain ⟨ok,miss⟩ := mem_sdiff.mp he
    have eq : lab e=e := right _ ok
    rw [eq] at subset
    exact miss (mem_powersetCard.mpr ⟨subset,label_iff.mp ok⟩)
  have yes : Forces k id (completeFamily I k) := by
    rintro Q ⟨X,hx,rfl⟩
    refine ⟨X,hx,?_⟩
    intro e he hit
    exact mem_sdiff.mpr ⟨he,fun h => hit (mem_powersetCard.mp h).1⟩
  obtain ⟨M,test,_⟩ := common hj many (fun e => (pair e).le) right no yes no yes
  exact ⟨⟨M,test⟩,fractional hk (by omega) pair right no yes⟩

end LargeTransversals.Pairs

/-! ## 04  The quadratic maximum and local losses -/

/-! ## The quadratic score and the symmetric-difference estimate

We work with integer counts but evaluate the estimates in the ordered field ℝ.
The subscript 'core' excludes the terminal blocks. -/
namespace LargeTransversals.Comparison

open Finset

/-- The score when y tours have been omitted. -/
noncomputable def score (m W D y : ℝ) : ℝ :=
  W * (m*(m-1)/2 - y*(y-1)/2) - 2*D*(m-1)*(m-y)

theorem quadratic (m W D k y : ℝ) (tune : 2*D*(m-1) = W*(2*k-1/2)) :
    score m W D y = score m W D (2*k) - W/2*(y-2*k)^2 := by
  unfold score
  rw [tune]
  ring

/-- All numerical hypotheses pertaining to the lengths of the pieces.
The parameter r is the prescribed connectivity, k the avoidance size. -/
structure Scale where
  r : ℕ
  k : ℕ
  m : ℕ
  a : ℕ
  D : ℕ
  len : ℕ
  rpos : 1 ≤ r
  kpos : 1 ≤ k
  dpos : 4 ≤ D
  chooseM : m = 5*(4*k-1)*a + 1
  large : 10^12 * r^2 * k ≤ len
  many : len+1 ≤ a

namespace Scale
variable (s : Scale)

def W : ℕ := 20*s.a*s.D
def T : ℕ := (10*s.r+1)*50*s.k*s.W + 10*s.r
noncomputable def peak : ℝ := score s.m s.W s.D (2*(s.k:ℝ))

lemma width : 0 < s.W := by
  have := s.many
  have := s.dpos
  have ha : 0 < s.a := by omega
  have hd : 0 < s.D := by omega
  unfold W
  positivity

lemma enoughLabels : 2*s.k+2 < s.m := by
  have hk := s.kpos
  have ha := s.many
  have h := Nat.mul_le_mul_left (5*(4*s.k-1)) (show 1 ≤ s.a by omega)
  rw [s.chooseM]
  omega

theorem profile (y : ℝ) :
    score s.m s.W s.D y = s.peak - (s.W:ℝ)/2*(y-2*s.k)^2 := by
  apply quadratic
  have hk := s.kpos
  rw [s.chooseM]
  unfold W
  push_cast [Nat.cast_sub (show 1 ≤ 4*s.k by omega)]
  ring

lemma T_upper : s.T ≤ 560*s.r*s.k*s.W := by
  have hk := s.kpos
  have hw := s.width
  have hr := s.rpos
  have aux := Nat.mul_le_mul_left (10*s.r) (show 1 ≤ s.k*s.W from Nat.mul_pos hk hw)
  have aux' := Nat.mul_le_mul_right (50*s.k*s.W) hr
  unfold T
  nlinarith only [aux,aux']

lemma T_large : 25*s.k*s.W < s.T := by
  have h := Nat.mul_pos s.kpos s.width
  unfold T
  nlinarith [Nat.zero_le (s.r * s.k * s.W)]

lemma piece_gap : 25*s.k*s.W + 2*s.D < 50*s.k*s.W := by
  have hw : s.D ≤ s.W := by
    have ha := s.many
    exact (Nat.one_mul s.D).symm.le.trans
      (Nat.mul_le_mul_right _ (by omega : 1 ≤ 20*s.a))
  have := Nat.mul_le_mul_right s.W s.kpos
  have := s.width
  nlinarith

lemma cap : 10*s.D*(s.len+1) ≤ s.W := by
  unfold W
  have aux := Nat.mul_le_mul_left (10*s.D) s.many
  nlinarith only [aux,Nat.zero_le (s.D*s.a)]

lemma length_lower : 13000 < s.len := by
  have x : 1 ≤ s.r ^ 2 * s.k := Nat.mul_pos (by have := s.rpos; positivity) s.kpos
  have z := s.large
  rw [Nat.mul_assoc] at z
  omega
end Scale

/-- Local four-port test. The six counts stand for the two possible chords
and the four edges leading from chord ends to ports. -/
theorem fourPorts (c c' a b a' b' : ℕ)
    (h₁ : a+c = 1) (h₂ : b+c = 1)
    (h₃ : a'+c' = 1) (h₄ : b'+c' = 1)
    (no₁ : c+b' ≤ 1) (no₂ : c'+b ≤ 1) :
    a=b ∧ b=a' ∧ a'=b' := by omega

/-- c pieces need 2c-h exits. All but one go to the separator. -/
theorem terminal_budget {r c h : ℕ} (ends : h ≤ 2)
    (inc : 2*c ≤ 20*r+1+h) :
    c ≤ 10*r+1 ∧ (10*r+1 ≤ c → 1 ≤ h ∧ (h=1 → 2*c = 20*r+1+h)) := by
  omega

theorem ordinary_budget {r z h touched other : ℕ}
    (missed : 10*r+1 ≤ touched+z)
    (inc : 2*touched+other ≤ 20*r+2+h) : other ≤ 2*z+h := by omega

/-- Sum the expansion bounds of Lemma 3.1(ii) over all tour indices. -/
theorem defects {I : Type*} [Fintype I] {t z outside attach : ℕ}
    (changes partials : I → ℕ)
    (acct : t = outside + attach + ∑ i, changes i)
    (external : outside ≤ 2*z+2)
    (term : attach ≤ outside+2)
    (partialCount : ∑ i, partials i ≤ 2*(z+2+attach))
    (expand : ∀ i, changes i ≤ 1000 * partials i) :
    t ≤ 13000*(z+1) := by
  have h : (∑ i, changes i) ≤ 1000 * ∑ i, partials i := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun i _ => expand i)
  omega

/-- The key gain inequality, using *both* bounds on extra blocks. -/
theorem extra_gain (k y b p : ℝ) (hk : 0 ≤ k) (hy : 0 ≤ y)
    (hb : 0 ≤ b) (hp : 0 ≤ p)
    (pairs : 2*b ≤ y*(y-1)) (paths : b ≤ 3*p*(y+2))
    (gap : y < 2 → b = 0) :
    b - (y-2*k)^2/2 ≤ 24*k*p := by
  by_cases small : y < 2
  · rw [gap small]
    nlinarith [sq_nonneg (y-2*k),mul_nonneg hk hp]
  have pos : 0 < y := by linarith
  have h₁ : b * (y-2*k)^2 ≤ y^2 * (y-2*k)^2 / 2 := by
    have h : b ≤ y^2/2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (y-2*k))]
  have h₂ : y^2 * (b-(y-2*k)^2/2) ≤ y*(4*k*b) := by
    nlinarith only [h₁,mul_nonneg hb (sq_nonneg k)]
  have h₃ := le_of_mul_le_mul_left (a:=y)
    (show y*(y*(b-(y-2*k)^2/2)) ≤ y*(4*k*b) by linarith only [h₂]) pos
  have h₄ : b ≤ 6*p*y := by nlinarith
  apply le_of_mul_le_mul_left _ pos
  linarith only [h₃, mul_le_mul_of_nonneg_left h₄ hk]

/-- Scale data extracted from an individual comparison. For the number
of pieces z and the size t of the change graph we keep distinct counts. -/
structure Account (s : Scale) where
  y : ℕ
  b : ℕ
  z : ℕ
  t : ℕ
  vertices : ℕ
  core : ℕ
  tips : ℕ
  visited : ℕ
  changes : t ≤ 13000*(z+1)
  pairs : 2*b ≤ y*(y-1)
  localBound : (core:ℝ) ≤ score s.m s.W s.D y + s.W*(b:ℝ) +
                 10*s.D*(vertices:ℝ) - s.W*(z:ℝ)/(200*s.r)
  -- This only concerns the pieces outside the core.
  terminalCap : tips ≤ visited*s.T

namespace Account
variable {s : Scale} (u : Account s)

def total : ℕ := u.core+u.tips

/-- Combinatorial consequences of covering V(F) by p short paths. -/
structure Cover (p : ℕ) : Prop where
  short : u.vertices ≤ (s.len+1)*p
  sparse : u.b ≤ 3*p*(u.y+2)
  isolated : u.visited ≤ 2*p

lemma coreBound {p : ℕ} (h : u.Cover p) :
    (u.core : ℝ) ≤ s.peak + 25*s.k*s.W*(p:ℝ) - s.W*(u.z:ℝ)/(200*s.r) := by
  have gap : (u.y:ℝ) < 2 → (u.b:ℝ) = 0 := by
    intro hy
    have h' : u.y < 2 := by exact_mod_cast hy
    have c := u.pairs
    have zero : u.y-1=0 := by omega
    rw [zero,mul_zero] at c
    exact_mod_cast (show u.b = 0 by omega)
  have est : 2*(u.b:ℝ) ≤ (u.y:ℝ)*(u.y-1 : ℝ) := by
    by_cases y0 : u.y = 0
    · have zero := gap (by simp [y0])
      simp [y0,zero]
    · have aux := u.pairs
      have yy := Nat.cast_sub (R:=ℝ) (show 1 ≤ u.y by omega)
      have aux' := Nat.cast_le (α:=ℝ) |>.mpr aux
      push_cast [yy] at aux'
      exact aux'
  have g := extra_gain s.k u.y u.b p (by positivity) (by positivity)
    (by positivity) (by positivity) est (by exact_mod_cast h.sparse) gap
  have c : 10*s.D*(u.vertices:ℝ) ≤ s.W*(p:ℝ) := by
    have a := Nat.mul_le_mul_left (10*s.D) h.short
    have d := Nat.mul_le_mul_right p s.cap
    rw [← Nat.mul_assoc] at a
    exact_mod_cast a.trans d
  have loc := u.localBound
  rw [s.profile] at loc
  have g' := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg s.W)
  have slack : (s.W:ℝ)*p ≤ s.k*(s.W:ℝ)*p := by
    have hh : 1 ≤ (s.k:ℝ) := by exact_mod_cast s.kpos
    have := mul_le_mul_of_nonneg_right hh (show 0 ≤ (s.W:ℝ)*p by positivity)
    linarith only [this]
  linarith only [g', c, loc, slack]

lemma totalBound {p : ℕ} (h : u.Cover p) :
    (u.total:ℝ) ≤ s.peak + (25*s.k*s.W+2*s.T)*(p:ℝ) - s.W*(u.z:ℝ)/(200*s.r) := by
  have a := u.terminalCap.trans (Nat.mul_le_mul_right _ h.isolated)
  have b : (u.tips:ℝ) ≤ (2:ℝ)*p*s.T := by exact_mod_cast a
  unfold total
  rw [Nat.cast_add]
  linarith only [u.coreBound h, b]

end Account
end LargeTransversals.Comparison

/-! ## 04a  Physical sizes of the missed pieces and terminal caps -/

namespace LargeTransversals.Comparison
open Finset
variable {s : Scale} {u z h : ℕ}

/-- In the special replacement the 10r+1 pieces differ by at most two.
The same lower bound holds for the nine unsplit matching pieces. -/
lemma least_piece (s : Scale) (b : ℕ)
    (balanced : s.W ≤ 10*(s.D+2+10*s.r+(10*s.r+1)*(b+2))) :
    (s.W:ℝ)/(200*s.r) + 10*s.D ≤ b := by
  have hr := s.rpos
  have hd := s.dpos
  have growth : s.r ≤ s.r^2*s.k := by
    have hk := s.kpos
    exact (show s.r ≤ s.r^2 from Nat.le_self_pow (by decide) _).trans
      (by simpa using Nat.mul_le_mul_left (s.r^2) hk)
  have wide : 5000*s.r*s.D ≤ s.W := by
    unfold Scale.W
    apply Nat.mul_le_mul_right
    have hh := s.large
    rw [Nat.mul_assoc] at hh
    have := s.many
    omega
  have rough : s.W ≤ 110*s.r*b + 400*s.r*s.D := by
    have p := Nat.mul_le_mul_right b hr
    have q := Nat.mul_le_mul_right s.D hr
    have t := Nat.mul_le_mul_left s.r hd
    linarith only [balanced,p,q,t,hr]
  have enough : s.W + 200*s.r*(10*s.D) ≤ 200*s.r*b := by
    linarith only [wide,rough,Nat.zero_le (s.r*s.D)]
  have pos : 0 < (s.r:ℝ) := by exact_mod_cast hr
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have key : (s.W:ℝ) + 200*s.r*(10*(s.D:ℝ)) ≤ 200*s.r*(b:ℝ) := by
    exact_mod_cast enough
  linarith only [key]

/-- Count vertices of missed pieces before passing to the real score. -/
structure Mass (s : Scale) (u z : ℕ) where
  least : ℕ
  balanced : s.W ≤ 10*(s.D+2+10*s.r+(10*s.r+1)*(least+2))
  disjoint : u + z*least ≤ s.W + 6*s.D

theorem Mass.bound (m : Mass s u z) :
    (u:ℝ) + z*((s.W:ℝ)/(200*s.r)+10*s.D) ≤ s.W+6*(s.D:ℝ) := by
  have paid : (u:ℝ) + z*(m.least:ℝ) ≤ s.W+6*(s.D:ℝ) := by exact_mod_cast m.disjoint
  exact le_trans (by gcongr; exact least_piece s m.least m.balanced) paid

/-- Local counts for one terminal block. There may be any number of
padding pieces, but each is much smaller than a large piece. -/
structure Terminal (s : Scale) where
  ends : ℕ
  large : ℕ
  extras : ℕ
  used : ℕ
  atMostTwo : ends ≤ 2
  exits : 2*(large+extras) ≤ 20*s.r+1+ends
  order : used ≤ large*(50*s.k*s.W)+extras*(2*s.D)+10*s.r

lemma Terminal.cap (a : Terminal s) : a.used ≤ s.T := by
  have total := (terminal_budget a.atMostTwo a.exits).1
  have fit := Nat.mul_le_mul_right (50*s.k*s.W) total
  have gap := Nat.mul_le_mul_left a.extras
    (show 2*s.D ≤ 50*s.k*s.W by have := s.piece_gap; omega)
  unfold Scale.T
  linarith only [fit,gap,a.order]

lemma Terminal.missing (a : Terminal s) (miss : a.large < 10*s.r+1) :
    a.used + 50*s.k*s.W ≤ s.T + 2*s.D := by
  have total := (terminal_budget a.atMostTwo a.exits).1
  have fit := Nat.mul_le_mul_right (50*s.k*s.W - 2*s.D) miss
  have edge := Nat.mul_le_mul_right (2*s.D) total
  have id : (50*s.k*s.W - 2*s.D) + 2*s.D = 50*s.k*s.W :=
    Nat.sub_add_cancel (by have := s.piece_gap; omega)
  have m : (a.large+1)*(50*s.k*s.W - 2*s.D) ≤ (10*s.r+1)*(50*s.k*s.W - 2*s.D) := fit
  have core := a.order
  unfold Scale.T
  change a.used ≤ a.large*(50*s.k*s.W)+a.extras*(2*s.D)+10*s.r at core
  rw [← id] at core
  have r := congrArg (fun x => (10*s.r+1)*x) id
  change (10*s.r+1)*_ = (10*s.r+1)*_ at r
  linarith only [m,edge,core,r,id]

theorem Terminal.sum_bound (a : Fin h → Terminal s) :
    ∑ j, (a j).used ≤ h*s.T := by
  apply (sum_le_sum (s:=univ) (fun i _ => (a i).cap)).trans
  simp

/-- A pair of near-optimal terminals has visited every large piece. -/
theorem Terminal.all_large (a : Fin h → Terminal s) (two : h = 2)
    (gain : 2*s.T + 2*s.D < (∑ i, (a i).used) + 50*s.k*s.W) :
    ∀ i, 10*s.r+1 ≤ (a i).large := by
  intro i
  by_contra! miss
  have one := (a i).missing miss
  have rest : ∑ j ∈ univ.erase i, (a j).used ≤ s.T := by
    apply (sum_le_sum (s:=univ.erase i) (fun j _ => (a j).cap)).trans
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,two]
    simp
  have split := sum_erase_add _ (fun j => (a j).used) (mem_univ i)
  omega

end LargeTransversals.Comparison

/-! ## 05  Exclusion of large deviations -/

namespace LargeTransversals.Comparison
namespace Account
variable {s : Scale} (u : Account s)

/-- If the change graph is long, its cover would cost more than could be gained. -/
lemma longPenalty {p : ℕ} (long : s.len ≤ u.t) (size : s.len * p ≤ 3*u.t) :
    (25*s.k*s.W + 2*s.T)*(p:ℝ) < s.W * (u.z:ℝ)/(200*s.r) := by
  have cnt := u.changes
  have minLength := s.length_lower
  have hz : 0 < u.z := by omega
  have cp : s.len * p ≤ 78000 * u.z := by omega
  have wide := Nat.mul_le_mul_right p s.large
  have cut : 10^12 * s.r^2 * s.k * p ≤ 78000 * u.z := wide.trans cp
  have ctrl : 25*s.k*s.W + 2*s.T ≤ 1145*s.r*s.k*s.W := by
    have h₁ := s.T_upper
    have h₂ := Nat.mul_le_mul_right (25*s.k*s.W) s.rpos
    linarith only [h₁,h₂]
  have strict : 229000*s.r^2*s.k*p < u.z := by
    rw [show 229000*s.r^2*s.k*p=229000*(s.r^2*s.k*p) by ring]
    rw [show 10^12*s.r^2*s.k*p=1000000000000*(s.r^2*s.k*p) by ring] at cut
    omega
  have lhs : (25*s.k*s.W+2*s.T)*p*(200*s.r) < s.W*u.z := by
    calc
      _ ≤ (1145*s.r*s.k*s.W)*p*(200*s.r) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ctrl)
      _ = s.W*(229000*s.r^2*s.k*p) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left strict s.width
  have hr : (0:ℝ) < s.r := by exact_mod_cast s.rpos
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 200*s.r)).mpr
  exact_mod_cast lhs

/-- The covering assumption is used only when the symmetric difference
has at least len edges. It does not assume any extremality conclusion. -/
theorem short (competitive : s.peak ≤ u.total)
    (split : s.len ≤ u.t → ∃ p, u.Cover p ∧ s.len*p ≤ 3*u.t) : u.t < s.len := by
  by_contra! h
  obtain ⟨p,hp,cnt⟩ := split h
  linarith only [competitive, u.totalBound hp, u.longPenalty h cnt]

theorem cycleEquality (competitive : s.peak ≤ u.total) (empty : u.Cover 0) :
    (u.total:ℝ) = s.peak ∧ u.y = 2*s.k ∧ u.z = 0 := by
  have h₀ := empty.isolated
  have h₁ := empty.short
  have h₂ := empty.sparse
  have h₃ := u.terminalCap
  have hv : u.vertices = 0 := by omega
  have hb : u.b = 0 := by simp at h₂; omega
  have ht : u.tips = 0 := by rw [show u.visited = 0 by omega,zero_mul] at h₃; omega
  have hloc := u.localBound
  rw [s.profile,hv,hb] at hloc
  simp only [Nat.cast_zero,mul_zero,add_zero] at hloc
  unfold total at *
  rw [ht, add_zero] at competitive ⊢
  have hr : (0:ℝ) < s.r := by exact_mod_cast s.rpos
  have hw : (0:ℝ) < s.W := by exact_mod_cast s.width
  have yloss : 0 ≤ (s.W:ℝ)/2*(u.y-2*s.k : ℝ)^2 := by positivity
  have zloss : 0 ≤ s.W*(u.z:ℝ)/(200*s.r) := by positivity
  refine ⟨by linarith only [competitive,hloc,yloss,zloss],?_,?_⟩
  · have eq : (u.y:ℝ) = 2*s.k := by
      by_contra h
      have plus := mul_pos (by positivity : (0:ℝ) < s.W/2)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
      linarith only [competitive,hloc,plus,zloss]
    exact_mod_cast eq
  · by_contra hn
    have hz : 0 < (u.z:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have plus : 0 < s.W*(u.z:ℝ)/(200*s.r) := by positivity
    linarith only [competitive,hloc,yloss,plus]

/-- If a visited terminal misses a large piece, the graph construction gives
the opposite weak inequality to the strict terminal estimate below. -/
theorem pathTerminals (competitive : s.peak + 2*s.T ≤ (u.total:ℝ))
    (small : u.Cover 1) :
    u.visited = 2 ∧ 2*s.T+2*s.D < u.tips + 50*s.k*s.W := by
  have basic := u.coreBound small
  have loss : 0 ≤ (s.W:ℝ)*u.z/(200*s.r) := by positivity
  unfold total at competitive
  push_cast at competitive basic
  have tips : 2*s.T ≤ u.tips + 25*s.k*s.W := by
    have h : (2:ℝ)*s.T ≤ u.tips + 25*s.k*s.W := by linarith only [competitive,basic,loss]
    exact_mod_cast h
  have cap := u.terminalCap
  have upper := small.isolated
  have lower := s.T_large
  have two : u.visited = 2 := by
    by_contra ne
    have h := Nat.mul_le_mul_right s.T (show u.visited ≤ 1 by omega)
    omega
  exact ⟨two,by have := s.piece_gap; omega⟩

end Account
end LargeTransversals.Comparison

/-! ## 06  Splitting the symmetric difference -/

/-! ## Cutting trails into short pieces

The input is the decomposition into one open chain (in the path case)
and cycles. The estimates below use only its lengths and the counts on
the short subpaths. This keeps parity arguments separate from arithmetic. -/
namespace LargeTransversals.Comparison
open Finset

def chunks (len n : ℕ) : ℕ := (n+len-1)/len

lemma chunks_bound {len : ℕ} (hl : 0 < len) (n : ℕ) :
    len * chunks len n ≤ n+len := by
  unfold chunks
  exact (Nat.mul_div_le _ _).trans (by omega)

lemma chunks_one {len n : ℕ} (hl : 0 < n) (hn : n ≤ len) :
    chunks len n = 1 := by
  have a : 0 < len := by omega
  unfold chunks
  have h : len ≤ n+len-1 := by omega
  have h' : n+len-1 < 2*len := by omega
  have e := (Nat.le_div_iff_mul_le a).mpr (show 1*len ≤ n+len-1 by omega)
  have d := (Nat.div_lt_iff_lt_mul a).mpr h'
  omega

/-- A collection of closed trails of lengths strictly above len.
The optional open component is cut once even if it is a singleton. -/
structure Cuts (len : ℕ) where
  cycles : List ℕ
  oddPath : Bool
  pathLen : ℕ
  closed : oddPath = false → pathLen = 0
  girth : ∀ n ∈ cycles, len < n

namespace Cuts
variable {len : ℕ} (f : Cuts len)

def edges : ℕ := f.cycles.sum + f.pathLen

def count : ℕ := (f.cycles.map (chunks len)).sum +
  if f.oddPath then max 1 (chunks len f.pathLen) else 0

lemma closed_bound (hl : 0 < len) (C : List ℕ) (hg : ∀ n ∈ C, len < n) :
    len * (C.map (chunks len)).sum ≤ 2*C.sum := by
  induction C with
  | nil => simp
  | cons n ns ih =>
    have nn := hg n (by simp)
    have rem := ih (fun m hm => hg m (by simp [hm]))
    have := chunks_bound hl n
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

lemma count_large (hl : 0 < len) (big : len ≤ f.edges) :
    len*f.count ≤ 3*f.edges := by
  have aux := closed_bound hl f.cycles f.girth
  have step := chunks_bound hl f.pathLen
  unfold edges at *
  unfold count
  rw [Nat.mul_add]
  split
  · rcases le_total 1 (chunks len f.pathLen) with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h,Nat.mul_one]
      omega
  · rw [Nat.mul_zero]
    omega

lemma empty_cycles (small : f.edges < len) : f.cycles = [] := by
  unfold edges at small
  cases h : f.cycles with
  | nil => rfl
  | cons n ns =>
    rw [h,List.sum_cons] at small
    have := f.girth n (by simp [h])
    omega

lemma count_small (small : f.edges < len) :
    f.count = if f.oddPath then 1 else 0 := by
  have eq := f.empty_cycles small
  have less : f.pathLen < len := by unfold edges at small; omega
  unfold count
  rw [eq]
  simp only [List.map_nil,List.sum_nil,zero_add]
  split
  · by_cases h : f.pathLen=0
    · rw [h]
      have zero : chunks len 0 = 0 := by
        unfold chunks
        apply Nat.div_eq_of_lt
        omega
      rw [zero]
      decide
    · rw [chunks_one (by omega) less.le, max_self]
  · rfl

lemma no_changes (small : f.edges < len) (cyc : f.oddPath = false) :
    f.edges = 0 := by
  simp [edges, f.empty_cycles small, f.closed cyc]

end Cuts

namespace Account
variable {s : Scale} (u : Account s)

/-- The three per-path tests in §§3 and 5, including the singleton convention. -/
structure LocalCover (p : ℕ) where
  length : Fin p → ℕ
  extras : Fin p → ℕ
  terminals : Fin p → ℕ
  short : ∀ i, length i ≤ s.len
  few : ∀ i, extras i ≤ 3*(u.y+2)
  separated : ∀ i, terminals i ≤ 2
  covers : u.vertices ≤ ∑ i, (length i+1)
  coversExtras : u.b ≤ ∑ i, extras i
  coversEnds : u.visited ≤ ∑ i, terminals i

lemma cover_of_local {p : ℕ} (h : u.LocalCover p) : u.Cover p := by
  constructor
  · apply h.covers.trans
    calc
      _ ≤ ∑ _i : Fin p, (s.len+1) :=
        sum_le_sum (fun i _ => Nat.add_le_add_right (h.short i) 1)
      _ = _ := by simp [mul_comm]
  · apply h.coversExtras.trans
    calc
      _ ≤ ∑ _i : Fin p, 3*(u.y+2) := sum_le_sum (fun i _ => h.few i)
      _ = _ := by simp; ring
  · apply h.coversEnds.trans
    calc
      _ ≤ ∑ _i : Fin p, 2 := sum_le_sum (fun i _ => h.separated i)
      _ = _ := by simp [mul_comm]

/-- No component of the symmetric difference can have length at least len. -/
theorem reduce (f : Cuts s.len) (tallied : u.t = f.edges)
    (cover : u.LocalCover f.count) (h : s.peak ≤ u.total) :
    u.t < s.len ∧ u.Cover (if f.oddPath then 1 else 0) := by
  have c := u.cover_of_local cover
  have h' := u.short h (by
    intro big
    rw [tallied] at big ⊢
    exact ⟨f.count,c,f.count_large (by have := s.length_lower; omega) big⟩)
  have q := f.count_small (tallied ▸ h')
  rw [q] at c
  exact ⟨h',c⟩

end Account
end LargeTransversals.Comparison

/-! ## 06a  Counting changes in a four-regular tour -/

namespace LargeTransversals.Tours
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An undirected edge is stored in both orientations. -/
def outgoing (A : Finset (V × V)) (x : V) := A.filter (fun a => a.1 = x)
def leaving (A : Finset (V × V)) (S : Finset V) :=
  A.filter (fun a => a.1 ∈ S ∧ a.2 ∉ S)
def fromSet (A : Finset (V × V)) (S : Finset V) := A.filter (fun a => a.1 ∈ S)
def boundary (L : Finset (V × V)) : Finset V :=
  univ.filter (fun x => 0 < (outgoing L x).card ∧ (outgoing L x).card < 4)

omit [Fintype V] in
lemma four (A : Finset (V × V)) (regular : ∀ x, (outgoing A x).card = 4)
    (S : Finset V) : (fromSet A S).card = 4*S.card := by
  unfold fromSet
  rw [← sum_card_fiberwise_eq_card_filter A S Prod.fst]
  change (∑ x ∈ S, (outgoing A x).card) = 4*S.card
  simp [regular,mul_comm]

/-- The geometric input for one tour is ordinary edge expansion on sets
of at most half the vertices. The bound on changed edges is a consequence. -/
structure Change (V : Type*) [DecidableEq V] [Fintype V] (t b : ℕ) where
  A : Finset (V × V)
  L : Finset (V × V)
  sub : L ⊆ A
  rev : ∀ a ∈ L, a.swap ∈ L
  regular : ∀ x, (outgoing A x).card = 4
  expand : ∀ S : Finset V, 2*S.card ≤ Fintype.card V → S.card ≤ 100*(leaving A S).card
  minority : t ≤ Fintype.card V
  edges : L.card = 2*t
  partials : (boundary L).card = b

/-- The proof of Lemma 3.1(ii). Reverse every edge leaving the full
vertices to count it at a vertex of partial degree. -/
theorem Change.bound {t b : ℕ} (c : Change V t b) : t ≤ 1000*b := by
  let F := univ.filter (fun x => (outgoing c.L x).card = 4)
  have full : ∀ x ∈ F, outgoing c.A x = outgoing c.L x := by
    intro x hx
    refine (eq_of_subset_of_card_le (filter_subset_filter _ c.sub) ?_).symm
    change (outgoing c.A x).card ≤ (outgoing c.L x).card
    rw [c.regular,(mem_filter.mp hx).2]
  have inside : fromSet c.A F ⊆ c.L := by
    intro a ha
    obtain ⟨edge,src⟩ := mem_filter.mp ha
    have ar : a ∈ outgoing c.A a.1 := mem_filter.mpr ⟨edge,rfl⟩
    rw [full _ src] at ar
    exact (mem_filter.mp ar).1
  have many := card_le_card inside
  rw [four _ c.regular,c.edges] at many
  have half : 2*F.card ≤ Fintype.card V := by have := c.minority; omega
  have onBoundary : ∀ a ∈ c.L, a.1 ∉ F → a.1 ∈ boundary c.L := by
    intro a edge out
    have mem : a ∈ outgoing c.L a.1 := mem_filter.mpr ⟨edge,rfl⟩
    have pos := card_pos.mpr ⟨_,mem⟩
    have ne : (outgoing c.L a.1).card ≠ 4 :=
      fun eq => out (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have h : (outgoing c.L a.1).card ≤ (outgoing c.A a.1).card :=
      card_le_card (filter_subset_filter _ c.sub)
    rw [c.regular] at h
    exact mem_filter.mpr ⟨mem_univ _,pos,by omega⟩
  have cut : (leaving c.A F).card ≤ (fromSet c.A (boundary c.L)).card := by
    apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
    intro a ha
    obtain ⟨edge,src,dst⟩ := mem_filter.mp ha
    have back := c.rev a (inside (mem_filter.mpr ⟨edge,src⟩))
    exact mem_filter.mpr ⟨c.sub back,onBoundary _ back dst⟩
  rw [four _ c.regular,c.partials] at cut
  have exp := c.expand F half
  have all : c.L ⊆ fromSet c.A (F ∪ boundary c.L) := by
    intro a edge
    refine mem_filter.mpr ⟨c.sub edge, mem_union.mpr ?_⟩
    exact or_iff_not_imp_left.mpr (onBoundary _ edge)
  have total := card_le_card all
  have union := card_union_le F (boundary c.L)
  rw [c.edges,four _ c.regular] at total
  rw [c.partials] at union
  omega

end LargeTransversals.Tours

/-! ## 07  Incidence counts for the complete graph -/

open Finset
namespace LargeTransversals.Comparison
open Pairs

/-! ## Summing the individual block allowances

Each pair contributes W when at least one of its indices is retained and
costs 2D for each retained index. A complete double count, including all
omitted pairs, gives exactly the quadratic score. -/

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma incidence (i : I) :
    ((labels I).filter (fun e => i ∈ e)).card = Fintype.card I - 1 := by
  let M := univ.erase i
  have h : M.image (fun j => ({i,j} : Finset I)) =
      (labels I).filter (fun e => i ∈ e) := by
    ext e
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      have hij := Ne.symm (mem_erase.mp hj).1
      simp [hij]
    · intro he
      obtain ⟨hc,hi⟩ := mem_filter.mp he
      have hcard : (e.erase i).card = 1 := by
        rw [card_erase_of_mem hi, label_iff.mp hc]
      obtain ⟨j,hj⟩ := card_eq_one.mp hcard
      have ji := (mem_erase.mp (show j ∈ e.erase i by simp [hj])).1
      refine mem_image.mpr ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,?_⟩
      rw [← hj,insert_erase hi]
  have inj : Set.InjOn (fun j => ({i,j} : Finset I)) (M : Set I) := by
    intro a ha b _ eq
    have hne := (mem_erase.mp ha).1
    change ({i,a} : Finset I) = {i,b} at eq
    have same : a ∈ ({i,b} : Finset I) := eq ▸ (by simp : a ∈ ({i,a} : Finset I))
    simpa [hne] using same
  rw [← h,card_image_iff.mpr inj]
  unfold M
  rw [card_erase_of_mem (mem_univ i),card_univ]

lemma live_indices (Y : Finset I) :
    ∑ e ∈ labels I, (e \ Y).card = (Fintype.card I - Y.card)*(Fintype.card I-1) := by
  let U := univ \ Y
  have sum : ∀ e : Finset I, (e \ Y).card = ∑ i ∈ U, if i ∈ e then 1 else 0 := by
    intro e
    have eq : e \ Y = U.filter (fun i => i ∈ e) := by
      ext i
      simp [U,and_comm]
    rw [eq,card_filter]
  simp_rw [sum]
  rw [sum_comm]
  simp_rw [← card_filter, incidence]
  simp [U,card_sdiff_of_subset]

lemma twice_choose (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n:ℝ)*(n-1:ℝ)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n.succ.choose 2 = n + n.choose 2 by simpa using Nat.choose_succ_succ n 1]
    push_cast
    rw [ih]
    ring

noncomputable def quota (s : Scale) (Y e : Finset I) : ℝ :=
  (if e ⊆ Y then 0 else (s.W : ℝ)) - 2*s.D*((e \ Y).card : ℝ)

theorem total_quota (s : Scale) (m : Fintype.card I = s.m) (Y : Finset I) :
    ∑ e ∈ labels I, quota s Y e = score s.m s.W s.D Y.card := by
  have no : ((labels I).filter (fun e => ¬ e ⊆ Y)) =
      labels I \ powersetCard 2 Y := by
    ext e
    simp [mem_powersetCard]
    tauto
  have hh : powersetCard 2 Y ⊆ labels I := powersetCard_mono (subset_univ _)
  have live : ∑ e ∈ labels I, ((e \ Y).card:ℝ) =
      ((s.m:ℝ)-Y.card)*(s.m-1:ℝ) := by
    rw [← Nat.cast_sum, live_indices, m]
    have hy := card_le_univ Y
    have hpos := s.enoughLabels
    rw [Nat.cast_mul, Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    norm_num
  have count : ∑ e ∈ labels I, (if e ⊆ Y then 0 else (s.W:ℝ)) =
      ((s.m:ℝ)*(s.m-1:ℝ)/2 - (Y.card:ℝ)*(Y.card-1:ℝ)/2) * s.W := by
    have B := card_le_card hh
    calc
      _ = ∑ _e ∈ (labels I).filter (fun e => ¬e ⊆ Y), (s.W:ℝ) := by
        rw [sum_filter]
        simp only [ite_not]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul,no,card_sdiff_of_subset hh,Nat.cast_sub B,labels_card,
          card_powersetCard, m,twice_choose,twice_choose]
  unfold quota
  rw [sum_sub_distrib,count,← mul_sum,live]
  unfold score
  ring

end LargeTransversals.Comparison

/-! ## 08  Summation over ordinary blocks -/

/-! ## Local data for each ordinary block

A zero defect at a clean block gives the quota. For a damaged block one
only needs the order of the pieces missed. The summation proves (7).
-/
namespace LargeTransversals.Comparison
open Finset Pairs
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Ledger (s : Scale) (I : Type*) [Fintype I] [DecidableEq I] where
  omitted : Finset I
  used : Finset I → ℕ
  missed : Finset I → ℕ
  affected : Finset (Finset I)
  terminals : ℕ
  terminalOrder : ℕ
  blocks : Fin terminals → Terminal s
  byPieces : terminalOrder = ∑ j, (blocks j).used
  /-- A visited block cannot contain the missed matching pieces. -/
  pieces : ∀ e ∈ labels I, Mass s (used e) (missed e)
  /-- The intact traversal bound when the block follows its tours. -/
  clean : ∀ e ∈ labels I, e ∉ affected → missed e = 0 →
    (used e:ℝ) ≤ quota s omitted e
  /-- Reserve a zero charge for an unvisited block. -/
  unvisited : ∀ e, used e = 0 → missed e = 0

namespace Ledger
variable {s : Scale} (u : Ledger s I)

theorem terminalCap : u.terminalOrder ≤ u.terminals*s.T :=
  u.byPieces.trans_le (Terminal.sum_bound u.blocks)

def ordinary : ℕ := ∑ e ∈ labels I, u.used e
def deficit : ℕ := ∑ e ∈ labels I, u.missed e
def extra : Finset (Finset I) :=
  (powersetCard 2 u.omitted).filter (fun e => 0 < u.used e)

lemma extra_pairs : 2*u.extra.card ≤ u.omitted.card*(u.omitted.card-1) := by
  have h := card_le_card (show u.extra ⊆ powersetCard 2 u.omitted from filter_subset _ _)
  rw [card_powersetCard, Nat.choose_two_right] at h
  omega

lemma allowance (e : Finset I) (he : e ∈ labels I) (h : 0 < u.used e) :
    (s.W:ℝ)-4*s.D ≤ quota s u.omitted e + (if e ∈ u.extra then (s.W:ℝ) else 0) := by
  unfold quota
  by_cases inside : e ⊆ u.omitted
  · have ex : e ∈ u.extra := mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨inside,label_iff.mp he⟩,h⟩
    rw [ite_eq_left ex,ite_eq_left inside,sdiff_eq_empty_iff_subset.mpr inside]
    simp
  · rw [ite_eq_right inside]
    have bound := card_le_card (sdiff_subset (s := e) (t := u.omitted))
    rw [label_iff.mp he] at bound
    have aux : ((e \ u.omitted).card : ℝ) ≤ 2 := by exact_mod_cast bound
    have := mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) s.D)
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) s.W]

lemma quota_nonneg (s : Scale) (Y e : Finset I) (he : e ∈ labels I) :
    0 ≤ quota s Y e := by
  unfold quota
  by_cases sub : e ⊆ Y
  · rw [ite_eq_left sub,sdiff_eq_empty_iff_subset.mpr sub]
    simp
  rw [ite_eq_right sub]
  have bound := card_le_card (sdiff_subset (s := e) (t := Y))
  rw [label_iff.mp he] at bound
  have aux : ((e \ Y).card : ℝ) ≤ 2 := by exact_mod_cast bound
  have q : 4*s.D ≤ s.W := by
    unfold Scale.W
    have := s.many
    exact Nat.mul_le_mul_right _ (by omega)
  have hh : 4*(s.D:ℝ) ≤ s.W := by exact_mod_cast q
  linarith only [hh, mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α:=ℝ) s.D)]

lemma costAt (e : Finset I) (he : e ∈ labels I) :
    (u.used e:ℝ) ≤ quota s u.omitted e +
      (if e ∈ u.extra then (s.W:ℝ) else 0) +
      (if e ∈ u.affected then 10*(s.D:ℝ) else 0) -
      s.W/(200*s.r:ℝ) * (u.missed e:ℝ) := by
  have ex0 : 0 ≤ (if e ∈ u.extra then (s.W:ℝ) else 0) := by split <;> positivity
  have err0 : 0 ≤ (if e ∈ u.affected then 10*(s.D:ℝ) else 0) := by split <;> positivity
  by_cases no : u.used e = 0
  · rw [no, u.unvisited _ no, Nat.cast_zero, mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (quota_nonneg s _ _ he) ex0) err0
  have allow := u.allowance e he (Nat.pos_of_ne_zero no)
  have mass := (u.pieces e he).bound
  by_cases none : u.missed e = 0
  · rw [none, Nat.cast_zero, mul_zero, sub_zero]
    by_cases trouble : e ∈ u.affected
    · rw [ite_eq_left trouble]
      rw [none,Nat.cast_zero,zero_mul] at mass
      linarith only [mass,allow]
    · linarith only [u.clean _ he trouble none,ex0,err0]
  · have one : (1:ℝ) ≤ u.missed e := by
      exact_mod_cast (show 1 ≤ u.missed e by omega)
    have pay := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) s.D)
    linarith only [mass,allow,pay,err0]

lemma aggregate (m : Fintype.card I = s.m) {count : ℕ} (touched : u.affected.card ≤ count) :
    (u.ordinary:ℝ) ≤ score s.m s.W s.D u.omitted.card + s.W*(u.extra.card:ℝ)
      + 10*s.D*(count:ℝ) - s.W*(u.deficit:ℝ)/(200*s.r) := by
  have h := sum_le_sum (s := labels I) u.costAt
  have inc : u.extra ⊆ labels I :=
    (filter_subset _ _).trans (powersetCard_mono (subset_univ _))
  have ha : ((labels I ∩ u.affected).card:ℝ) ≤ count := by
    exact_mod_cast (card_le_card inter_subset_right).trans touched
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      total_quota s m, sum_ite_mem, sum_ite_mem, inter_eq_right.mpr inc, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h
  unfold ordinary deficit
  have extra := mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 10*s.D by positivity)
  rw [div_mul_eq_mul_div] at h
  linarith only [h,extra]

end Ledger
end LargeTransversals.Comparison

/-! ## 08a  Edge-labelled trails and exchange of two partners -/

namespace LargeTransversals.Switching

/-- Each edge has its own identity, even when two pairs of ends agree.
This convention handles loops and parallel edges before the repair. -/
structure Network (E V : Type*) where
  left : E → V
  right : E → V

namespace Network
variable {E V : Type*} {g : Network E V} {u v w : V} {l m : List E}
  {e f : E} {s q : ℕ}

def step (g : Network E V) (e : E) (x y : V) : Prop :=
  (g.left e = x ∧ g.right e = y) ∨ (g.right e = x ∧ g.left e = y)

inductive Run (g : Network E V) : V → V → List E → Prop
  | nil {x} : Run g x x []
  | cons {x y z e l} : g.step e x y → Run g y z l → Run g x z (e::l)

theorem Run.join (p : g.Run u v l) (r : g.Run v w m) : g.Run u w (l++m) := by
  induction p with
  | nil => exact r
  | cons h _ ih => exact .cons h (ih r)

theorem Run.flip (p : g.Run u v l) : g.Run v u l.reverse := by
  induction p with
  | nil => exact .nil
  | @cons x y z a t h _ ih =>
    have back : g.step a y x := by
      rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · exact Or.inr ⟨hy,hx⟩
      · exact Or.inl ⟨hy,hx⟩
    rw [List.reverse_cons]
    exact ih.join (.cons back .nil)

lemma Run.cut (p : g.Run u v (l++e::m)) :
    ∃ x y, g.Run u x l ∧ g.step e x y ∧ g.Run y v m := by
  induction l generalizing u with
  | nil =>
    cases p with
    | cons a tail => exact ⟨_,_,.nil,a,tail⟩
  | cons a l ih =>
    cases p with
    | cons b tail =>
      obtain ⟨x,y,p,c,r⟩ := ih tail
      exact ⟨x,y,.cons b p,c,r⟩

/-- A nonempty closed trail of length at most q through e.
An edge-simple closed trail contains a cycle, so excluding all such
trails is the usual girth condition (also for lengths one and two). -/
def Bad (g : Network E V) (q : ℕ) (e : E) : Prop :=
  ∃ x l, g.Run x x l ∧ l.Nodup ∧ e ∈ l ∧ l.length ≤ q

def Clear (g : Network E V) (q : ℕ) : Prop := ∀ e, ¬ g.Bad q e

lemma Bad.detour (bad : g.Bad q e) :
    ∃ p, g.Run (g.left e) (g.right e) p ∧ p.Nodup ∧ e ∉ p ∧ p.length+1 ≤ q := by
  obtain ⟨x,l,w,nd,mem,short⟩ := bad
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  obtain ⟨u,v,p,h,r⟩ := w.cut
  have nd' := List.nodup_append_comm.mp nd
  rw [List.cons_append,List.nodup_cons] at nd'
  have len : (b++a).length+1 ≤ q := by
    simp only [List.length_append,List.length_cons] at short ⊢
    omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,(r.join p).flip,by simpa only [List.nodup_reverse] using nd'.2,
       by simpa only [List.mem_reverse] using nd'.1,by simpa only [List.length_reverse] using len⟩
  exact ⟨_,r.join p,nd'.2,nd'.1,len⟩

def Far (g : Network E V) (s : ℕ) (e f : E) : Prop :=
  ∀ x y l, (x=g.left e ∨ x=g.right e) → (y=g.left f ∨ y=g.right f) →
    g.Run x y l → s ≤ l.length

lemma Far.symm (h : g.Far s e f) : g.Far s f e := by
  intro x y l a b w
  simpa using h _ _ _ b a w.flip

variable [DecidableEq E]

def change (g : Network E V) (e f : E) : Network E V :=
  ⟨g.left,g.right ∘ Equiv.swap e f⟩

lemma unchanged (w : (g.change e f).Run u v l) (a : e ∉ l) (b : f ∉ l) :
    g.Run u v l := by
  induction w with
  | nil => exact .nil
  | @cons x y z t l step _ ih =>
    rw [List.mem_cons,not_or] at a b
    apply Run.cons _ (ih a.2 b.2)
    simpa only [Network.step,change,Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm a.1) (Ne.symm b.1)] using step

/-- After the exchange no short closed trail uses the first switched edge.
Only the part before the second switched edge needs to be examined. -/
theorem no_new (near : g.Clear (q-1)) (dist : g.Far s e f) (le : q ≤ s) :
    ¬ (g.change e f).Bad q e := by
  intro bad
  obtain ⟨p,run,nd,away,len⟩ := bad.detour
  have walk : (g.change e f).Run (g.left e) (g.right f) p := by
    simpa only [change,Function.comp_apply,Equiv.swap_apply_left] using run
  by_cases h : f ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem h
    obtain ⟨x,y,pre,edge,_⟩ := walk.cut
    have ea : e ∉ a := fun h => away (List.mem_append_left _ h)
    obtain ⟨na,_,dis⟩ := List.nodup_append.mp nd
    have fa : f ∉ a := fun h => dis f h f (by simp) rfl
    have old := unchanged pre ea fa
    have either : g.left f = x ∨ g.right e = x := by
      simpa only [change,Function.comp_apply,Equiv.swap_apply_right] using
        (edge.imp And.left And.left)
    simp only [List.length_append,List.length_cons] at len
    rcases either with eq | eq
    · have := dist _ _ _ (Or.inl rfl) (Or.inl eq.symm) old
      omega
    · rw [← eq] at old
      exact near e ⟨g.right e,e::a,.cons (Or.inr ⟨rfl,rfl⟩) old,
        List.nodup_cons.mpr ⟨ea,na⟩,by simp,by rw [List.length_cons]; omega⟩
  have := dist _ _ _ (Or.inl rfl) (Or.inr rfl) (unchanged walk away h)
  omega

theorem back (near : g.Clear (q-1)) (dist : g.Far s e f) (le : q ≤ s) {a : E}
    (bad : (g.change e f).Bad q a) : g.Bad q a := by
  obtain ⟨x,l,w,nd,mem,len⟩ := bad
  have he : e ∉ l := fun h => no_new near dist le ⟨x,l,w,nd,h,len⟩
  have hf : f ∉ l := by
    have eq : g.change e f = g.change f e := by unfold change; rw [Equiv.swap_comm]
    rw [eq] at w
    exact fun h => no_new near dist.symm le ⟨x,l,w,nd,h,len⟩
  exact ⟨x,l,unchanged w he hf,nd,mem,len⟩

omit [DecidableEq E] in
lemma Clear.mono (a : g.Clear s) (b : q ≤ s) : g.Clear q := by
  rintro e ⟨x,l,w,n,mem,le⟩
  exact a e ⟨x,l,w,n,mem,le.trans b⟩

lemma Clear.change (ok : g.Clear s) (h : g.Far s e f) : (g.change e f).Clear s :=
  fun _ bad => ok _ (back (ok.mono (Nat.sub_le s 1)) h le_rfl bad)

end Network
end LargeTransversals.Switching

/-! ## 08b  Elimination of the shortest closed trails -/

namespace LargeTransversals.Switching
open Finset
open scoped Classical

variable {E V : Type*} [DecidableEq E]

/-- A configuration permutes the positions of the second lists.
Fixed positions are included as singleton lists. Each tuple of
bijections corresponds to a unique permutation preserving the lists. -/
structure Lists (E V : Type*) [DecidableEq E] where
  ends : Network E V
  movable : Finset E
  pool : Finset (Equiv.Perm E)
  nonempty : pool.Nonempty
  group : E → Finset E
  closed : ∀ p ∈ pool, ∀ e ∈ movable, ∀ f ∈ group e,
    (Equiv.swap e f).trans p ∈ pool

namespace Lists
variable (L : Lists E V) {s K : ℕ}

def graph (p : Equiv.Perm E) : Network E V := ⟨L.ends.left, L.ends.right ∘ p⟩

lemma exchanged (p : Equiv.Perm E) (e f : E) :
    L.graph ((Equiv.swap e f).trans p) = (L.graph p).change e f := rfl

/-- The fixed edges have no short closed trail. This condition is
independent of the choice of bijections inside the other lists. -/
def fixedClear (s : ℕ) : Prop :=
  ∀ p ∈ L.pool, ∀ x l, (L.graph p).Run x x l → l.Nodup →
    0 < l.length → l.length ≤ s → ∃ e ∈ L.movable, e ∈ l

noncomputable def forbidden (s : ℕ) (p : Equiv.Perm E) (e : E) :=
  (L.group e).filter (fun f => ¬(L.graph p).Far s e f)

def ballBound (s K : ℕ) : Prop :=
  ∀ p ∈ L.pool, ∀ e ∈ L.movable, (L.forbidden s p e).card ≤ K

noncomputable def faults (q : ℕ) (p : Equiv.Perm E) :=
  L.movable.filter ((L.graph p).Bad q)

/-- Lemma 6.1, first assertion. At stage q minimize the number of
movable edges on closed trails of length q, having already eliminated
all shorter closed trails. -/
theorem exists_clear (fixed : L.fixedClear s) (bounds : L.ballBound s K)
    (long : ∀ e ∈ L.movable, K < (L.group e).card) :
    ∃ p ∈ L.pool, (L.graph p).Clear s := by
  suffices ∀ q ≤ s, ∃ p ∈ L.pool, (L.graph p).Clear q from this s le_rfl
  intro q
  induction q with
  | zero =>
    intro _
    obtain ⟨p,hp⟩ := L.nonempty
    refine ⟨p,hp,?_⟩
    rintro e ⟨x,l,_,_,he,short⟩
    exact (Nat.not_lt.mpr short) (List.length_pos_of_mem he)
  | succ q ih =>
    intro le
    obtain ⟨w,hw,good⟩ := ih (by omega)
    let ok := L.pool.filter (fun p => (L.graph p).Clear q)
    obtain ⟨p,hp,best⟩ := exists_min_image ok (fun p => (L.faults (q+1) p).card)
      ⟨w,mem_filter.mpr ⟨hw,good⟩⟩
    obtain ⟨admitP,clear⟩ := mem_filter.mp hp
    refine ⟨p,admitP,?_⟩
    rintro t ⟨x,l,run,nd,hit,len⟩
    obtain ⟨e,mov,mem⟩ := fixed p admitP x l run nd (List.length_pos_of_mem hit) (len.trans le)
    have candidates := card_le_card_sdiff_add_card (s:=L.group e) (t:=L.forbidden s p e)
    have size := long e mov
    have small := bounds p admitP e mov
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (L.group e \ L.forbidden s p e).card by omega)
    obtain ⟨allowed,away⟩ := mem_sdiff.mp hf
    have far : (L.graph p).Far s e f := by
      by_contra close
      exact away (mem_filter.mpr ⟨allowed,close⟩)
    let p' := (Equiv.swap e f).trans p
    have fewer : L.faults (q+1) p' ⊂ L.faults (q+1) p := by
      constructor
      · intro a ha
        obtain ⟨act,bad⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨act,Network.back clear far le bad⟩
      · intro rev
        have hit' : e ∈ L.faults (q+1) p :=
          mem_filter.mpr ⟨mov,⟨x,l,run,nd,mem,len⟩⟩
        exact Network.no_new clear far le (mem_filter.mp (rev hit')).2
    have next : (L.graph p').Clear q := by
      intro a bad
      exact clear a (Network.back (clear.mono (Nat.sub_le q 1)) far (by omega : q ≤ s) bad)
    exact (not_lt.mpr (best p' (mem_filter.mpr ⟨L.closed p admitP e mov f allowed,next⟩)))
      (card_lt_card fewer)

end Lists
end LargeTransversals.Switching

/-! ## 08c  Conditional counts with fixed partners -/

namespace LargeTransversals.Switching.Lists
open Finset
open scoped Classical

variable {E V : Type*} [DecidableEq E] (L : Lists E V) {s K : ℕ}

noncomputable def conditioned (s : ℕ) (A : Finset E) (target : E → E) :=
  L.pool.filter (fun p => (L.graph p).Clear s ∧ ∀ a ∈ A, p a = target a)

private lemma recover {p p' : Equiv.Perm E} {e f f' y : E}
    (first : p e = y) (second : p' e = y)
    (eq : (Equiv.swap e f).trans p = (Equiv.swap e f').trans p') :
    p = p' ∧ f = f' := by
  have matchF : f = f' := by
    apply ((Equiv.swap e f).trans p).injective
    have left : ((Equiv.swap e f).trans p) f = y := by simp [first]
    rw [left,eq]
    simp [second]
  subst f'
  refine ⟨Equiv.ext ?_,rfl⟩
  intro a
  obtain ⟨x,rfl⟩ := (Equiv.swap e f).surjective a
  exact DFunLike.congr_fun eq x

/-- Lemma 6.1, second assertion, in integer form. Among the admissible
configurations satisfying A, the fraction with p(e)=y is at most
1 / (M − h − K) whenever this denominator is positive. -/
theorem conditional_count (bounds : L.ballBound s K)
    (A : Finset E) (target : E → E) (e y : E)
    (free : e ∉ A) (can : e ∈ L.movable) :
    let all := L.conditioned s A target
    let hit := all.filter (fun p => p e = y)
    hit.card * ((L.group e).card - (L.group e ∩ A).card - K) ≤ all.card := by
  let all := L.conditioned s A target
  let hit := all.filter (fun p => p e = y)
  let blocked := L.group e ∩ A
  let choices := fun p => (L.group e \ blocked) \ L.forbidden s p e
  let steps := hit.sigma choices
  let send : (Σ _ : Equiv.Perm E, E) → Equiv.Perm E :=
    fun z => (Equiv.swap e z.2).trans z.1
  have maps : Set.MapsTo send (↑steps) (↑all) := by
    rintro ⟨p,f⟩ h
    obtain ⟨hp,hf⟩ := mem_sigma.mp h
    obtain ⟨inPool,good,fixed⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hf
    obtain ⟨hf',outside⟩ := mem_sdiff.mp ha
    have far : (L.graph p).Far s e f := by
      by_contra no
      exact hb (mem_filter.mpr ⟨hf',no⟩)
    refine mem_filter.mpr ⟨L.closed p inPool e can f hf',good.change far,?_⟩
    intro a ha
    have ae : a ≠ e := fun eq => free (eq ▸ ha)
    have af : a ≠ f := fun eq => outside (mem_inter.mpr ⟨hf',eq ▸ ha⟩)
    change p ((Equiv.swap e f) a) = target a
    rw [Equiv.swap_apply_of_ne_of_ne ae af]
    exact fixed a ha
  have unique : Set.InjOn send (↑steps) := by
    rintro ⟨p,f⟩ hp ⟨p',f'⟩ hp' eq
    have first : p e = y := (mem_filter.mp (mem_sigma.mp hp).1).2
    have second : p' e = y := (mem_filter.mp (mem_sigma.mp hp').1).2
    obtain ⟨rfl,rfl⟩ := recover (f:=f) (f':=f') first second eq
    rfl
  apply le_trans _ (card_le_card_of_injOn send maps unique)
  change hit.card * ((L.group e).card - blocked.card - K) ≤ (hit.sigma choices).card
  rw [card_sigma,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have inPool := (mem_filter.mp (mem_filter.mp hp).1).1
  have small := bounds p inPool e can
  have excluded := card_le_card_sdiff_add_card (s:=L.group e) (t:=blocked)
  have sub := card_le_card_sdiff_add_card (s:=L.group e \ blocked) (t:=L.forbidden s p e)
  unfold choices
  omega

end LargeTransversals.Switching.Lists

/-! ## 09  Paths and cycles of a SimpleGraph -/

/-! ## Graph interpretation

A route records the sets of vertices and edges of an actual simple walk.
A path and a cycle are ranked separately by their vertex counts.
-/

namespace LargeTransversals
open Finset SimpleGraph

variable {V I A : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    [DecidableEq A]

structure Route (V : Type*) where
  verts : Finset V
  links : Finset (Sym2 V)

namespace Route
variable {G : SimpleGraph V} {x y : V}

def read (P : G.Walk x y) : Route V :=
  ⟨P.support.toFinset,P.edges.toFinset⟩

def Path (G : SimpleGraph V) (Q : Route V) : Prop :=
  ∃ (x y : V) (P : G.Walk x y), P.IsPath ∧ read P = Q

def Cycle (G : SimpleGraph V) (Q : Route V) : Prop :=
  ∃ (x : V) (P : G.Walk x x), P.IsCycle ∧ read P = Q

def order (Q : Route V) : ℕ := Q.verts.card

def Best (F : Route V → Prop) (Q : Route V) : Prop :=
  F Q ∧ ∀ R, F R → R.order ≤ Q.order

/-- A family of finite supports on the chosen ground set. -/
def family (observe : Route V → Finset A) (F : Route V → Prop) : Set (Finset A) :=
  {T | ∃ Q, Best F Q ∧ T = observe Q}

def mixed (Q : Route V) : Finset (V ⊕ Sym2 V) :=
  Q.verts.image Sum.inl ∪ Q.links.image Sum.inr

theorem incident {Q : Route V} (h : Path G Q ∨ Cycle G Q)
    {e : Sym2 V} {v : V} (he : e ∈ Q.links) (hv : v ∈ e) : v ∈ Q.verts := by
  rcases h with ⟨x,y,P,_,rfl⟩ | ⟨x,P,_,rfl⟩ <;>
    exact List.mem_toFinset.mpr (P.mem_support_of_mem_edges (List.mem_toFinset.mp he) hv)

theorem monotone_path {G' : SimpleGraph V} (h : G' ≤ G) {Q : Route V}
    (p : Path G' Q) : Path G Q := by
  obtain ⟨a,b,P,ps,rfl⟩ := p
  exact ⟨a,b,P.mapLe h,ps.mapLe h, by simp [read]⟩

theorem monotone_cycle {G' : SimpleGraph V} (h : G' ≤ G) {Q : Route V}
    (p : Cycle G' Q) : Cycle G Q := by
  obtain ⟨a,P,ps,rfl⟩ := p
  exact ⟨a,P.mapLe h,ps.mapLe h, by simp [read]⟩

/-- A route can be transferred without changing either of its supports. -/
theorem restrictCycle {H : SimpleGraph V} {Q : Route V} (p : Cycle G Q)
    (present : ∀ f ∈ Q.links, f ∈ H.edgeSet) : Cycle H Q := by
  obtain ⟨a,w,hw,rfl⟩ := p
  have h : ∀ f ∈ w.edges, f ∈ H.edgeSet := fun f hf =>
    present f (List.mem_toFinset.mpr hf)
  exact ⟨a,w.transfer H h, hw.transfer h, by simp [read]⟩

theorem edges_of_path {Q : Route V} (h : Path G Q) :
    ∀ f ∈ Q.links, f ∈ G.edgeSet := by
  obtain ⟨a,b,w,_,rfl⟩ := h
  exact fun _ hf => w.edges_subset_edgeSet (List.mem_toFinset.mp hf)

end Route

/-- One pair of indices per vertex. The two ends of the designated edge
have the same label. No extremality statement is assumed here. -/
structure Labelling (V I : Type*) [Fintype I] [DecidableEq I] where
  lab : V → Finset I
  mark : Finset I → Sym2 V
  originals : Finset I → Finset V
  seams : Finset (Sym2 V)
  twenty : ∀ e ∈ Pairs.labels I, (originals e).card = 20
  labelled : ∀ e ∈ Pairs.labels I, ∀ v ∈ originals e, lab v = e
  pair : ∀ v, (lab v).card = 2
  same : ∀ e ∈ Pairs.labels I, ∀ v ∈ mark e, lab v = e

namespace Labelling
open Route Pairs
variable (L : Labelling V I) {G G' : SimpleGraph V}

/-- All vertices and edges can be tested on the common ground set. -/
noncomputable def first (e : Sym2 V) : V := e.out.1

noncomputable def objectLabel : V ⊕ Sym2 V → Finset I :=
  Sum.elim L.lab (fun e => L.lab (first e))

/-- An observation of a route should detect its marks. A used object
must have a vertex of the same label in the route. -/
structure Observation (A : Type*) where
  observe : Route V → Finset A
  tag : A → Finset I
  chosen : Finset I → A
  pair : ∀ a, (tag a).card = 2
  right : ∀ e ∈ labels I, tag (chosen e) = e
  witness : ∀ {Q : Route V} {G : SimpleGraph V}, Path G Q ∨ Cycle G Q →
    ∀ a ∈ observe Q, ∃ v ∈ Q.verts, tag a = L.lab v
  detects : ∀ {Q : Route V} {G : SimpleGraph V}, Path G Q ∨ Cycle G Q →
    ∀ e, L.mark e ∈ Q.links → chosen e ∈ observe Q

noncomputable def onVertices : L.Observation V where
  observe := Route.verts
  tag := L.lab
  chosen e := first (L.mark e)
  pair := L.pair
  right e he := L.same e he _ (Sym2.out_fst_mem _)
  witness _ v hv := ⟨v,hv,rfl⟩
  detects h _ he := incident h he (Sym2.out_fst_mem _)

noncomputable def onEdges : L.Observation (Sym2 V) where
  observe := Route.links
  tag e := L.lab (first e)
  chosen := L.mark
  pair e := L.pair (first e)
  right e he := L.same e he _ (Sym2.out_fst_mem _)
  witness h e he := ⟨first e,incident h he (Sym2.out_fst_mem _),rfl⟩
  detects _ _ he := he

noncomputable def onBoth : L.Observation (V ⊕ Sym2 V) where
  observe := mixed
  tag := L.objectLabel
  chosen e := Sum.inr (L.mark e)
  pair a := by cases a <;> exact L.pair _
  right e he := L.same e he _ (Sym2.out_fst_mem _)
  witness h a ha := by
    rcases mem_union.mp ha with hm | hm
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
      exact ⟨v,hv,rfl⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      exact ⟨_,incident h he (Sym2.out_fst_mem _),rfl⟩
  detects _ _ he := mem_union_right _ (mem_image_of_mem _ he)

def outside (X : Finset I) (Q : Route V) : Prop :=
  ∀ v ∈ Q.verts, ¬ L.lab v ⊆ X

def marked (X : Finset I) (Q : Route V) : Prop :=
  ∀ e ∈ labels I, ¬e ⊆ X → L.mark e ∈ Q.links

/-- Every one of the twenty original vertices of a block is tested. -/
def trace (X : Finset I) (Q : Route V) : Prop :=
  ∀ e ∈ labels I, ∀ v ∈ L.originals e, v ∈ Q.verts ↔ ¬ e ⊆ X

/-- Optimality with an explicit maximum value, for one type of route.
For a cycle the target is the quadratic peak. For a path add two terminals. -/
structure Profile (k : ℕ) (F : Route V → Prop) (value : ℝ) : Prop where
  attains : ∀ X : Finset I, X.card = 2*k → ∃ Q, F Q ∧
    (Q.order:ℝ) = value ∧ L.outside X Q
  rigid : ∀ Q, F Q → value ≤ Q.order → (Q.order:ℝ) = value ∧
    ∃ X : Finset I, X.card = 2*k ∧ L.marked X Q ∧ L.trace X Q

variable {L} {k : ℕ} {F F' : Route V → Prop} {value : ℝ}

omit [DecidableEq V] in
/-- Thinning needs only the retention of the witnesses at the same value. -/
theorem Profile.thin (h : L.Profile k F value)
    (sub : ∀ Q, F' Q → F Q)
    (keep : ∀ X : Finset I, X.card = 2*k → ∃ Q, F' Q ∧
       (Q.order:ℝ) = value ∧ L.outside X Q) :
    L.Profile k F' value :=
  ⟨keep,fun Q hQ => h.rigid Q (sub Q hQ)⟩

omit [DecidableEq A] in
theorem Profile.traces (h : L.Profile k F value)
    (existsX : 2*k ≤ Fintype.card I)
    (valid : ∀ Q, F Q → Path G Q ∨ Cycle G Q)
    (o : L.Observation A) :
    Avoids k o.tag (family o.observe F) ∧ Forces k o.chosen (family o.observe F) := by
  have best : ∀ Q, F Q → (Q.order:ℝ) = value → Best F Q := by
    intro Q hQ he
    refine ⟨hQ,fun P hP => ?_⟩
    by_contra! bad
    have gt : value < P.order := he ▸ (show (Q.order:ℝ) < P.order by exact_mod_cast bad)
    exact gt.ne' (h.rigid P hP gt.le).1
  constructor
  · intro X size
    obtain ⟨Q,hQ,he,hout⟩ := h.attains X size
    refine ⟨o.observe Q, ⟨Q,best Q hQ he,rfl⟩,?_⟩
    intro a ha
    obtain ⟨v,hv,hv'⟩ := o.witness (valid Q hQ) a ha
    rw [hv']
    exact hout v hv
  · rintro T ⟨Q,hQ,rfl⟩
    obtain ⟨Y,_,_,hy⟩ := exists_subsuperset_card_eq (empty_subset univ)
      (by simp : (∅ : Finset I).card ≤ 2*k) (by simpa using existsX)
    obtain ⟨R,hr,eq,_⟩ := h.attains Y hy
    have le : value ≤ Q.order := by
      rw [← eq]
      exact_mod_cast (hQ.2 R hr)
    obtain ⟨_,X,size,marks,_⟩ := h.rigid Q hQ.1 le
    exact ⟨X,size,fun e he out => o.detects (valid Q hQ.1) e (marks e he out)⟩

end Labelling
end LargeTransversals

/-! ## 10  Extremal orders and transfer to all three ground sets -/

namespace LargeTransversals

open Finset SimpleGraph Comparison Route Pairs

variable {I V A : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    {s : Scale} {G G' : SimpleGraph V} {L : Labelling V I}

/-! ## From the local block calculation to the two maxima

A Report is evidence for the estimates before the proof of maximality.
It contains no transversal and does not prescribe how many tours are omitted.
-/
structure Report (s : Scale) (I : Type*) [Fintype I] [DecidableEq I] where
  rows : Ledger s I
  orderI : Fintype.card I = s.m
  cut : Cuts s.len
  affectedCount : ℕ
  affectedBound : rows.affected.card ≤ affectedCount
  nonTour : ℕ
  attachments : ℕ
  changes : I → ℕ
  partials : I → ℕ
  count : cut.edges = nonTour + attachments + ∑ i, changes i
  external : nonTour ≤ 2*rows.deficit + 2
  terminal : attachments ≤ nonTour + 2
  partialCount : ∑ i, partials i ≤ 2*(rows.deficit+2+attachments)
  tours : ∀ i, Tours.Change (Fin (s.m-1)) (changes i) (partials i)

def Report.account (a : Report s I) : Account s where
  y := a.rows.omitted.card
  b := a.rows.extra.card
  z := a.rows.deficit
  t := a.cut.edges
  vertices := a.affectedCount
  core := a.rows.ordinary
  tips := a.rows.terminalOrder
  visited := a.rows.terminals
  changes := defects a.changes a.partials a.count a.external a.terminal
    a.partialCount (fun i => (a.tours i).bound)
  pairs := a.rows.extra_pairs
  localBound := a.rows.aggregate a.orderI a.affectedBound
  terminalCap := a.rows.terminalCap

/-- Witnesses, one of each type, for each forbidden set.
No comparison with any other route is required. -/
structure Candidates (s : Scale) (G : SimpleGraph V) (L : Labelling V I) : Prop where
  cycle : ∀ X : Finset I, X.card = 2*s.k → ∃ Q, Cycle G Q ∧
    (Q.order:ℝ) = s.peak ∧ L.outside X Q
  path : ∀ X : Finset I, X.card = 2*s.k → ∃ Q, Path G Q ∧
    (Q.order:ℝ) = s.peak + 2*s.T ∧ L.outside X Q

/-- A cycle with one seam removed and two terminal sets appended.
Only the individual upper bounds are inputs. The equality of both
bounds will follow by comparison with a candidate path. -/
structure Opening (s : Scale) (L : Labelling V I) (R Q : Route V) where
  joint : Sym2 V
  allowed : joint ∈ L.seams
  used : joint ∈ R.links
  removed : joint ∉ Q.links
  retained : ∀ f ∈ R.links, f ≠ joint → f ∈ Q.links
  distinct : ∀ e ∈ labels I, L.mark e ≠ joint
  left : Finset V
  right : Finset V
  apart : Disjoint left right
  fresh : Disjoint R.verts (left ∪ right)
  split : Q.verts = R.verts ∪ (left ∪ right)
  terminal : ∀ e ∈ labels I, Disjoint (L.originals e) (left ∪ right)
  firstBound : left.card ≤ s.T
  lastBound : right.card ≤ s.T

namespace Opening
variable {Q R : Route V} (o : Opening s L R Q)

lemma order_split : Q.order = R.order + (o.left.card+o.right.card) := by
  rw [Route.order, o.split,card_union_of_disjoint o.fresh,card_union_of_disjoint o.apart]
  rfl

lemma full (tall : s.peak + 2*s.T ≤ (Q.order:ℝ)) (optimal : (R.order:ℝ) = s.peak) :
    o.left.card = s.T ∧ o.right.card = s.T ∧ (Q.order:ℝ) = s.peak + 2*s.T := by
  have sum := o.order_split
  have small := o.firstBound
  have other := o.lastBound
  have lb : R.order + 2*s.T ≤ Q.order := by
    rw [← optimal] at tall
    exact_mod_cast tall
  refine ⟨by omega, by omega, ?_⟩
  have eq : Q.order = R.order + 2*s.T := by omega
  rw [eq, ← optimal]
  push_cast
  rfl

include o in
lemma traces {X : Finset I} (marks : L.marked X R) (orig : L.trace X R) :
    L.marked X Q ∧ L.trace X Q := by
  refine ⟨fun e he out => o.retained _ (marks e he out) (o.distinct e he), ?_⟩
  intro e he v hv
  have apart := disjoint_left.mp (o.terminal e he) hv
  simp only [o.split,mem_union,apart,or_false,orig e he v hv]

include o in
lemma close_in (keep : ∀ f ∈ L.seams, f ∈ G'.edgeSet)
    (path : Path G' Q) (cycle : Cycle G R) : Cycle G' R := by
  apply restrictCycle cycle
  intro f hf
  by_cases eq : f = o.joint
  · exact eq ▸ keep _ o.allowed
  exact edges_of_path path _ (o.retained f hf eq)

end Opening

/-- The remaining graph-theoretic inputs from the construction.
The cycle test uses the marked edge only in the absence of all defects.
The path test for two terminals allows either loss of one large piece
or closure of the ordinary portion to some cycle. -/
structure BlockData (s : Scale) (G : SimpleGraph V) (L : Labelling V I) : Prop where
  orderI : Fintype.card I = s.m
  candidates : Candidates s G L
  cycles : ∀ Q, Cycle G Q → s.peak ≤ Q.order →
    ∃ a : Report s I, a.cut.oddPath = false ∧
      a.account.total = Q.order ∧ Nonempty (a.account.LocalCover a.cut.count) ∧
      (a.cut.edges = 0 → a.rows.deficit = 0 → L.marked a.rows.omitted Q ∧
        L.trace a.rows.omitted Q)
  paths : ∀ Q, Path G Q → s.peak + 2*s.T ≤ (Q.order:ℝ) →
    ∃ a : Report s I, a.cut.oddPath = true ∧
      a.account.total = Q.order ∧ Nonempty (a.account.LocalCover a.cut.count) ∧
      (a.cut.edges < s.len → a.rows.terminals = 2 →
        (∀ j, 10*s.r+1 ≤ (a.rows.blocks j).large) →
        ∃ R, Cycle G R ∧ Nonempty (Opening s L R Q))

/-- First settle the closed routes, without using the path case. -/
theorem BlockData.cycleProfile (data : BlockData s G L) :
    L.Profile s.k (Cycle G) s.peak := by
  refine ⟨data.candidates.cycle, ?_⟩
  intro Q hQ comp
  obtain ⟨a,mode,eq,⟨cov⟩,good⟩ := data.cycles Q hQ comp
  rw [← eq] at comp ⊢
  obtain ⟨short,cover⟩ := a.account.reduce a.cut rfl cov comp
  simp only [mode,Bool.false_eq_true,↓reduceIte] at cover
  obtain ⟨maximal,omitted,noLoss⟩ := a.account.cycleEquality comp cover
  exact ⟨maximal, a.rows.omitted, omitted, good (a.cut.no_changes short mode) noLoss⟩

/-- Every competing path closes to a cycle attaining the peak.
The conclusion also computes both terminal orders separately. -/
theorem BlockData.close (data : BlockData s G L) {Q : Route V}
    (hQ : Path G Q) (comp : s.peak + 2*s.T ≤ (Q.order:ℝ)) :
    ∃ R, Cycle G R ∧ (R.order:ℝ) = s.peak ∧
      ∃ o : Opening s L R Q, o.left.card = s.T ∧ o.right.card = s.T ∧
        (Q.order:ℝ) = s.peak + 2*s.T := by
  have compete : s.peak ≤ (Q.order:ℝ) :=
    le_trans (le_add_of_nonneg_right (by positivity)) comp
  obtain ⟨a,mode,eq,⟨cov⟩,close⟩ := data.paths Q hQ comp
  have test := comp
  rw [← eq] at test compete
  obtain ⟨short,cover⟩ := a.account.reduce a.cut rfl cov compete
  simp only [mode,↓reduceIte] at cover
  obtain ⟨two,full⟩ := a.account.pathTerminals test cover
  have all := Terminal.all_large a.rows.blocks two (by
    rw [← a.rows.byPieces]
    exact full)
  obtain ⟨R,hR,⟨o⟩⟩ := close short two all
  have bound : Q.order ≤ R.order + 2*s.T := by
    have := o.order_split
    have := o.firstBound
    have := o.lastBound
    omega
  have big : s.peak ≤ (R.order:ℝ) := by
    have cast : (Q.order:ℝ) ≤ R.order + 2*s.T := by exact_mod_cast bound
    linarith only [comp,cast]
  have peak := (data.cycleProfile.rigid R hR big).1
  exact ⟨R,hR,peak,o,o.full comp peak⟩

theorem BlockData.profiles (data : BlockData s G L) :
    L.Profile s.k (Cycle G) s.peak ∧
    L.Profile s.k (Path G) (s.peak + 2*s.T) := by
  refine ⟨data.cycleProfile, data.candidates.path, ?_⟩
  intro Q hQ comp
  obtain ⟨R,hR,peak,o,_,_,eq⟩ := data.close hQ comp
  obtain ⟨_,X,hx,marks,orig⟩ := data.cycleProfile.rigid R hR peak.ge
  exact ⟨eq,X,hx,o.traces marks orig⟩

/-- Any spanning subgraph retaining all required witnesses preserves both maxima. -/
theorem BlockData.thinProfiles (data : BlockData s G L) (sub : G' ≤ G)
    (keep : Candidates s G' L) :
    L.Profile s.k (Cycle G') s.peak ∧
    L.Profile s.k (Path G') (s.peak + 2*s.T) :=
  ⟨data.profiles.1.thin (fun _ => monotone_cycle sub) keep.cycle,
   data.profiles.2.thin (fun _ => monotone_path sub) keep.path⟩

/-! ## Simultaneous transversals

For edge observations we use the ambient type Sym2 V. An edge outside
the graph belongs to no route, so it can be removed from a hitting set.
-/
structure Conclusion (s : Scale) (F P : Set (Finset A))
    [Fintype A] [DecidableEq A] : Prop where
  common : ∃ S, Minimum 1 (s.k+1) F S ∧ Minimum 1 (s.k+1) P S ∧
      Minimum 1 (s.k+1) (F ∪ P) S
  multiple : ∀ j, 1 ≤ j → 2*(s.k+j) ≤ s.m →
      ∃ S, Minimum j (s.k+j) F S ∧ Minimum j (s.k+j) P S ∧ Minimum j (s.k+j) (F ∪ P) S
  fractional : ExactFractional F (fraction s.m s.k) ∧
      ExactFractional P (fraction s.m s.k) ∧ ExactFractional (F ∪ P) (fraction s.m s.k)

theorem observe [Fintype A] [DecidableEq A] (m : Fintype.card I = s.m)
    (o : L.Observation A) (cy : L.Profile s.k (Cycle G) s.peak)
    (pa : L.Profile s.k (Path G) (s.peak + 2*s.T)) :
    Conclusion s (family o.observe (Path G)) (family o.observe (Cycle G)) := by
  have sz := s.enoughLabels
  have h : 2*s.k < Fintype.card I := by omega
  obtain ⟨avoC,hitC⟩ := cy.traces h.le (fun _ h => Or.inr h) o
  obtain ⟨avoP,hitP⟩ := pa.traces h.le (fun _ h => Or.inl h) o
  have pairs := fun a => (o.pair a).le
  constructor
  · exact common (by decide) (by omega) pairs o.right avoP hitP avoC hitC
  · intro j hj hh
    exact common hj (by omega) pairs o.right avoP hitP avoC hitC
  · have both : Forces s.k o.chosen
        (family o.observe (Path G) ∪ family o.observe (Cycle G)) :=
      fun Q hQ => hQ.elim (hitP Q) (hitC Q)
    have avoidsBoth : Avoids s.k o.tag
        (family o.observe (Path G) ∪ family o.observe (Cycle G)) := by
      intro X hx
      obtain ⟨Q,hQ,w⟩ := avoC X hx
      exact ⟨Q,Or.inr hQ,w⟩
    rw [← m]
    exact ⟨fractional s.kpos h o.pair o.right avoP hitP,
      fractional s.kpos h o.pair o.right avoC hitC,
      fractional s.kpos h o.pair o.right avoidsBoth both⟩

variable [Fintype V]

def AllThree (s : Scale) (G : SimpleGraph V) : Prop :=
    Conclusion s (family Route.verts (Path G)) (family Route.verts (Cycle G)) ∧
    Conclusion s (family Route.links (Path G)) (family Route.links (Cycle G)) ∧
    Conclusion s (family mixed (Path G)) (family mixed (Cycle G))

/-- The graph construction is an input here, with an explicit type.
For the dense case set G' = G and use data.candidates. -/
theorem fromBlockData (data : BlockData s G L) (sub : G' ≤ G)
    (keep : Candidates s G' L) : AllThree s G' := by
  obtain ⟨cy,pa⟩ := data.thinProfiles sub keep
  exact ⟨observe data.orderI L.onVertices cy pa,
    observe data.orderI L.onEdges cy pa, observe data.orderI L.onBoth cy pa⟩

theorem dense (data : BlockData s G L) : AllThree s G :=
  fromBlockData data le_rfl data.candidates

end LargeTransversals

/-! ## 10a  Original vertices and equality at both terminals -/

namespace LargeTransversals
open Finset SimpleGraph Comparison Route

variable {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    {s : Scale} {G G' : SimpleGraph V} {L : Labelling V I}

namespace Labelling.Profile
variable {k : ℕ} {F : Route V → Prop} {value : ℝ}

omit [DecidableEq V] in
lemma best_iff (h : L.Profile k F value) (size : 2*k ≤ Fintype.card I)
    {Q : Route V} (q : F Q) : Best F Q ↔ (Q.order:ℝ) = value := by
  constructor
  · intro best
    obtain ⟨Y,_,_,hy⟩ := exists_subsuperset_card_eq (empty_subset univ)
      (by simp : (∅ : Finset I).card ≤ 2*k) (by simpa using size)
    obtain ⟨R,hr,eq,_⟩ := h.attains Y hy
    exact (h.rigid Q q (eq ▸ (show (R.order:ℝ) ≤ Q.order by exact_mod_cast best.2 R hr))).1
  · intro eq
    refine ⟨q,fun R r => ?_⟩
    by_contra! greater
    have gt : value < R.order := eq ▸ (show (Q.order:ℝ) < R.order by exact_mod_cast greater)
    exact gt.ne' (h.rigid R r gt.le).1

end Labelling.Profile

/-- Proposition 5.1, at the level of supports. Both extremal families
have the same exact traces on the twenty original vertices per pair.
Closing a longest path gives an actual longest cycle in the chosen graph. -/
structure Extremal (s : Scale) (G : SimpleGraph V) (L : Labelling V I) : Prop where
  cycles : L.Profile s.k (Cycle G) s.peak
  paths : L.Profile s.k (Path G) (s.peak + 2*s.T)
  opens : ∀ Q, Best (Path G) Q → ∃ R, Best (Cycle G) R ∧
    ∃ o : Opening s L R Q, o.left.card = s.T ∧ o.right.card = s.T

theorem BlockData.extremal (data : BlockData s G L) (sub : G' ≤ G)
    (keep : Candidates s G' L) (seams : ∀ f ∈ L.seams, f ∈ G'.edgeSet) :
    Extremal s G' L := by
  obtain ⟨cy,pa⟩ := data.thinProfiles sub keep
  have enough : 2*s.k ≤ Fintype.card I := by
    rw [data.orderI]
    have := s.enoughLabels
    omega
  refine ⟨cy,pa,?_⟩
  intro Q best
  have eq := (pa.best_iff enough best.1).mp best
  obtain ⟨R,hR,peak,o,left,right,_⟩ := data.close (monotone_path sub best.1) eq.ge
  have cycle := o.close_in seams best.1 hR
  exact ⟨R,(cy.best_iff enough cycle).mpr peak,o,left,right⟩

end LargeTransversals

/-! ## 11  Prescribed vertex connectivity from disjoint layers -/

/-! ## Connectivity after deletion

The r edge sets between ordinary blocks use disjoint sets of ports. Each
terminal has r vertex-disjoint links to the ordinary blocks. The argument
uses connectivity within surviving blocks but no assumptions on a competing
path or cycle.
-/
namespace LargeTransversals.Connectivity

open SimpleGraph Finset
variable {V B T : Type*} [DecidableEq V] {r : ℕ} {G : SimpleGraph V}

/-- The graph induced on the vertices surviving a deletion. -/
abbrev rest (G : SimpleGraph V) (S : Finset V) :=
  G.induce {v | v ∉ S}

def Exactly (G : SimpleGraph V) (r : ℕ) : Prop :=
  (∀ S : Finset V, S.card < r → (rest G S).Connected) ∧
  ∃ S : Finset V, S.card = r ∧ ¬ (rest G S).Preconnected

lemma untouched (S : Finset V) (small : S.card < r)
    (U : Fin r → Finset V) (dis : (Set.univ : Set (Fin r)).PairwiseDisjoint U) :
    ∃ i, ∀ v ∈ U i, v ∉ S := by
  classical
  by_contra! h
  choose x hx hs using h
  have inj : Function.Injective x := by
    intro i j eq
    by_contra different
    have hdis := dis (Set.mem_univ i) (Set.mem_univ j) different
    exact disjoint_left.mp hdis (hx i) (eq ▸ hx j)
  have hcard := card_le_card (show univ.image x ⊆ S by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hs i)
  rw [card_image_of_injective _ inj, card_univ,Fintype.card_fin] at hcard
  omega

omit [DecidableEq V] in
/-- Any relation closed under concatenation of edges holds along a walk. -/
lemma along {A : Type*} {H : SimpleGraph A} (u : A → V)
    (step : ∀ a b, H.Adj a b → G.Reachable (u a) (u b))
    {a b : A} (walk : H.Reachable a b) : G.Reachable (u a) (u b) := by
  obtain ⟨w⟩ := walk
  induction w with
  | nil => exact Reachable.refl _
  | cons e _ ih => exact (step _ _ e).trans ih

/-- A local decomposition. B indexes ordinary blocks and T indexes terminals. -/
structure Structure (G : SimpleGraph V) (r : ℕ) (B T : Type*) where
  owner : V → B ⊕ T
  large : ∀ (a : B ⊕ T) (S : Finset V), S.card ≤ r →
    ∃ x : {v // v ∉ S}, owner x.val = a
  block : ∀ (S : Finset V), S.card < r → ∀ x y : {v // v ∉ S},
    owner x.val = owner y.val → (rest G S).Reachable x y
  layers : Fin r → SimpleGraph B
  connected : ∀ i, (layers i).Preconnected
  ports : Fin r → Finset V
  independent : (Set.univ : Set (Fin r)).PairwiseDisjoint ports
  lift : ∀ i a b, (layers i).Adj a b →
    ∃ v ∈ ports i, ∃ w ∈ ports i, G.Adj v w ∧
        owner v = .inl a ∧ owner w = .inl b
  attachment : T → Fin r → Finset V
  separate : ∀ t, (Set.univ : Set (Fin r)).PairwiseDisjoint (attachment t)
  leave : ∀ t i, ∃ v ∈ attachment t i, ∃ w ∈ attachment t i,
    G.Adj v w ∧ owner v = .inr t ∧ ∃ b, owner w = .inl b
  boundary : ∀ t, ∃ S : Finset V, S.card = r ∧
    ∀ v w, owner v = .inr t → owner w ≠ .inr t → G.Adj v w → w ∈ S

theorem lower [Nonempty B] (data : Structure G r B T)
    (S : Finset V) (small : S.card < r) : (rest G S).Connected := by
  choose u hu using (fun b : B => data.large (.inl b) S small.le)
  obtain ⟨i,h⟩ := untouched S small data.ports data.independent
  have lift : ∀ a b, (data.layers i).Adj a b → (rest G S).Reachable (u a) (u b) := by
    intro a b e
    obtain ⟨v,hv,w,hw,adj,va,wb⟩ := data.lift _ _ _ e
    let x : {v // v ∉ S} := ⟨v,h _ hv⟩
    let y : {v // v ∉ S} := ⟨w,h _ hw⟩
    have step : (rest G S).Adj x y := adj
    exact (data.block S small (u a) x ((hu a).trans va.symm)).trans
      (step.reachable.trans (data.block S small y (u b) (wb.trans (hu b).symm)))
  have paired : ∀ a b, (rest G S).Reachable (u a) (u b) :=
    fun a b => along u lift (data.connected i a b)
  have entry : ∀ x : {v // v ∉ S}, ∃ b, (rest G S).Reachable x (u b) := by
    intro x
    cases hx : data.owner x.val with
    | inl b => exact ⟨b,data.block S small x (u b) (hx.trans (hu b).symm)⟩
    | inr t =>
      obtain ⟨j,hj⟩ := untouched S small _ (data.separate t)
      obtain ⟨v,hv,w,hw,adj,vt,b,wb⟩ := data.leave t j
      let y : {v // v ∉ S} := ⟨v,hj _ hv⟩
      let z : {v // v ∉ S} := ⟨w,hj _ hw⟩
      have step : (rest G S).Adj y z := adj
      exact ⟨b,(data.block S small x y (hx.trans vt.symm)).trans
        (step.reachable.trans (data.block S small z (u b) (wb.trans (hu b).symm)))⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  refine @SimpleGraph.Connected.mk _ (rest G S) ?_ ⟨u b⟩
  intro x y
  obtain ⟨a,ha⟩ := entry x
  obtain ⟨b,hb⟩ := entry y
  exact ha.trans ((paired a b).trans hb.symm)

theorem equality [Nonempty B] [Nonempty T] (data : Structure G r B T) :
    Exactly G r := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨S,size,cut⟩ := data.boundary t
  obtain ⟨x,hx⟩ := data.large (.inr t) S size.le
  obtain ⟨y,hy⟩ := data.large (.inl b) S size.le
  have stuck : ∀ {a b : {v // v ∉ S}}, (rest G S).Walk a b →
      data.owner a.val = .inr t → data.owner b.val = .inr t := by
    intro a b w
    induction w with
    | nil => exact fun h => h
    | @cons u v _ e _ ih =>
      intro here
      apply ih
      by_contra bad
      exact v.property (cut u.val v.val here bad e)
  refine ⟨lower data,S,size,?_⟩
  intro pre
  obtain ⟨walk⟩ := pre x y
  have contra := (stuck walk hx).symm.trans hy
  cases contra

end LargeTransversals.Connectivity

/-! ## 12  Girth, ball growth and list sizes -/

namespace LargeTransversals.Girth
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

/-- We use a two-coloring, so the definition does not depend on choosing a
coloring of any subgraph separately. -/
def TwoColors (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ x y, G.Adj x y → c x ≠ c y

theorem parity {c : V → Bool} (color : TwoColors G c) {x y : V} (p : G.Walk x y) :
    p.length % 2 = 0 ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons a b z step rest ih =>
    have h := color a b step
    rw [Walk.length_cons]
    cases ha : c a <;> cases hb : c b <;> cases hz : c z <;>
      simp [ha,hb,hz] at ih h ⊢ <;> omega

def AtLeast (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ x (w : G.Walk x x), w.IsCycle → h ≤ w.length

/-- Either the cycle is controlled by the local matching construction,
or a passage of length a can be closed by at most three temporary edges
while the complementary arc has at least two edges. -/
def LocalOrPassage (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∀ x (w : G.Walk x x), w.IsCycle →
    h-2 < w.length ∨ ∃ a b, w.length = a+b ∧ h ≤ a+3 ∧ 2 ≤ b

theorem assemble {c : V → Bool} {h : ℕ} (color : TwoColors G c)
    (even : h % 2 = 0) (arcs : LocalOrPassage G h) : AtLeast G h := by
  intro x w hw
  have ev := (parity color w).2 rfl
  rcases arcs x w hw with upper | ⟨a,b,len,lo,more⟩ <;> omega

/-- Maximum size of one distance layer. The extra 100q² is paid
independently at each step, an overestimate allowed by the argument. -/
theorem layer_bound (q : ℕ) (hq : 2 ≤ q) (a : ℕ → ℕ)
    (a₂ : a 2 ≤ 400*q^2)
    (rec : ∀ n, a (n+1) ≤ q*a n + 100*q^2) :
    ∀ n, 2 ≤ n → a n + 100*q^2 ≤ 500*q^n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => omega
  | succ n _ ih =>
    have step := rec n
    have lift := Nat.mul_le_mul_left q ih
    have slack := Nat.mul_le_mul_right (100*q^2) hq
    rw [pow_succ q n]
    linarith only [lift,slack,step]

theorem ball_bound (q : ℕ) (hq : 2 ≤ q) (a : ℕ → ℕ)
    (a₀ : a 0 = 1) (a₁ : a 1 ≤ 20*q) (a₂ : a 2 ≤ 400*q^2)
    (rec : ∀ n, a (n+1) ≤ q*a n + 100*q^2) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), a j ≤ 2000*q^n := by
  have point : ∀ j, 1 ≤ j → a j ≤ 500*q^j := by
    intro j hj
    rcases eq_or_lt_of_le hj with he | h
    · subst j
      rw [pow_one]
      omega
    · have := layer_bound q hq a a₂ rec j h
      omega
  induction n with
  | zero => simp [a₀]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have rise := Nat.mul_le_mul_left (q^n) hq
    have next := point (n+1) (by omega)
    rw [pow_succ] at next ⊢
    linarith only [ih,rise,next,Nat.zero_le (q^n)]

/-- The estimates for a pair of lists involve only the edges from that
particular pair, whose incidence multiplicity at any vertex is at most two. -/
theorem forbidden {q h a b K : ℕ} (ha : a ≤ 2000*q^(h-3))
    (hb : b ≤ 2000*q^(h-3)) (mult : K ≤ 2*(a+b)) :
    K ≤ 8000*q^(h-3) := by omega

theorem reserve {h q : ℕ} (hh : 4 ≤ h) (hq : 2 ≤ q) :
    2*h+1 ≤ 9*q^(h-4) := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show n+1-4=(n-4)+1 by omega,pow_succ]
    have := Nat.mul_le_mul_left (q^(n-4)) hq
    omega

theorem lists_fit {r h q p D : ℕ} (_hr : 1 ≤ r) (hq : 2 ≤ q)
    (hh : 4 ≤ h) (hp : 1 ≤ p) (small : p ≤ 2*r)
    (size : 10^6*r^2*q^(h-3) ≤ D) :
    30*r*q*(2*h+1) < (D-1)/(8*p) ∧ 8000*q^(h-3) < (D-1)/(2*p) := by
  let u := q^(h-3)
  have pos : 0 < u := by unfold u; positivity
  have step : q*(2*h+1) ≤ 9*u := by
    have := Nat.mul_le_mul_left q (reserve hh hq)
    unfold u
    rw [show h-3=h-4+1 by omega,pow_succ]
    linarith only [this]
  have hu : r*u ≤ r^2*u := by
    apply Nat.mul_le_mul_right
    exact Nat.le_self_pow (by decide) r
  have hh' : r ≤ r^2*u := by
    have := Nat.mul_le_mul_left r (show 1 ≤ u by omega)
    omega
  have big : 1000000*(r^2*u) ≤ D := by
    unfold u
    linarith only [size]
  constructor
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 8*p)).mpr
    have base := Nat.mul_le_mul_left ((30*r*q*(2*h+1))+1) (Nat.mul_le_mul_left 8 small)
    have t := Nat.mul_le_mul_left (480*r^2) step
    have bound : (30*r*q*(2*h+1)+1)*(8*p) ≤ 4320*(r^2*u)+16*r := by
      linarith only [base,t]
    change (30*r*q*(2*h+1)+1)*(8*p) ≤ D-1
    omega
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).mpr
    have base := Nat.mul_le_mul_left (8000*u+1) (Nat.mul_le_mul_left 2 small)
    have bound : (8000*u+1)*(2*p) ≤ 32000*(r*u)+4*r := by linarith only [base]
    change (8000*u+1)*(2*p) ≤ D-1
    omega

end LargeTransversals.Girth

/-! ## 12a  Assembling the local girth estimates -/

namespace LargeTransversals.Girth
open SimpleGraph SimpleGraph.Walk
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V} {x y : V} {h i : ℕ}

/-- Order the interblock matching first, the ordinary pieces next, and
the terminal pieces last. Count the attachment at the terminal piece.
An edge made earlier can meet the new piece only at a center. -/
def exposed (G : SimpleGraph V) (rank : Sym2 V → ℕ) (i : ℕ) (x : V) : Prop :=
  ∃ e ∈ G.edgeSet, rank e < i ∧ x ∈ e

/-- These are local tests for each individual piece plus its incidences.
The initial matching admits no cycle. A path that visits several
centers already contains a path between two consecutive centers. -/
structure Pieces (G : SimpleGraph V) (h : ℕ) where
  rank : Sym2 V → ℕ
  localGirth : ∀ i x (w : G.Walk x x), w.IsCycle →
    (∀ e ∈ w.edges, rank e = i) → h-2 < w.length
  separation : ∀ i x y (w : G.Walk x y), w.IsPath → 0 < w.length →
    (∀ e ∈ w.edges, rank e = i) → exposed G rank i x → exposed G rank i y →
    h ≤ w.length + 3 ∧ ¬ G.Adj x y

variable {rank : Sym2 V → ℕ}

/-- Stop at the first edge of smaller rank, or at the end of the walk. -/
private lemma take_piece (w : G.Walk x y)
    (top : ∀ e ∈ w.edges, rank e ≤ i) (last : exposed G rank i y) :
    ∃ z, ∃ (p : G.Walk x z) (q : G.Walk z y), w = p.append q ∧
      (∀ e ∈ p.edges, rank e = i) ∧ exposed G rank i z := by
  induction w with
  | nil => exact ⟨_,.nil,.nil,rfl,by simp,last⟩
  | @cons a b c edge tail ih =>
    have le := top s(a,b) (by simp)
    rcases le.eq_or_lt with eq | lt
    · obtain ⟨z,p,q,split,mono,ex⟩ := ih (fun e he => top e (by simp [he])) last
      refine ⟨z,.cons edge p,q,by rw [split,cons_append],?_,ex⟩
      simpa only [edges_cons,List.forall_mem_cons] using And.intro eq mono
    · exact ⟨_,.nil,.cons edge tail,rfl,by simp, s(a,b),edge,lt,Sym2.mem_mk_left ..⟩

/-- A nonempty run of maximal rank with a lower incidence at both ends. -/
private lemma find_piece (w : G.Walk x y)
    (top : ∀ e ∈ w.edges, rank e ≤ i) (someTop : ∃ e ∈ w.edges, rank e = i)
    (first : exposed G rank i x) (last : exposed G rank i y) :
    ∃ a b, ∃ (p : G.Walk x a) (v : G.Walk a b) (q : G.Walk b y),
      w = p.append (v.append q) ∧ 0 < v.length ∧
      (∀ e ∈ v.edges, rank e = i) ∧ exposed G rank i a ∧ exposed G rank i b := by
  induction w with
  | nil => simp at someTop
  | @cons a b c edge tail ih =>
    have step : ∀ e ∈ tail.edges, rank e ≤ i := fun e he => top e (by simp [he])
    rcases (top s(a,b) (by simp)).eq_or_lt with eq | lt
    · obtain ⟨z,v,q,split,mono,ex⟩ := take_piece tail step last
      refine ⟨a,z,.nil,.cons edge v,q,by rw [split,nil_append,cons_append],
              by simp,?_,first,ex⟩
      simpa only [edges_cons,List.forall_mem_cons] using And.intro eq mono
    · have found : ∃ e ∈ tail.edges, rank e = i := by
        obtain ⟨e,he,h⟩ := someTop
        rcases List.mem_cons.mp (edges_cons edge tail ▸ he : e ∈ s(a,b) :: tail.edges)
          with rfl | h'
        · exact False.elim (lt.ne h)
        exact ⟨e,h',h⟩
      obtain ⟨u,z,p,v,q,split,rest⟩ :=
        ih step found ⟨_,edge,lt,Sym2.mem_mk_right ..⟩ last
      exact ⟨u,z,.cons edge p,v,q,by rw [split,cons_append],rest⟩

private lemma middle_path {a b : V} {p : G.Walk x a} {v : G.Walk a b} {q : G.Walk b x}
    (cy : (p.append (v.append q)).IsCycle) (pos : 0 < q.length+p.length) :
    v.IsPath := by
  by_cases zero : p.Nil
  · have hn : ¬q.Nil := not_nil_iff_lt_length.mpr (by have := zero.length_eq_zero; omega)
    rw [Walk.append_assoc] at cy
    exact (cy.isPath_of_append_left hn).of_append_right
  exact (cy.isPath_of_append_right zero).of_append_left

/-- Extract the long passage from an arbitrary mixed cycle. -/
theorem Pieces.passages (parts : Pieces G h) : LocalOrPassage G h := by
  classical
  intro x w hw
  let colors := w.edges.toFinset.image parts.rank
  have pos : 0 < w.edges.length := by rw [length_edges]; exact not_nil_iff_lt_length.mp hw.not_nil
  have alive : colors.Nonempty := by
    obtain ⟨f,hf⟩ := List.exists_mem_of_length_pos pos
    exact ⟨parts.rank f,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hf)⟩
  let i := colors.max' alive
  have top : ∀ e ∈ w.edges, parts.rank e ≤ i :=
    fun e he => Finset.le_max' _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr he))
  by_cases localOnly : ∀ e ∈ w.edges, parts.rank e = i
  · exact Or.inl (parts.localGirth i x w hw localOnly)
  right
  obtain ⟨f,bad⟩ := not_forall.mp localOnly
  obtain ⟨hf,neq⟩ := not_imp.mp bad
  have lt := (top f hf).lt_of_ne neq
  let u := f.out.1
  have hu : u ∈ w.support := w.mem_support_of_mem_edges hf (Sym2.out_fst_mem _)
  have ex : exposed G parts.rank i u :=
    ⟨f,w.edges_subset_edgeSet hf,lt,Sym2.out_fst_mem _⟩
  let w' := w.rotate u hu
  have perm : ∀ {f}, f ∈ w'.edges ↔ f ∈ w.edges := fun {_} => (w.rotate_edges u hu).mem_iff
  have top' : ∀ e ∈ w'.edges, parts.rank e ≤ i := fun e he => top e (perm.mp he)
  have hit : ∃ e ∈ w'.edges, parts.rank e = i := by
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp (colors.max'_mem alive)
    exact ⟨e,perm.mpr (List.mem_toFinset.mp he),eq⟩
  obtain ⟨a,b,p,v,q,split,len,mono,ea,eb⟩ := find_piece w' top' hit ex ex
  have cy : (p.append (v.append q)).IsCycle := split ▸ (hw.rotate hu : w'.IsCycle)
  have other : 0 < q.length + p.length := by
    have lo : f ∈ w'.edges := perm.mpr hf
    rw [split,edges_append,edges_append] at lo
    rcases List.mem_append.mp lo with left | right
    · have l := List.length_pos_of_mem left
      rw [length_edges] at l
      omega
    rcases List.mem_append.mp right with mid | right
    · exact False.elim (neq (mono f mid))
    have l := List.length_pos_of_mem right
    rw [length_edges] at l
    omega
  obtain ⟨long,apart⟩ := parts.separation i a b v (middle_path cy other) len mono ea eb
  have dist : q.length+p.length ≠ 1 := by
    intro one
    exact apart (Walk.adj_of_length_eq_one (p:=q.append p) (by rw [length_append,one])).symm
  refine ⟨v.length,q.length+p.length,?_,long,by omega⟩
  have eq : w'.length = w.length := w.length_rotate u hu
  rw [split,length_append,length_append] at eq
  omega

theorem Pieces.girth {c : V → Bool} (data : Pieces G h) (bip : TwoColors G c)
    (even : h % 2 = 0) : AtLeast G h := assemble bip even data.passages

end LargeTransversals.Girth

/-! ## 13  The order of the output graph -/

/-! ## Choosing an arbitrary order, including odd orders -/
namespace LargeTransversals.Size

def base (C r k : ℕ) := (r+1)^(C*r^2*k)
def auxOrder (C₀ r k : ℕ) := 5*(4*k-1)*(100*(r+1))^(C₀*r^2*k)+1
def width (n m : ℕ) := 2*(n/(4*m^3))
def evenGirth (g : ℕ) := max 4 (2*((g+1)/2))

lemma order_bound {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (C₀ : ℕ) :
    10^7*r^2*(auxOrder C₀ r k)^3 ≤ base (24*C₀+43) r k := by
  let R := r^2*k
  let q := r+1
  have qr : 2 ≤ q := by unfold q; omega
  have pos : 0 < q := by omega
  have rR : r^2 ≤ R := by
    unfold R
    simpa using Nat.mul_le_mul_left (r^2) hk
  have kR : k ≤ R := by
    unfold R
    simpa using Nat.mul_le_mul_right k (show 1 ≤ r^2 by nlinarith)
  have Rpos : 1 ≤ R := hk.trans kR
  have kt : k ≤ q^R :=
    kR.trans ((Nat.lt_two_pow_self (n:=R)).le.trans (Nat.pow_le_pow_left qr _))
  have rt : r^2 ≤ q^R :=
    rR.trans ((Nat.lt_two_pow_self (n:=R)).le.trans (Nat.pow_le_pow_left qr _))
  have c₁ : 10^7 ≤ q^(24*R) := by
    calc
      _ ≤ 2^24 := by decide
      _ ≤ q^24 := Nat.pow_le_pow_left qr _
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  have c₂ : 20 ≤ q^(5*R) := by
    calc
      _ ≤ 2^5 := by decide
      _ ≤ q^5 := Nat.pow_le_pow_left qr _
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  have factor : 100*q ≤ q^8 := by
    have a : 100 ≤ q^7 := le_trans (by decide : 100 ≤ 2^7) (Nat.pow_le_pow_left qr 7)
    simpa only [pow_succ q 7] using Nat.mul_le_mul_right q a
  have size : auxOrder C₀ r k ≤ q^(5*R + R + 8*(C₀*r^2*k)) := by
    let a := (100*q)^(C₀*r^2*k)
    have a₁ : 0 < a := by unfold a; positivity
    calc
      auxOrder C₀ r k = 5*(4*k-1)*a+1 := rfl
      _ ≤ 20*k*a := by
        have aux := Nat.mul_le_mul_right a (show 5*(4*k-1)+1 ≤ 20*k by omega)
        rw [Nat.add_mul, Nat.one_mul] at aux
        omega
      _ ≤ (q^(5*R)*q^R)*(q^8)^(C₀*r^2*k) :=
        Nat.mul_le_mul (Nat.mul_le_mul c₂ kt) (Nat.pow_le_pow_left factor _)
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]
  calc
    _ ≤ (q^(24*R)*q^R)*(q^(5*R + R + 8*(C₀*r^2*k)))^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul c₁ rt) (Nat.pow_le_pow_left size _)
    _ = base (24*C₀+43) r k := by
      rw [← pow_add, ← pow_mul, ← pow_add]
      unfold base q R
      congr 1
      ring

lemma round_width {n m : ℕ} (size : 8*m^3 ≤ n) (mp : 1 ≤ m) :
    4 ≤ width n m ∧ Even (width n m) ∧
    2*(m^3*width n m) ≤ n ∧ n ≤ 4*m^3*width n m := by
  have pos : 0 < 4*m^3 := by positivity
  have h₁ := Nat.div_mul_le_self n (4*m^3)
  have h₂ := Nat.lt_mul_div_succ n pos
  have two : 2 ≤ n/(4*m^3) := (Nat.le_div_iff_mul_le pos).mpr (by linarith)
  have h₃ := Nat.mul_le_mul_left (4*m^3) two
  unfold width
  refine ⟨by omega, ⟨n/(4*m^3),by omega⟩, ?_, ?_⟩
  · linarith only [h₁]
  · linarith only [h₂,h₃]

/-- Padding by b−1 copies of D and a last piece of size D+t. -/
theorem padding {D R : ℕ} (hD : 0 < D) (enough : D ≤ R) :
    ∃ b t, t < D ∧ R = b*D+(D+t) := by
  have h := Nat.div_pos enough hD
  have decomp := Nat.mod_add_div R D
  have div : R/D=R/D-1+1 := by omega
  rw [div,Nat.mul_add,Nat.mul_one] at decomp
  exact ⟨R/D-1,R%D,Nat.mod_lt R hD,by linarith only [decomp]⟩

theorem round_girth {g : ℕ} (hg : 1 ≤ g) :
    4 ≤ evenGirth g ∧ g ≤ evenGirth g ∧ evenGirth g % 2 = 0 ∧ evenGirth g - 3 ≤ g := by
  unfold evenGirth
  omega

/-- With our new threshold the stronger degree and girth theorem still
implies the original theorem for every positive g, including 1 and 2. -/
theorem original_threshold {C r k g n : ℕ} (hc : 1 ≤ C) (hr : 1 ≤ r)
    (hg : 1 ≤ g) (size : (r+1)^(C*(r^2*k+g)) ≤ n) :
    base C r k * (max 3 r-1)^(evenGirth g-3) ≤ n := by
  have h := (round_girth hg).2.2.2
  calc
    _ ≤ base C r k*(r+1)^g := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (show max 3 r-1 ≤ r+1 by omega) _).trans
          (Nat.pow_le_pow_right (by omega) h))
    _ = (r+1)^(C*r^2*k+g) := (pow_add _ _ _).symm
    _ ≤ (r+1)^(C*(r^2*k+g)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.mul_le_mul_right g hc])
    _ ≤ _ := size

end LargeTransversals.Size

/-! ## 13a  The actual graph order before and after padding -/

namespace LargeTransversals.Size
open Comparison

/-- Number of vertices before the extra terminal pieces are added. -/
def unpadded (s : Scale) := s.m.choose 2 * (s.W + 6*s.D) + 2*(s.k+1)*s.T

lemma scale_bounds (s : Scale) : 100*s.r ≤ s.a ∧ 15*s.k*s.a ≤ s.m := by
  have hr := s.rpos
  have hk := s.kpos
  have h₁ : s.r ≤ s.r^2*s.k := by
    exact (show s.r ≤ s.r^2 from Nat.le_self_pow (by decide) _).trans
      (by simpa using Nat.mul_le_mul_left (s.r^2) hk)
  have h₂ := s.large
  rw [Nat.mul_assoc] at h₂
  have h₃ := s.many
  have h₄ := Nat.mul_le_mul_right s.a (show 15*s.k ≤ 5*(4*s.k-1) by omega)
  rw [s.chooseM]
  omega

/-- Three quarters of the budget suffice for the ordinary blocks.
The last quarter accommodates all 2(k+1) terminals. -/
theorem unpadded_bound (s : Scale) : unpadded s ≤ s.m^3*s.D := by
  obtain ⟨a,m⟩ := scale_bounds s
  have hr := s.rpos
  have hk := s.kpos
  have ma := Nat.mul_le_mul_right s.a (show 15 ≤ 15*s.k by omega)
  have dens : 2*(s.W + 6*s.D) ≤ 3*s.m*s.D := by
    unfold Scale.W
    have := Nat.mul_le_mul_right s.D (show 2*(20*s.a + 6) ≤ 3*s.m by omega)
    linarith only [this]
  have pairs : 2*s.m.choose 2 ≤ s.m^2 := by
    rw [Nat.choose_two_right]
    have a := Nat.mul_le_mul_left s.m (Nat.sub_le s.m 1)
    rw [sq]
    omega
  have core : 4*(s.m.choose 2 * (s.W+6*s.D)) ≤ 3*(s.m^3*s.D) := by
    linarith only [Nat.mul_le_mul pairs dens]
  have sqA : 100*s.r ≤ s.a^2 := a.trans (Nat.le_self_pow (by decide) _)
  have c : 179200*s.r ≤ 3375*s.a^2 := by omega
  have terms : 4*(2*(s.k+1)*s.T) ≤ s.m^3*s.D := by
    have base := Nat.mul_le_mul (show 2*(s.k+1) ≤ 4*s.k by omega) s.T_upper
    unfold Scale.W at base
    have scale := Nat.mul_le_mul_right (s.k^3*s.a*s.D) c
    have cap := Nat.mul_le_mul_right s.D (Nat.pow_le_pow_left m 3)
    have deg := Nat.mul_le_mul_right (s.r*s.a*s.D) (show s.k^2 ≤ s.k^3 from
      Nat.pow_le_pow_right hk (by decide))
    linarith only [base,scale,cap,deg]
  unfold unpadded
  omega

/-- The parameters in (2) exist at every admissible order. -/
def parameters (C₀ r k n : ℕ) (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (size : 8*(auxOrder C₀ r k)^3 ≤ n) : Scale where
  r := r
  k := k
  m := auxOrder C₀ r k
  a := (100*(r+1))^(C₀*r^2*k)
  D := width n (auxOrder C₀ r k)
  len := C₀*r^2*k
  rpos := hr
  kpos := hk
  dpos := (round_width size (by unfold auxOrder; omega)).1
  chooseM := rfl
  large := Nat.mul_le_mul_right k (Nat.mul_le_mul_right _ big)
  many := (Nat.lt_two_pow_self (n:=C₀*r^2*k)).trans_le
    (Nat.pow_le_pow_left (by omega) _)

/-- The graph can be padded to exactly n, without a parity restriction. -/
theorem fit (C₀ r k n : ℕ) (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (size : 8*(auxOrder C₀ r k)^3 ≤ n) :
    let s := parameters C₀ r k n big hr hk size
    Even s.D ∧ ∃ b t, t < s.D ∧ n = unpadded s + b*s.D + (s.D+t) := by
  let s := parameters C₀ r k n big hr hk size
  have pos := s.dpos
  have hm : 1 ≤ s.m := by have := s.enoughLabels; omega
  have ev : Even s.D ∧ 2*(s.m^3*s.D) ≤ n ∧ n ≤ 4*s.m^3*s.D := (round_width size hm).2
  have enough := unpadded_bound s
  have step : s.D ≤ s.m^3*s.D := by
    simpa using Nat.mul_le_mul_right s.D (Nat.one_le_pow 3 s.m hm)
  obtain ⟨b,t,small,eq⟩ := padding (D:=s.D) (R:=n-unpadded s)
    (by omega) (by have := ev.2.1; omega)
  exact ⟨ev.1,b,t,small, by change n = unpadded s + b*s.D + (s.D+t); omega⟩

end LargeTransversals.Size

/-! ## 14  What the graph construction has to supply -/

/-!
## Finite graph statement and order thresholds

This section gives a conditional reduction. It spells out the precise
remaining existence hypotheses in Construction, without postulating
an axiom. The graphs live on Fin n. There is no assumption about the
transversal number of either family.
-/
namespace LargeTransversals
open SimpleGraph Size Comparison

/-- Cardinal formulation of minimum degree, avoiding instance choices. -/
def HasDegree {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ v, ∃ N : Finset (Fin n), d ≤ N.card ∧ ∀ w ∈ N, G.Adj v w

theorem minDegree_of_hasDegree {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (h : HasDegree G d) : d ≤ G.minDegree := by
  apply G.le_minDegree_of_forall_le_degree
  intro v
  obtain ⟨N,hN,adj⟩ := h v
  exact hN.trans (Finset.card_le_card
    (show N ⊆ G.neighborFinset v from fun w hw => (G.mem_neighborFinset v w).2 (adj w hw)))

/-- An ordinary layer system and one set of arms at each terminal. -/
def BlockStructure {n : ℕ} (G : SimpleGraph (Fin n)) (s : Scale) : Prop :=
  Nonempty (Connectivity.Structure G s.r (Fin (s.m.choose 2)) (Fin (2*(s.k+1))))

theorem connected_exactly {n : ℕ} {s : Scale} {G : SimpleGraph (Fin n)}
    (h : BlockStructure G s) : Connectivity.Exactly G s.r := by
  obtain ⟨system⟩ := h
  have count := s.enoughLabels
  have : NeZero (s.m.choose 2) := ⟨(Nat.choose_pos (by omega)).ne'⟩
  exact Connectivity.equality system

/-- All the conclusions stated on one and the same finite graph. -/
def Example (C₀ n r k d g : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (s : Scale),
    s.k = k ∧ s.r = r ∧ s.m = auxOrder C₀ r k ∧
    (∃ c, Girth.TwoColors G c) ∧ Connectivity.Exactly G r ∧
    HasDegree G d ∧ Girth.AtLeast G g ∧ AllThree s G ∧
    ∃ L : Labelling (Fin n) (Fin s.m), Extremal s G L

/-- The two graph constructions enter through this explicit structure.
The sparse graph uses the same vertex type as the dense graph. -/
structure Layout (s : Scale) (n d h : ℕ) where
  denseGraph : SimpleGraph (Fin n)
  graph : SimpleGraph (Fin n)
  subset : graph ≤ denseGraph
  labelling : Labelling (Fin n) (Fin s.m)
  data : BlockData s denseGraph labelling
  keep : Candidates s graph labelling
  seams : ∀ f ∈ labelling.seams, f ∈ graph.edgeSet
  regions : BlockStructure graph s
  color : Fin n → Bool
  proper : Girth.TwoColors graph color
  pieces : Girth.Pieces graph h
  degrees : HasDegree graph d

theorem Layout.result {s : Scale} {n d h C₀ : ℕ} (a : Layout s n d h)
    (even : h % 2 = 0) (order : s.m = auxOrder C₀ s.r s.k) :
    Example C₀ n s.r s.k d h :=
  ⟨a.graph,s,rfl,rfl,order,⟨a.color,a.proper⟩,connected_exactly a.regions,a.degrees,
    a.pieces.girth a.proper even,fromBlockData a.data a.subset a.keep,
    a.labelling, a.data.extremal a.subset a.keep a.seams⟩

/-- Paper §§3–7 still have to supply these two finite layouts, including
the local census for arbitrary competitors in §5. Their scale, number
of labels and block weights are fixed, not existential parameters. -/
structure Construction (C₀ : ℕ) : Prop where
  large : 10^12 ≤ C₀
  dense : ∀ (r k n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (ord : 8*(auxOrder C₀ r k)^3 ≤ n),
    Nonempty (Layout (parameters C₀ r k n large hr hk ord) n
      (width n (auxOrder C₀ r k) / 2) 0)
  sparse : ∀ (r k n d h : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (ord : 8*(auxOrder C₀ r k)^3 ≤ n),
    max 3 r ≤ d → 4 ≤ h → h%2 = 0 →
    10^6*r^2*(d-1)^(h-3) ≤ width n (auxOrder C₀ r k) →
    Nonempty (Layout (parameters C₀ r k n large hr hk ord) n d h)

namespace Size
variable {r k n d h C₀ : ℕ}

lemma order_floor (hr : 1 ≤ r) (hk : 1 ≤ k) (C₀ : ℕ) :
    8 * (auxOrder C₀ r k)^3 ≤ base (24*C₀+43) r k := by
  apply le_trans _ (order_bound hr hk C₀)
  apply Nat.mul_le_mul_right
  nlinarith

lemma dense_degree (hr : 1 ≤ r) (hk : 1 ≤ k)
    (large : base (24*C₀+43) r k ≤ n) :
    n ≤ base (24*C₀+43) r k * (width n (auxOrder C₀ r k)/2) := by
  have hm := order_floor hr hk C₀
  have mp : 1 ≤ auxOrder C₀ r k := by unfold auxOrder; omega
  have le := (round_width (hm.trans large) mp).2.2.2
  have half : 2*(width n (auxOrder C₀ r k)/2) = width n (auxOrder C₀ r k) := by
    unfold width
    omega
  apply le.trans
  calc
    _ = 4 * (auxOrder C₀ r k)^3 * (2*(width n (auxOrder C₀ r k)/2)) := by rw [half]
    _ = 8 * (auxOrder C₀ r k)^3 * (width n (auxOrder C₀ r k)/2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm

lemma sparse_width (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : 3 ≤ d)
    (large : base (24*C₀+43) r k * (d-1)^(h-3) ≤ n) :
    8*(auxOrder C₀ r k)^3 ≤ n ∧
    10^6*r^2*(d-1)^(h-3) ≤ width n (auxOrder C₀ r k) := by
  have mult : 1 ≤ (d-1)^(h-3) := Nat.one_le_pow _ _ (by omega)
  have le : base (24*C₀+43) r k ≤ n :=
    le_trans (by simpa using Nat.mul_le_mul_left (base (24*C₀+43) r k) mult) large
  have enough := (order_floor hr hk C₀).trans le
  have mp : 1 ≤ auxOrder C₀ r k := by unfold auxOrder; omega
  have total := (round_width enough mp).2.2.2
  refine ⟨enough,?_⟩
  let M := auxOrder C₀ r k
  have bound := order_bound hr hk C₀
  have a : 4*M^3*(10^6*r^2) ≤ base (24*C₀+43) r k := by
    change 10^7*r^2*M^3 ≤ _ at bound
    linarith only [bound, Nat.zero_le (r^2*M^3)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*M^3 by unfold M; positivity)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ a).trans (large.trans total)

end Size

variable {C₀ : ℕ}

theorem dense_of_construction (data : Construction C₀)
    (r k n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (large : base (24*C₀+43) r k ≤ n) :
    ∃ d, n ≤ base (24*C₀+43) r k*d ∧ Example C₀ n r k d 0 := by
  obtain ⟨w⟩ := data.dense r k n hr hk ((order_floor hr hk C₀).trans large)
  exact ⟨_,dense_degree hr hk large, w.result (C₀:=C₀) rfl rfl⟩

theorem girth_of_construction (data : Construction C₀)
    (r k n d h : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hd : max 3 r ≤ d) (hh : 4 ≤ h) (ev : h%2 = 0)
    (large : base (24*C₀+43) r k * (d-1)^(h-3) ≤ n) :
    Example C₀ n r k d h := by
  obtain ⟨order,cover⟩ := sparse_width hr hk (by omega) large
  obtain ⟨w⟩ := data.sparse r k n d h hr hk order hd hh ev cover
  exact w.result (C₀:=C₀) ev rfl

theorem original_of_construction (data : Construction C₀)
    (r k g n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (large : (r+1)^((24*C₀+43)*(r^2*k+g)) ≤ n) :
    Example C₀ n r k (max 3 r) g := by
  obtain ⟨hf,ge,ev,_⟩ := round_girth hg
  have ok := original_threshold (C:=24*C₀+43) (by omega) hr hg large
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg,girth,trans⟩ :=
    girth_of_construction data r k n _ _ hr hk le_rfl hf ev ok
  exact ⟨G,s,kval,rval,ord,bc,conn,deg, fun _ w hw => ge.trans (girth _ w hw),trans⟩

end LargeTransversals

/-! ## 15  The all-orders and logarithmic conclusions -/

namespace LargeTransversals
open Size Comparison

variable {C₀ : ℕ}

/-- The improved girth threshold for every positive g, even for g = 1, 2.
The construction hypothesis is exactly the same as in the two main bounds. -/
theorem forEveryGirth (data : Construction C₀)
    (r k g n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (size : (r+1)^((24*C₀+43)*r^2*k+g) ≤ n) :
    Example C₀ n r k (max 3 r) g := by
  obtain ⟨hh,ge,ev,cost⟩ := round_girth hg
  have enough : base (24*C₀+43) r k * (max 3 r-1)^(evenGirth g-3) ≤ n := by
    rw [pow_add] at size
    apply le_trans _ size
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show max 3 r-1 ≤ r+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) cost))
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg,girth,trans⟩ :=
    girth_of_construction data r k n _ _ hr hk le_rfl hh ev enough
  exact ⟨G,s,kval,rval,ord,bc,conn,deg, fun _ w hw => ge.trans (girth _ w hw),trans⟩

/-- A finite logarithmic lower bound at every order past the threshold.
For fixed r and C₀ the denominator does not depend on n. The integer
k is a common lower bound on girth and on the number of objects avoided. -/
theorem logarithmic (data : Construction C₀) (r n : ℕ) (hr : 1 ≤ r)
    (large : (r+1)^((24*C₀+43)*r^2+1) ≤ n) :
    let k := Nat.log (r+1) n / ((24*C₀+43)*r^2+1)
    1 ≤ k ∧ Example C₀ n r k (max 3 r) k := by
  let c := (24*C₀+43)*r^2
  let k := Nat.log (r+1) n / (c+1)
  have loglarge : c+1 ≤ Nat.log (r+1) n :=
    Nat.le_log_of_pow_le (by omega) large
  have pos : 1 ≤ k := Nat.div_pos loglarge (by omega)
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) large).ne'
  refine ⟨pos,forEveryGirth data r k k n hr pos pos ?_⟩
  apply Nat.pow_le_of_le_log hn
  change c*k+k ≤ _
  rw [← Nat.succ_mul]
  exact Nat.mul_div_le _ _

/-- Simultaneous choice of the growing parameter r=k. The finite budget
also permits one to choose g=k in the sparse example. -/
theorem growing (data : Construction C₀) (k n : ℕ) (hk : 1 ≤ k)
    (large : (k+1)^((24*C₀+44)*k^3) ≤ n) :
    (∃ d, n ≤ base (24*C₀+43) k k*d ∧ Example C₀ n k k d 0) ∧
      Example C₀ n k k (max 3 k) k := by
  have h : (24*C₀+43)*k^2*k+k ≤ (24*C₀+44)*k^3 := by
    have hk3 : k ≤ k^3 := Nat.le_self_pow (by decide) _
    linarith only [hk3]
  have fit := (Nat.pow_le_pow_right (by omega : 0 < k+1) h).trans large
  exact ⟨dense_of_construction data k k n hk hk
    ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans fit),
    forEveryGirth data k k k n hk hk hk fit⟩

end LargeTransversals

/-! ## 15a  Exact integer bounds for both statements of the abstract -/

namespace LargeTransversals
open Size
variable {C₀ : ℕ}

/-- Exact integer form of the two estimates in the abstract, with ε = 1/B.
For every larger ε take B large enough. The dense and sparse witnesses
are not required to be the same graph. -/
theorem abstract_bounds (data : Construction C₀) (r B n : ℕ)
    (hr : 1 ≤ r) (hb : 2 ≤ B)
    (large : (r+1)^((24*C₀+43)*r^2*B) ≤ n) :
    let k := Nat.log (r+1) n / ((24*C₀+43)*r^2*B)
    let d := max 3 r
    1 ≤ k ∧
    (∃ d₀, n^(B-1) ≤ d₀^B ∧ Example C₀ n r k d₀ 0) ∧
      ∃ g, n^(B-1) < (d-1)^(g*B) ∧ Example C₀ n r k d g := by
  let C := 24*C₀+43
  let k := Nat.log (r+1) n / (C*r^2*B)
  let N := base C r k
  let d := max 3 r
  let q := d-1
  have hq : 2 ≤ q := by unfold q d; omega
  have logSize : C*r^2*B ≤ Nat.log (r+1) n := Nat.le_log_of_pow_le (by omega) large
  have hk : 1 ≤ k := Nat.div_pos logSize (by unfold C; positivity)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) large
  have pos : 0 < N := by unfold N base; positivity
  have power : N^B ≤ n := by
    unfold N base
    rw [← pow_mul,show C*r^2*k*B=C*r^2*B*k by ring]
    exact Nat.pow_le_of_le_log hn.ne' (Nat.mul_div_le _ _)
  have dN : q ≤ N := by
    have low : 1 ≤ C*r^2*k := by change 0 < C*r^2*k; unfold C; positivity
    exact le_trans (by unfold q d; omega : q ≤ r+1)
      (by simpa only [pow_one,N,base] using Nat.pow_le_pow_right (by omega : 0 < r+1) low)
  have room : N*q ≤ n := by
    calc
      _ ≤ N*N := Nat.mul_le_mul_left N dN
      _ = N^2 := (sq N).symm
      _ ≤ N^B := Nat.pow_le_pow_right pos hb
      _ ≤ _ := power
  have hd : N ≤ n := le_trans (Nat.le_self_pow (by omega : B ≠ 0) N) power
  have exp : B-1+1=B := by omega
  obtain ⟨d₀,deg,dense⟩ := dense_of_construction data r k n hr hk hd
  refine ⟨hk,⟨d₀,?_,dense⟩,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*n^(B-1) = n^B := by rw [← pow_succ',exp]
      _ ≤ (N*d₀)^B := Nat.pow_le_pow_left deg _
      _ = N^B*d₀^B := mul_pow _ _ _
      _ ≤ n*d₀^B := Nat.mul_le_mul_right _ power
  let g := Nat.log q (n/N) + 1
  have logPos : 1 ≤ Nat.log q (n/N) := by
    apply Nat.le_log_of_pow_le hq
    rw [pow_one,Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact room
  have budget : N*q^(evenGirth g-3) ≤ n := by
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le pos).mp
    apply Nat.pow_le_of_le_log (Nat.div_pos hd pos).ne'
    unfold evenGirth g
    omega
  obtain ⟨hf,ge,ev,_⟩ := round_girth (show 1 ≤ g by unfold g; omega)
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg',girth,trans⟩ :=
    girth_of_construction data r k n d (evenGirth g) hr hk le_rfl hf ev budget
  refine ⟨g,?_,G,s,kval,rval,ord,bc,conn,deg',fun _ w hw => ge.trans (girth _ w hw),trans⟩
  have hi : n < N*q^g := by
    rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_pow_succ_log_self hq _
  change n^(B-1) < q^(g*B)
  apply Nat.lt_of_mul_lt_mul_left
  calc
    n*n^(B-1) = n^B := by rw [← pow_succ',exp]
    _ < (N*q^g)^B := Nat.pow_lt_pow_left hi (by omega)
    _ = N^B*q^(g*B) := by rw [mul_pow,pow_mul]
    _ ≤ n*q^(g*B) := Nat.mul_le_mul_right _ power

end LargeTransversals

/-! ## Dependency check -/
#print axioms LargeTransversals.Pairs.completeFamily_exact
#print axioms LargeTransversals.Switching.Lists.exists_clear
#print axioms LargeTransversals.Switching.Lists.conditional_count
#print axioms LargeTransversals.Tours.Change.bound
#print axioms LargeTransversals.Comparison.Terminal.all_large
#print axioms LargeTransversals.fromBlockData
#print axioms LargeTransversals.BlockData.extremal
#print axioms LargeTransversals.Connectivity.equality
#print axioms LargeTransversals.Girth.ball_bound
#print axioms LargeTransversals.Girth.lists_fit
#print axioms LargeTransversals.Girth.Pieces.girth
#print axioms LargeTransversals.Size.fit
#print axioms LargeTransversals.dense_of_construction
#print axioms LargeTransversals.girth_of_construction
#print axioms LargeTransversals.original_of_construction
#print axioms LargeTransversals.forEveryGirth
#print axioms LargeTransversals.logarithmic
#print axioms LargeTransversals.growing
#print axioms LargeTransversals.abstract_bounds
