module

public import Six.Necessary
public import Six.Colouring

/-!
# Branching after pruning the leaves

An acyclic graph contains the once-subdivided claw precisely when some
vertex has three distinct neighbours which survive one round of pruning.
Acyclicity makes the chosen length-two arms disjoint away from the centre.
Maximality of a tree among acyclic graphs then makes the copy induced.
-/

namespace Six
open SimpleGraph

variable {V : Type} {F : SimpleGraph V}

/-- Some vertex has three distinct neighbours, each with another neighbour.
This is a degree-three vertex after deleting the original leaves in one round. -/
public def Branches (F : SimpleGraph V) : Prop :=
  ∃ (o : V) (u : Fin 3 ↪ V), ∀ i, F.Adj o (u i) ∧ ∃ v, F.Adj (u i) v ∧ v ≠ o

namespace Forest

private def stem (i : Fin 3) : Fin 7 := (Fin.castAdd 3 i).succ
private def tip (i : Fin 3) : Fin 7 := (Fin.natAdd 3 i).succ

private theorem vertices : ∀ x : Fin 7, x = 0 ∨ (∃ i, x = stem i) ∨ (∃ i, x = tip i) := by
  decide

private theorem edges : ∀ x y : Fin 7, S222.Adj x y → ∃ i : Fin 3,
    (x = 0 ∧ y = stem i) ∨ (x = stem i ∧ y = 0) ∨
    (x = stem i ∧ y = tip i) ∨ (x = tip i ∧ y = stem i) := by
  decide

private theorem armPath {o u a : V} (hu : F.Adj o u) (ha : F.Adj u a) (hne : a ≠ o) :
    (Walk.cons hu (Walk.cons ha .nil)).IsPath := by
  apply Walk.IsPath.mk'
  simp [hu.ne,ha.ne,hne.symm]

private theorem noShortCut (hf : F.IsAcyclic) {o u a : V}
    (hu : F.Adj o u) (ha : F.Adj u a) (hne : a ≠ o) : ¬F.Adj o a := by
  intro e
  have h := hf.eq_snd_of_adj_start (armPath hu ha hne) e (by simp)
  rw [Walk.snd_cons] at h
  exact ha.ne h.symm

private theorem sameArm (hf : F.IsAcyclic) {o u v a : V}
    (hu : F.Adj o u) (hua : F.Adj u a) (hv : F.Adj o v) (hva : F.Adj v a)
    (hne : a ≠ o) : u = v := by
  have h := (hf.subsingleton_path o a).elim
    ⟨_,armPath hu hua hne⟩ ⟨_,armPath hv hva hne⟩
  have hs := congrArg (fun p : F.Path o a => p.val.snd) h
  simpa only [Walk.snd_cons] using hs

private theorem forward (hf : F.IsAcyclic) (hb : Branches F) :
    Nonempty (S222 ↪g F) := by
  obtain ⟨o,u,h⟩ := hb
  choose a ha using fun i => (h i).2
  have hu (i) := (h i).1
  have hi : Function.Injective a := by
    intro i j he
    have hj := (ha j).1
    rw [← he] at hj
    exact u.injective (sameArm hf (hu i) (ha i).1 (hu j) hj (ha i).2)
  have disj (i j : Fin 3) : u i ≠ a j := by
    intro he
    apply noShortCut hf (hu j) (ha j).1 (ha j).2
    exact he ▸ hu i
  let f : Fin 7 → V := Fin.cases o (Fin.addCases (m := 3) (n := 3) u a)
  have h0 : f 0 = o := rfl
  have hs (i) : f (stem i) = u i := by simp [f, stem]
  have ht (i) : f (tip i) = a i := by simp only [f, tip, Fin.cases_succ, Fin.addCases_right]
  have inj : Function.Injective f := by
    intro x y he
    rcases vertices x with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases vertices y with rfl|⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [h0,hs,ht] at he
    · rfl
    · exact ((hu j).ne he).elim
    · exact ((ha j).2 he.symm).elim
    · exact ((hu i).ne he.symm).elim
    · exact congrArg stem (u.injective he)
    · exact (disj i j he).elim
    · exact ((ha i).2 he).elim
    · exact (disj j i he.symm).elim
    · exact congrArg tip (hi he)
  let e : Fin 7 ↪ V := ⟨f,inj⟩
  have sub : S222 ≤ F.comap e := by
    intro x y hxy
    change F.Adj (f x) (f y)
    obtain ⟨i,h₁|h₂|h₃|h₄⟩ := edges _ _ hxy
    · rw [h₁.1,h₁.2,h0,hs]
      exact hu i
    · rw [h₂.1,h₂.2,hs,h0]
      exact (hu i).symm
    · rw [h₃.1,h₃.2,hs,ht]
      exact (ha i).1
    · rw [h₄.1,h₄.2,ht,hs]
      exact (ha i).1.symm
  have maximal := (isTree_iff_maximal_isAcyclic.mp S222_isTree).2
  have eq : S222 = F.comap e := le_antisymm sub (maximal.2 (hf.of_comap e) sub)
  rw [eq]
  exact ⟨SimpleGraph.Embedding.comap e F⟩

private theorem backward (e : S222 ↪g F) : Branches F := by
  have hs : ∀ i j, stem i = stem j → i = j := by decide
  have ha : ∀ i, S222.Adj 0 (stem i) ∧ S222.Adj (stem i) (tip i) ∧ tip i ≠ 0 := by
    decide
  refine ⟨e 0,⟨fun i => e (stem i), fun i j h => hs i j (e.injective h)⟩,?_⟩
  intro i
  exact ⟨e.map_rel_iff.mpr (ha i).1,e (tip i),e.map_rel_iff.mpr (ha i).2.1,
    e.injective.ne (ha i).2.2⟩

end Forest

/-- Characterization of the induced obstruction by the pruning criterion. -/
public theorem branches_iff (hf : F.IsAcyclic) : Branches F ↔ Nonempty (S222 ↪g F) :=
  ⟨Forest.forward hf,fun ⟨e⟩ => Forest.backward e⟩

public theorem forest_not_eh (hf : F.IsAcyclic) (hb : Branches F) : ¬ErdosHajnal F := by
  obtain ⟨e⟩ := (branches_iff hf).mp hb
  exact not_eh_of_contains .subdiv e

public theorem forest_not_polynomial (hf : F.IsAcyclic) (hb : Branches F) :
    ¬PolynomialChiBounded F := by
  obtain ⟨e⟩ := (branches_iff hf).mp hb
  rintro ⟨C,d,h⟩
  exact S222_not_polynomial ⟨C,d,fun n G hfree =>
    h n G ⟨fun f => hfree.false (f.comp e)⟩⟩

end Six
