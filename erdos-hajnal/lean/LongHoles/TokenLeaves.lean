module

public import LongHoles.TokenExamples
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Three tokens and four leaves

Let `H` be a connected graph and let `H'` be obtained from `H` by deleting all vertices of degree
one. If `H'` has at least four vertices of degree at most one, then three tokens can be permuted
cyclically on `H`.
-/

open SimpleGraph

@[expose] public section

namespace LongHoles

variable {V : Type*} {H : SimpleGraph V}

/-- The vertices `x` and `v` are distinct and nonadjacent. -/
def Off (H : SimpleGraph V) (x v : V) : Prop := x ≠ v ∧ ¬ H.Adj x v

theorem Off.symm {x v : V} (h : Off H x v) : Off H v x := ⟨h.1.symm, fun h' => h.2 h'.symm⟩

/-- A token moves along a walk which avoids the closed neighbourhoods of the other two tokens. -/
theorem walk_first {u u' v w : V} (p : H.Walk u u') (hvw : Off H v w)
    (hp : ∀ x ∈ p.support, Off H x v ∧ Off H x w) :
    Relation.ReflTransGen (Move H) ![u, v, w] ![u', v, w] := by
  induction p with
  | nil => exact .refl
  | @cons a b c h q ih =>
    have hb := hp b (by simp)
    exact .head (move_first h (apart_mk hb.1 hb.2 hvw)) (ih fun x hx => hp x (by simp [hx]))

theorem walk_second {u v v' w : V} (p : H.Walk v v') (huw : Off H u w)
    (hp : ∀ x ∈ p.support, Off H x u ∧ Off H x w) :
    Relation.ReflTransGen (Move H) ![u, v, w] ![u, v', w] := by
  induction p with
  | nil => exact .refl
  | @cons a b c h q ih =>
    have hb := hp b (by simp)
    exact .head (move_second h (apart_mk hb.1.symm huw hb.2)) (ih fun x hx => hp x (by simp [hx]))

theorem walk_third {u v w w' : V} (p : H.Walk w w') (huv : Off H u v)
    (hp : ∀ x ∈ p.support, Off H x u ∧ Off H x v) :
    Relation.ReflTransGen (Move H) ![u, v, w] ![u, v, w'] := by
  induction p with
  | nil => exact .refl
  | @cons a b c h q ih =>
    have hb := hp b (by simp)
    exact .head (move_third h (apart_mk huv hb.1.symm hb.2.symm)) (ih fun x hx => hp x (by simp [hx]))

/-- If any two of four vertices are joined by a walk which avoids the closed neighbourhoods of the
other two, then three tokens can be permuted cyclically. -/
theorem four_tokensRotate {b : Fin 4 → V}
    (hw : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∃ p : H.Walk (b i) (b j), ∀ x ∈ p.support, Off H x (b k) ∧ Off H x (b l)) :
    TokensRotate H := by
  have off : ∀ i k : Fin 4, i ≠ k → Off H (b i) (b k) := by
    intro i k hik
    obtain ⟨j, l, h⟩ : ∃ j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
      revert i k; decide
    obtain ⟨p, hp⟩ := hw i j k l h.1 hik h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    exact (hp _ p.start_mem_support).1
  refine ⟨![b 0, b 1, b 2], apart_mk (off _ _ (by decide)) (off _ _ (by decide))
    (off _ _ (by decide)), ?_⟩
  have fin : (fun i : Fin 3 => (![b 0, b 1, b 2] : Fin 3 → V) (i + 1)) = ![b 1, b 2, b 0] := by
    funext i
    fin_cases i <;> rfl
  rw [fin]
  obtain ⟨p1, h1⟩ := hw 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨p2, h2⟩ := hw 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨p3, h3⟩ := hw 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  obtain ⟨p4, h4⟩ := hw 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  exact (walk_third p1 (off _ _ (by decide)) h1).trans
    ((walk_second p2 (off _ _ (by decide)) h2).trans
      ((walk_first p3 (off _ _ (by decide)) h3).trans (walk_third p4 (off _ _ (by decide)) h4)))

/-- The vertex `v` has exactly one neighbour. -/
def IsLeaf (H : SimpleGraph V) (v : V) : Prop := ∃ u, ∀ x, H.Adj v x ↔ x = u

/-- After deleting all leaves of `H`, the vertex `v` remains and has at most one neighbour. -/
def IsInnerLeaf (H : SimpleGraph V) (v : V) : Prop :=
  ¬ IsLeaf H v ∧ (∃ x, H.Adj v x) ∧
    ∀ x y, H.Adj v x → H.Adj v y → ¬ IsLeaf H x → ¬ IsLeaf H y → x = y

/-- An inner leaf is adjacent to a leaf. -/
theorem IsInnerLeaf.exists_leaf {v : V} (h : IsInnerLeaf H v) : ∃ x, H.Adj v x ∧ IsLeaf H x := by
  by_contra! hn
  obtain ⟨h1, ⟨x, hx⟩, h3⟩ := h
  exact h1 ⟨x, fun y => ⟨fun hy => h3 y x hy hx (hn y hy) (hn x hx), fun e => e ▸ hx⟩⟩

/-- An inner vertex of a path has two distinct neighbours on the path. -/
theorem two_neighbours {u w v : V} (p : H.Walk u w) (hp : p.IsPath) (hv : v ∈ p.support)
    (hu : v ≠ u) (hw : v ≠ w) :
    ∃ x ∈ p.support, ∃ y ∈ p.support, x ≠ y ∧ H.Adj v x ∧ H.Adj v y := by
  classical
  obtain ⟨q, r, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hv
  have hq : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne hu.symm
  have hr : ¬ r.Nil := SimpleGraph.Walk.not_nil_of_ne hw
  have m1 : q.penultimate ∈ q.support :=
    List.mem_of_mem_dropLast (SimpleGraph.Walk.penultimate_mem_dropLast_support hq)
  have m2 : r.snd ∈ r.support := r.getVert_mem_support 1
  exact ⟨q.penultimate, (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl m1), r.snd,
    (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr m2),
    hp.ne_of_mem_support_of_append (r.adj_snd hr).ne' m1 m2,
    (q.adj_penultimate hq).symm, r.adj_snd hr⟩

/-- Let `H` be a connected graph. If the graph obtained from `H` by deleting all leaves has at
least four leaves, then three tokens can be permuted cyclically on `H`. -/
theorem leaves_tokensRotate (hc : H.Connected) {a : Fin 4 → V} (ha : Function.Injective a)
    (hl : ∀ i, IsInnerLeaf H (a i)) : TokensRotate H := by
  choose b hab hb using fun i => (hl i).exists_leaf
  have uniq : ∀ i x, H.Adj (b i) x → x = a i := by
    intro i x hx
    obtain ⟨u, hu⟩ := hb i
    exact ((hu x).1 hx).trans ((hu _).1 (hab i).symm).symm
  have two : ∀ {x y z : V}, y ≠ z → H.Adj x y → H.Adj x z → ¬ IsLeaf H x := by
    rintro x y z hyz hy hz ⟨u, hu⟩
    exact hyz (((hu y).1 hy).trans ((hu z).1 hz).symm)
  refine four_tokensRotate (b := b) ?_
  intro i j k l hij hik hil hjk hjl _
  obtain ⟨p, hp⟩ := hc.exists_isPath (a i) (a j)
  have inner : ∀ x ∈ p.support, ¬ IsLeaf H x := by
    intro x hx
    by_cases h1 : x = a i
    · exact h1 ▸ (hl i).1
    by_cases h2 : x = a j
    · exact h2 ▸ (hl j).1
    obtain ⟨y, _, z, _, hyz, hy, hz⟩ := two_neighbours p hp hx h1 h2
    exact two hyz hy hz
  have on : ∀ m, m ≠ i → m ≠ j → ∀ x ∈ p.support, Off H x (b m) := by
    intro m hmi hmj x hx
    refine ⟨fun e => inner x hx (e ▸ hb m), fun h => ?_⟩
    have e : x = a m := uniq m x h.symm
    subst e
    obtain ⟨y, hy', z, hz', hyz, hy, hz⟩ := two_neighbours p hp hx (fun h => hmi (ha h))
      (fun h => hmj (ha h))
    exact hyz ((hl m).2.2 y z hy hz (inner y hy') (inner z hz'))
  have ends : ∀ m n, m ≠ n → Off H (b m) (b n) := by
    intro m n hmn
    refine ⟨fun e => hmn (ha (uniq n _ (e ▸ (hab m).symm))), fun h => ?_⟩
    exact (hl n).1 (uniq n _ h.symm ▸ hb m)
  have key : ∀ m, m ≠ i → m ≠ j →
      ∀ x ∈ (SimpleGraph.Walk.cons (hab i).symm (p.concat (hab j))).support, Off H x (b m) := by
    intro m hmi hmj x hx
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat, List.mem_cons,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hx | rfl
    · exact ends _ _ hmi.symm
    · exact on m hmi hmj x hx
    · exact ends _ _ hmj.symm
  exact ⟨_, fun x hx => ⟨key k hik.symm hjk.symm x hx, key l hil.symm hjl.symm x hx⟩⟩

end LongHoles
