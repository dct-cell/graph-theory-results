module

public import Mathlib.Data.Fintype.Card
public import SixCycle.Graph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of the graph `J`

We construct a graph without triangles and four-cycles whose edges are coloured, such that any two
large sets of vertices are joined by an edge of every colour. For `c` colours and `t ≥ 20 + 12 * c`
there is such a graph on `t ^ 20` vertices, where the large sets are those with at least `t ^ 19`
vertices (`exists_colouredGraph`).

The construction is greedy. A *request* consists of two sets of at least `k` vertices and a colour.
It is *open* as long as no edge of this colour joins the two sets. We start without edges and add
one edge after the other, always between two vertices of degree less than `Δ` whose distance is
greater than `3`. This creates no triangle and no four-cycle. By double counting, there is a new
edge that satisfies at least a proportion `1 / q` of the open requests, where `q` is the same in
every step. There are fewer than `2 ^ (2 * |V| + c)` requests, and it follows that none of them is
open after `q * (2 * |V| + c)` steps.
-/

@[expose] public section

open Finset
open scoped Classical

namespace SixCycle

namespace ColouredGraph

variable {C V : Type} {N : ℕ}

/-! ### Adding an edge -/

/-- The graph without edges. During the construction we use the structure `ColouredGraph` with the
parameter `|V| + 1`. Then its last property is trivial, since no set has so many elements. -/
private def empty (C V : Type) [Fintype V] : ColouredGraph C V (Fintype.card V + 1) where
  rel _ _ _ := False
  symm := id
  loopless := id
  unique h := h.elim
  triangle h := h.elim
  square h := h.elim
  rich A _ _ hA := absurd (card_le_univ A) (Nat.not_le_of_lt hA)

/-- The distance between `x` and `y` is greater than `3`. -/
private structure Far (G : ColouredGraph C V N) (x y : V) : Prop where
  ne : x ≠ y
  one {a : C} : ¬G.rel x y a
  two {z : V} {a b : C} : G.rel x z a → ¬G.rel z y b
  three {z w : V} {a b c : C} : G.rel x z a → G.rel z w b → ¬G.rel w y c

/-- Add an edge of colour `e` between two vertices `x` and `y` of distance greater than `3`. -/
private def add (G : ColouredGraph C V N) (x y : V) (e : C) (h : G.Far x y) :
    ColouredGraph C V N where
  rel a b c := G.rel a b c ∨ (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ c = e
  symm := by grind [G.symm]
  loopless := by grind [G.loopless, h.ne]
  unique := by grind [G.unique, G.symm, h.one]
  triangle := by grind [G.triangle, G.symm, h.ne, h.one, h.two]
  square := by grind [G.square, G.symm, G.loopless, h.ne, h.one, h.two, h.three]
  rich A B c hA hB := by
    obtain ⟨x, hx, y, hy, hc⟩ := G.rich A B c hA hB
    exact ⟨x, hx, y, hy, .inl hc⟩

variable [Fintype V] (G : ColouredGraph C V N)

/-- The set of neighbours of `x`. -/
private noncomputable def neighbours (x : V) : Finset V := {y | ∃ c, G.rel x y c}

/-- The set of all vertices of distance at most `n` from `x`. -/
private noncomputable def ball (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => (insert x (G.neighbours x)).biUnion fun y => ball y n

private theorem far_of_notMem_ball {x y : V} (h : y ∉ G.ball x 3) : G.Far x y := by
  simp only [ball, neighbours, mem_biUnion, mem_insert, mem_filter_univ, mem_singleton, not_exists,
    not_and] at h
  exact {
    ne := fun he => h x (.inl rfl) x (.inl rfl) x (.inl rfl) he.symm
    one := fun h₁ => h y (.inr ⟨_, h₁⟩) y (.inl rfl) y (.inl rfl) rfl
    two := fun h₁ h₂ => h _ (.inr ⟨_, h₁⟩) y (.inr ⟨_, h₂⟩) y (.inl rfl) rfl
    three := fun h₁ h₂ h₃ => h _ (.inr ⟨_, h₁⟩) _ (.inr ⟨_, h₂⟩) y (.inr ⟨_, h₃⟩) rfl }

private theorem card_ball_le {Δ : ℕ} (h : ∀ x, #(G.neighbours x) ≤ Δ) (x : V) (n : ℕ) :
    #(G.ball x n) ≤ (Δ + 1) ^ n := by
  induction n generalizing x with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball, pow_succ']
    exact (card_biUnion_le_card_mul _ _ _ fun y _ => ih y).trans
      (Nat.mul_le_mul_right _ ((card_insert_le x _).trans (Nat.succ_le_succ (h x))))

/-- All degrees are at most `Δ`, and their sum is at most `2 * i`. This holds after `i` steps, since
we only add edges between vertices of degree less than `Δ`. -/
private def Sparse (Δ i : ℕ) : Prop :=
  (∀ x, #(G.neighbours x) ≤ Δ) ∧ ∑ x, #(G.neighbours x) ≤ 2 * i

private theorem card_neighbours_add_le (x y : V) (e : C) (h : G.Far x y) (z : V) :
    #((G.add x y e h).neighbours z) ≤
      #(G.neighbours z) + ((if x = z then 1 else 0) + if y = z then 1 else 0) := by
  have hs : (G.add x y e h).neighbours z ⊆
      G.neighbours z ∪ ((if x = z then {y} else ∅) ∪ if y = z then {x} else ∅) := by
    intro w hw
    simp only [add, neighbours, mem_filter_univ, mem_union] at hw ⊢
    grind
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  split_ifs <;> simp

variable {G} {Δ i : ℕ}

private theorem Sparse.add (hG : G.Sparse Δ i) {x y : V} (e : C) (h : G.Far x y)
    (hx : #(G.neighbours x) < Δ) (hy : #(G.neighbours y) < Δ) :
    (G.add x y e h).Sparse Δ (i + 1) := by
  have hle := G.card_neighbours_add_le x y e h
  constructor
  · intro z
    have hz := hle z
    have hd := hG.1 z
    have hne := h.ne
    split_ifs at hz <;> grind
  · refine (sum_le_sum fun z _ => hle z).trans ?_
    have hd := hG.2
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    omega

/-- At most `s` vertices have degree at least `Δ`. -/
private theorem Sparse.card_filter_le (hG : G.Sparse Δ i) (hΔ : 0 < Δ) {s : ℕ}
    (hi : 2 * i ≤ Δ * s) : #{x | Δ ≤ #(G.neighbours x)} ≤ s := by
  refine Nat.le_of_mul_le_mul_left ((?_ : _ ≤ _).trans (hG.2.trans hi)) hΔ
  rw [Nat.mul_comm]
  exact (card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2).trans
    (sum_le_sum_of_subset (subset_univ _))

/-! ### The choice of the new edge -/

/-- The new edge `(x, y, c)` satisfies the request `(A, B, c)` if `x ∈ A` and `y ∈ B`. -/
private def Satisfies (e : V × V × C) (r : Finset V × Finset V × C) : Prop :=
  e.1 ∈ r.1 ∧ e.2.1 ∈ r.2.1 ∧ e.2.2 = r.2.2

variable [Fintype C]

/-- The edges `(x, y, c)` that can be added: `x` and `y` have degree less than `Δ`, and their
distance is greater than `3`. -/
private noncomputable def newEdges (G : ColouredGraph C V N) (Δ : ℕ) : Finset (V × V × C) :=
  {e | #(G.neighbours e.1) < Δ ∧ #(G.neighbours e.2.1) < Δ ∧ G.Far e.1 e.2.1}

/-- The open requests `(A, B, c)`: the sets `A` and `B` have at least `k` elements, and they are not
joined by an edge of colour `c`. -/
private noncomputable def openRequests (G : ColouredGraph C V N) (k : ℕ) :
    Finset (Finset V × Finset V × C) :=
  {r | k ≤ #r.1 ∧ k ≤ #r.2.1 ∧ ∀ x ∈ r.1, ∀ y ∈ r.2.1, ¬G.rel x y r.2.2}

/-- Every open request `(A, B, c)` is satisfied by at least `m * m` new edges. We can take all pairs
of vertices `x ∈ A` and `y ∈ B` of degree less than `Δ` for which `y` is not in the ball of radius
`3` around `x`. -/
private theorem Sparse.le_card_newEdges (hG : G.Sparse Δ i) (hΔ : 0 < Δ) {k m s : ℕ}
    (hi : 2 * i ≤ Δ * s) (hk : m + s + (Δ + 1) ^ 3 ≤ k) {r : Finset V × Finset V × C}
    (hr : r ∈ G.openRequests k) : m * m ≤ #{e ∈ G.newEdges Δ | Satisfies e r} := by
  obtain ⟨A, B, c⟩ := r
  obtain ⟨hA : k ≤ #A, hB : k ≤ #B, -⟩ := (mem_filter.1 hr).2
  have hs := hG.card_filter_le hΔ hi
  set S : Finset V := {x | Δ ≤ #(G.neighbours x)} with hS
  have hA' : m ≤ #(A \ S) := by
    have := card_le_card_sdiff_add_card (s := A) (t := S)
    omega
  have hB' (x : V) : m ≤ #(B \ (S ∪ G.ball x 3)) := by
    have := card_le_card_sdiff_add_card (s := B) (t := S ∪ G.ball x 3)
    have := card_union_le S (G.ball x 3)
    have := G.card_ball_le hG.1 x 3
    omega
  calc
    m * m ≤ #(A \ S) * m := Nat.mul_le_mul_right m hA'
    _ ≤ #((A \ S).sigma fun x => B \ (S ∪ G.ball x 3)) := by
      rw [card_sigma]
      exact card_nsmul_le_sum _ _ _ fun x _ => hB' x
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun v => (v.1, v.2, c)) ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_sdiff, mem_union, not_or, hS,
          mem_filter_univ, not_le] at h
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h.1.2, h.2.2.1, G.far_of_notMem_ball h.2.2.2⟩,
          h.1.1, h.2.1, rfl⟩
      · rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
        simp only [Prod.mk.injEq, and_true] at h
        rw [h.1, h.2]

/-- If every `y ∈ R` is related to at least `m` elements of `L`, then some `x ∈ L` is related to at
least `#R / q` elements of `R`, where `q ≥ #L / m`. -/
private theorem exists_popular {α β : Type} {L : Finset α} {R : Finset β} {inc : α → β → Prop}
    {m q : ℕ} (hm : 0 < m) (hR : R.Nonempty) (h : ∀ y ∈ R, m ≤ #{x ∈ L | inc x y})
    (hL : #L ≤ q * m) : ∃ x ∈ L, #R ≤ q * #{y ∈ R | inc x y} := by
  obtain ⟨y, hy⟩ := hR
  have hne : L.Nonempty := (card_pos.1 (hm.trans_le (h y hy))).mono (filter_subset _ _)
  obtain ⟨x, hx, hmax⟩ := L.exists_max_image (fun x => #{y ∈ R | inc x y}) hne
  refine ⟨x, hx, Nat.le_of_mul_le_mul_right ?_ hm⟩
  calc
    #R * m ≤ #L * #{y ∈ R | inc x y} := card_mul_le_card_mul' inc h hmax
    _ ≤ q * m * #{y ∈ R | inc x y} := Nat.mul_le_mul_right _ hL
    _ = q * #{y ∈ R | inc x y} * m := by ring

/-- A new edge reduces the number of open requests at least by the number of those it satisfies. -/
private theorem card_openRequests_add_le (k : ℕ) (e : V × V × C) (h : G.Far e.1 e.2.1) :
    #((G.add e.1 e.2.1 e.2.2 h).openRequests k) + #{r ∈ G.openRequests k | Satisfies e r} ≤
      #(G.openRequests k) := by
  rw [Nat.add_comm, ← card_filter_add_card_filter_not (s := G.openRequests k) (Satisfies e)]
  refine Nat.add_le_add_left (card_le_card fun r hr => ?_) _
  obtain ⟨hA, hB, hr⟩ := (mem_filter.1 hr).2
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hA, hB, fun x hx y hy hc => ?_⟩, fun hs => ?_⟩
  · exact hr x hx y hy (.inl hc)
  · exact hr _ hs.1 _ hs.2.1 (.inr ⟨.inl ⟨rfl, rfl⟩, hs.2.2.symm⟩)

/-! ### The iteration -/

variable {k m s q : ℕ}

/-- In one step the number of open requests is multiplied by at most `1 - 1 / q`. -/
private theorem Sparse.exists_step (hG : G.Sparse Δ i) (hΔ : 0 < Δ) (hm : 0 < m)
    (hi : 2 * i ≤ Δ * s) (hk : m + s + (Δ + 1) ^ 3 ≤ k)
    (hq : Fintype.card V * (Fintype.card V * Fintype.card C) ≤ q * (m * m)) :
    ∃ G' : ColouredGraph C V N, G'.Sparse Δ (i + 1) ∧
      q * #(G'.openRequests k) ≤ (q - 1) * #(G.openRequests k) := by
  rcases (G.openRequests k).eq_empty_or_nonempty with h | h
  · exact ⟨G, ⟨hG.1, hG.2.trans (by omega)⟩, by simp [h]⟩
  have hL : #(G.newEdges Δ) ≤ q * (m * m) := by
    refine (card_le_univ _).trans ?_
    rwa [Fintype.card_prod, Fintype.card_prod]
  obtain ⟨e, he, hle⟩ := exists_popular (Nat.mul_pos hm hm) h
    (fun r hr => hG.le_card_newEdges hΔ hi hk hr) hL
  obtain ⟨hx, hy, hxy⟩ := (mem_filter.1 he).2
  refine ⟨_, hG.add e.2.2 hxy hx hy, ?_⟩
  have hadd := Nat.mul_le_mul_left q (card_openRequests_add_le k e hxy)
  rw [Nat.mul_add] at hadd
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- After `n` steps the number of open requests is at most `(1 - 1 / q) ^ n` times the number of all
triples `(A, B, c)`. -/
private theorem exists_iterate (hΔ : 0 < Δ) (hm : 0 < m) (hk : m + s + (Δ + 1) ^ 3 ≤ k)
    (hq : Fintype.card V * (Fintype.card V * Fintype.card C) ≤ q * (m * m)) (n : ℕ)
    (hn : 2 * n ≤ Δ * s) :
    ∃ G : ColouredGraph C V (Fintype.card V + 1), G.Sparse Δ n ∧
      q ^ n * #(G.openRequests k) ≤ (q - 1) ^ n * Fintype.card (Finset V × Finset V × C) := by
  induction n with
  | zero =>
    refine ⟨empty C V, by simp [Sparse, neighbours, empty], ?_⟩
    simpa only [pow_zero, Nat.one_mul] using card_le_univ _
  | succ n ih =>
    obtain ⟨G, hG, h⟩ := ih (by omega)
    obtain ⟨G', hG', h'⟩ := hG.exists_step hΔ hm (by omega) hk hq
    refine ⟨G', hG', ?_⟩
    calc
      q ^ (n + 1) * #(G'.openRequests k) = q ^ n * (q * #(G'.openRequests k)) := by ring
      _ ≤ q ^ n * ((q - 1) * #(G.openRequests k)) := Nat.mul_le_mul_left _ h'
      _ = (q - 1) * (q ^ n * #(G.openRequests k)) := by ring
      _ ≤ (q - 1) * ((q - 1) ^ n * _) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

/-- The estimate `(1 - 1 / q) ^ q ≤ 1 / 2`. -/
private theorem two_mul_pow_le (hq : 0 < q) : 2 * (q - 1) ^ q ≤ q ^ q := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hq
  have h := pow_add_mul_le_add_pow (Nat.zero_le p) (Nat.zero_le (2 * p + 1)) (p + 1)
  rw [Nat.zero_add, Nat.add_sub_cancel]
  refine le_trans ?_ h
  rw [Nat.add_sub_cancel, Nat.two_mul, pow_succ', Nat.mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ p)) _

/-- The construction succeeds under the following conditions. The number of steps is at most
`Δ * s / 2`, so that at most `s` vertices have degree at least `Δ`. If we remove these vertices and
a ball of radius `3` from a set of `k` vertices, then at least `m` vertices are left. Finally, `q`
is large enough for the double counting. -/
private theorem nonempty_of_bounds (hΔ : 0 < Δ) (hm : 0 < m) (hq₀ : 0 < q)
    (hs : 2 * (q * (2 * Fintype.card V + Fintype.card C)) ≤ Δ * s)
    (hk : m + s + (Δ + 1) ^ 3 ≤ k)
    (hq : Fintype.card V * (Fintype.card V * Fintype.card C) ≤ q * (m * m)) :
    Nonempty (ColouredGraph C V k) := by
  set b := 2 * Fintype.card V + Fintype.card C with hb
  obtain ⟨G, -, hG⟩ := exists_iterate hΔ hm hk hq (q * b) hs
  have hcard : Fintype.card (Finset V × Finset V × C) < 2 ^ b := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, hb, two_mul, Nat.add_assoc,
      pow_add, pow_add]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)) (by positivity)
  have hopen : G.openRequests k = ∅ := by
    by_contra hne
    have h1 := card_pos.2 (nonempty_iff_ne_empty.2 hne)
    have hpos : 0 < q ^ (q * b) := by positivity
    refine absurd hcard (Nat.not_lt.2 (Nat.le_of_mul_le_mul_left ?_ hpos))
    calc
      q ^ (q * b) * 2 ^ b ≤ q ^ (q * b) * #(G.openRequests k) * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1)
      _ ≤ (q - 1) ^ (q * b) * Fintype.card (Finset V × Finset V × C) * 2 ^ b :=
        Nat.mul_le_mul_right _ hG
      _ = (2 * (q - 1) ^ q) ^ b * Fintype.card (Finset V × Finset V × C) := by
        rw [mul_pow, ← pow_mul]; ring
      _ ≤ (q ^ q) ^ b * Fintype.card (Finset V × Finset V × C) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (two_mul_pow_le hq₀) b)
      _ = _ := by rw [← pow_mul]
  refine ⟨{ G with rich := fun A B c hA hB => ?_ }⟩
  by_contra h
  push Not at h
  exact notMem_empty (A, B, c) (hopen ▸ mem_filter.2 ⟨mem_univ _, hA, hB, h⟩)

end ColouredGraph

/-- Let `c ≥ 1` be the number of colours and let `t ≥ 20 + 12 * c`. There is a graph on `t ^ 20`
vertices without triangles and four-cycles whose edges are coloured such that any two sets of at
least `t ^ 19` vertices are joined by an edge of every colour. -/
theorem exists_colouredGraph (C : Type) [Fintype C] [Nonempty C] (t : ℕ)
    (ht : 20 + 12 * Fintype.card C ≤ t) :
    Nonempty (ColouredGraph C (Fin (t ^ 20)) (t ^ 19)) := by
  have hp : 0 < t := by omega
  have hc : 0 < Fintype.card C := Fintype.card_pos
  have hpow (n : ℕ) : 0 < t ^ n := Nat.pow_pos hp
  have hsum : 20 * t ^ 18 ≤ t ^ 19 := by
    rw [pow_succ' t 18]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ColouredGraph.nonempty_of_bounds (Δ := t ^ 5) (s := 2 * t ^ 18) (m := (t ^ 19 + 1) / 2)
    (q := 4 * Fintype.card C * t ^ 2) (hpow 5) ?_ (Nat.mul_pos (by omega) (hpow 2)) ?_ ?_ ?_
  · have := hpow 19
    omega
  · rw [Fintype.card_fin]
    have hc' : Fintype.card C ≤ t ^ 20 :=
      (by omega : Fintype.card C ≤ t).trans (Nat.le_self_pow (by decide) t)
    calc
      _ ≤ 2 * (4 * Fintype.card C * t ^ 2 * (3 * t ^ 20)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))
      _ = 12 * Fintype.card C * (2 * t ^ 22) := by ring
      _ ≤ t * (2 * t ^ 22) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · have hball : (t ^ 5 + 1) ^ 3 ≤ 8 * t ^ 18 := by
      calc
        _ ≤ (2 * t ^ 5) ^ 3 := Nat.pow_le_pow_left (by have := hpow 5; omega) 3
        _ = 8 * t ^ 15 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
    omega
  · rw [Fintype.card_fin]
    have hm : t ^ 19 ≤ 2 * ((t ^ 19 + 1) / 2) := by omega
    calc
      _ = Fintype.card C * t ^ 2 * (t ^ 19 * t ^ 19) := by ring
      _ ≤ Fintype.card C * t ^ 2 * (2 * ((t ^ 19 + 1) / 2) * (2 * ((t ^ 19 + 1) / 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm)
      _ = _ := by ring

end SixCycle
