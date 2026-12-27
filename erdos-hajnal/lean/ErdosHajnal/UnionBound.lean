module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring

/-!
# The union bound in the proof of Lemma 4.3

The values of the random maps form an array `f : Ω → Q`. A certificate consists of the choices over
which the union bound is taken: the sets `I, A` and the coordinate `j`, the subsets of `Q`, the `B`
vertices and the sets `S` used for each vertex. It names distinct slots of the array whose values
have to lie in subsets of `Q` with at most `k` elements, which are determined by the rest of the
array. These are the membership conditions of the paper.

The paper bounds the probability that all these conditions hold and sums over the choices. Here the
arrays are counted: if there are fewer than `(|Q| / k) ^ |P|` certificates, where `P` indexes the
slots, then some array satisfies the conditions of none of them.
-/

@[expose] public section

namespace ErdosHajnal
namespace UnionBound

open Function Fintype

variable {Ω Q C P : Type*}

/-- The position of an element in a set with at most `k` elements. -/
private noncomputable def rank {k : ℕ} (s : Finset Q) (hs : s.card ≤ k) (v : Q)
    (hv : v ∈ s) : Fin k :=
  Fin.castLE hs (s.equivFin ⟨v, hv⟩)

private theorem rank_injective {k : ℕ} {s t : Finset Q} (e : s = t)
    {hs : s.card ≤ k} {ht : t.card ≤ k} {v u : Q} {hv : v ∈ s} {hu : u ∈ t}
    (h : rank s hs v hv = rank t ht u hu) : v = u := by
  subst t
  have hvu := congrArg Fin.val h
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext hvu))

/-- The array `f` satisfies the membership conditions of the certificate `c`: the values at the
distinct slots `pos c p` lie in the sets `guess c f p`, which have at most `k` elements and do not
depend on the values at these slots. -/
def Predicts (k : ℕ) (pos : C → P → Ω) (guess : C → (Ω → Q) → P → Finset Q)
    (f : Ω → Q) (c : C) : Prop :=
  Injective (pos c) ∧
  (∀ g : Ω → Q, (∀ i, (¬ ∃ p, pos c p = i) → f i = g i) → guess c f = guess c g) ∧
  (∀ p, (guess c f p).card ≤ k) ∧
  (∀ p, f (pos c p) ∈ guess c f p)

/-- If there are fewer than `(|Q| / k) ^ |P|` certificates, then some array satisfies the conditions
of none of them. Otherwise replace the values at the slots of a certificate by arbitrary ones. The
new array, the certificate and the positions of the old values in their sets determine the old array
and the new values, and there are too few such triples. -/
theorem exists_avoiding [Fintype Ω] [Fintype P] [Fintype C] [Fintype Q] [Nonempty Q]
    (k : ℕ) (pos : C → P → Ω) (guess : C → (Ω → Q) → P → Finset Q)
    (cost : card C * k ^ card P < card Q ^ card P) :
    ∃ f : Ω → Q, ∀ c, ¬ Predicts k pos guess f c := by
  classical
  by_contra h
  have hall : ∀ f : Ω → Q, ∃ c, Predicts k pos guess f c := by
    intro f
    by_contra hbad
    exact h ⟨f, fun c hc => hbad ⟨c, hc⟩⟩
  let cert := fun f => (hall f).choose
  have ok : ∀ f, Predicts k pos guess f (cert f) := fun f => (hall f).choose_spec
  let ranks := fun (f : Ω → Q) (p : P) =>
    rank (guess (cert f) f p) ((ok f).2.2.1 p) (f (pos (cert f) p)) ((ok f).2.2.2 p)
  let encode : ((Ω → Q) × (P → Q)) → ((Ω → Q) × (C × (P → Fin k))) :=
    fun t => (extend (pos (cert t.1)) t.2 t.1, cert t.1, ranks t.1)
  have hinj : Injective encode := by
    rintro ⟨f, a⟩ ⟨g, b⟩ hfg
    have e : extend (pos (cert f)) a f = extend (pos (cert g)) b g := congrArg Prod.fst hfg
    have ec : cert f = cert g := congrArg (fun t => t.2.1) hfg
    have er : ranks f = ranks g := congrArg (fun t => t.2.2) hfg
    rw [← ec] at e
    have outside : ∀ i, (¬ ∃ p, pos (cert f) p = i) → f i = g i := by
      intro i hi
      simpa only [extend_apply' _ _ _ hi] using congrFun e i
    have same : guess (cert f) f = guess (cert g) g :=
      ((ok f).2.1 g outside).trans (congrArg (fun c => guess c g) ec)
    apply Prod.ext
    · funext i
      by_cases hi : ∃ p, pos (cert f) p = i
      · obtain ⟨p, rfl⟩ := hi
        have hval : f (pos (cert f) p) = g (pos (cert g) p) :=
          rank_injective (congrFun same p) (congrFun er p)
        rw [← ec] at hval
        exact hval
      · exact outside i hi
    · funext p
      simpa only [(ok f).1.extend_apply] using congrFun e (pos (cert f) p)
  have hle := card_le_of_injective encode hinj
  have hlt : card ((Ω → Q) × (C × (P → Fin k))) < card ((Ω → Q) × (P → Q)) := by
    rw [card_prod, card_prod, card_prod, card_fun (α := P) (β := Fin k), card_fin,
      card_fun (α := P) (β := Q)]
    exact Nat.mul_lt_mul_of_pos_left cost card_pos
  exact (Nat.not_le_of_lt hlt) hle

variable {G I X Z W : Type*}

/-- The setting of the union bound. In the application, a group `g` is a triple `(I, A, j)` and an
index `i` is a nine-element set `J`. It is active if `I` and `A` are disjoint, `#I ≤ 3 * a`, the set
`S = I ∪ J` is in `F` and `j ∉ S`. A word `w` is a vertex `x` with the letter `x j`. The slot of
`g`, `i` and a letter `u` contains the value of `f_S(x)_j` for `x j = u`, and `view f g i w` stands
for the remaining entries of (4.2), which do not depend on the values at the active slots. -/
structure Scheme (Ω Q G I X Z W : Type*) where
  letter : G → W → X
  active : G → I → Prop
  slot : G → I → X → Ω
  separate : ∀ g i j x y, slot g i x = slot g j y → i = j ∧ x = y
  view : (Ω → Q) → G → I → W → Z
  invariant : ∀ g i w, active g i → ∀ f f' : Ω → Q,
    (∀ a, (¬ ∃ j x, active g j ∧ slot g j x = a) → f a = f' a) →
    view f g i w = view f' g i w

variable (d : Scheme Ω Q G I X Z W)

/-- At least `M` membership conditions `f_S(x)_j ∈ L` hold for the vertex `w`. -/
def Heavy (M : ℕ) (f : Ω → Q) (g : G) (L : I → Z → Finset Q) (w : W) : Prop :=
  ∃ s : Finset I, M ≤ s.card ∧ ∀ i ∈ s,
    d.active g i ∧ f (d.slot g i (d.letter g w)) ∈ L i (d.view f g i w)

/-- For every group and all subsets of `Q` with at most `k` elements, the vertices with at least `M`
membership conditions have fewer than `B` letters, that is, values of `x j`. -/
def Uniform (B M k : ℕ) (f : Ω → Q) : Prop :=
  ∀ g (L : I → Z → Finset Q), (∀ i z, (L i z).card ≤ k) →
    ∃ H : Finset X, H.card < B ∧ ∀ w, Heavy d M f g L w → d.letter g w ∈ H

private abbrev Pick (A : Type*) (m : ℕ) := {s : Finset A // s.card = m}

private noncomputable def pick {m : ℕ} (s : Pick I m) (j : Fin m) : I :=
  ((Finset.equivFinOfCardEq s.2).symm j).val

private theorem pick_mem {m : ℕ} (s : Pick I m) (j : Fin m) : pick s j ∈ s.1 :=
  ((Finset.equivFinOfCardEq s.2).symm j).property

private theorem pick_inj {m : ℕ} (s : Pick I m) : Injective (pick s) := by
  intro i j h
  exact (Finset.equivFinOfCardEq s.2).symm.injective (Subtype.ext h)

/-- If the letters of the words with the property `p` are not contained in a set with fewer than `B`
elements, then there are `B` such words with distinct letters. -/
private theorem rows [Fintype W] (B : ℕ) (x : W → X) (p : W → Prop)
    (h : ¬ ∃ H : Finset X, H.card < B ∧ ∀ w, p w → x w ∈ H) :
    ∃ r : Fin B → W, Injective (fun b => x (r b)) ∧ ∀ b, p (r b) := by
  classical
  let A := Finset.univ.filter p
  have hB : B ≤ (A.image x).card := by
    by_contra! hlt
    exact h ⟨A.image x, hlt, fun w hw =>
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
  obtain ⟨t, ht, htB⟩ := Finset.exists_subset_card_eq hB
  let T : Pick X B := ⟨t, htB⟩
  have exists_row : ∀ b, ∃ w, w ∈ A ∧ x w = pick T b :=
    fun b => Finset.mem_image.mp (ht (pick_mem T b))
  let r := fun b => (exists_row b).choose
  have hr : ∀ b, r b ∈ A ∧ x (r b) = pick T b := fun b => (exists_row b).choose_spec
  refine ⟨r, ?_, fun b => (Finset.mem_filter.mp (hr b).1).2⟩
  exact fun a b e => pick_inj T (((hr a).2.symm.trans e).trans (hr b).2)

/-- A certificate consists of a group, all the subsets of `Q`, `B` vertices and `M` indices for each
of them. -/
private abbrev Cert (G I Z Q W : Type*) (B M : ℕ) :=
  G × (I → Z → Finset Q) × (Fin B → W) × (Fin B → Pick I M)

variable {B M k : ℕ}

private noncomputable def address (c : Cert G I Z Q W B M) (p : Fin B × Fin M) : Ω :=
  d.slot c.1 (pick (c.2.2.2 p.1) p.2) (d.letter c.1 (c.2.2.1 p.1))

private noncomputable def answer (c : Cert G I Z Q W B M) (f : Ω → Q)
    (p : Fin B × Fin M) : Finset Q :=
  let i := pick (c.2.2.2 p.1) p.2
  c.2.1 i (d.view f c.1 i (c.2.2.1 p.1))

private theorem uniform_of_avoiding [Fintype W] (f : Ω → Q)
    (ha : ∀ c : Cert G I Z Q W B M, ¬ Predicts k (address d) (answer d) f c) :
    Uniform d B M k f := by
  intro g L hL
  by_contra h
  obtain ⟨r, hr, hp⟩ := rows B (d.letter g) (Heavy d M f g L) h
  have some_hits : ∀ b : Fin B, ∃ s : Pick I M, ∀ i ∈ s.1,
      d.active g i ∧ f (d.slot g i (d.letter g (r b))) ∈ L i (d.view f g i (r b)) := by
    intro b
    obtain ⟨s, hs, hits⟩ := hp b
    obtain ⟨t, ht, htM⟩ := Finset.exists_subset_card_eq hs
    exact ⟨⟨t, htM⟩, fun i hi => hits i (ht hi)⟩
  let S := fun b => (some_hits b).choose
  have hits := fun b u => (some_hits b).choose_spec (pick (S b) u) (pick_mem (S b) u)
  apply ha (g, L, r, S)
  refine ⟨?_, ?_, fun _ => hL _ _, fun p => (hits p.1 p.2).2⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ heq
    obtain ⟨hindex, hletter⟩ :=
      d.separate g (pick (S a) i) (pick (S b) j) (d.letter g (r a)) (d.letter g (r b)) heq
    have hab : a = b := hr hletter
    subst b
    exact Prod.ext rfl (pick_inj (S a) hindex)
  · intro f' hf'
    funext p
    refine congrArg (L (pick (S p.1) p.2)) (d.invariant g _ (r p.1)
      (hits p.1 p.2).1 f f' ?_)
    intro a hno
    apply hf' a
    rintro ⟨q, e⟩
    exact hno ⟨pick (S q.1) q.2, d.letter g (r q.1), (hits q.1 q.2).1, e⟩

/-- **The union bound.** If the number of certificates times `k ^ (B * M)` is less than
`|Q| ^ (B * M)`, then some array satisfies `Uniform`. The subsets of `Q` in this property may depend
on the array. -/
theorem uniformLists [Fintype Ω] [Fintype Q] [Nonempty Q] [Fintype G] [Fintype I]
    [Fintype W] [Fintype Z] (B M k : ℕ)
    (cost : card G * (((2 ^ card Q) ^ card Z) ^ card I *
      (card W ^ B * ((2 ^ card I) ^ B))) * k ^ (B * M) < card Q ^ (B * M)) :
    ∃ f : Ω → Q, Uniform d B M k f := by
  classical
  have hcost : card (Cert G I Z Q W B M) * k ^ card (Fin B × Fin M) <
      card Q ^ card (Fin B × Fin M) := by
    have hle : card (Pick I M) ≤ 2 ^ card I := by
      rw [← card_finset]
      exact card_subtype_le _
    simp only [Cert, card_prod, card_fun, card_fin, card_finset]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle B))))) cost
  obtain ⟨f, ha⟩ := exists_avoiding k (address d) (answer d) hcost
  exact ⟨f, uniform_of_avoiding d f ha⟩

end UnionBound
end ErdosHajnal
