module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Ring

/-!
# Simultaneous short-list estimates

A finite counting proof of the uniform list lemma. A certificate identifies
some entries of an array. The lists used to predict those entries must be
readable from the rest of the array. To count successful predictions, record
the ranks of the true entries on their lists and overwrite the entries with
arbitrary data. This gives an injection and handles all certificates at once.

The final theorem allows the lists to be chosen *after* the array.
-/

@[expose] public section

namespace LongHoles
namespace Lists

open Function Fintype

variable {Ω Q C P : Type*}

/-- The index of a member of a short list, padded to a fixed range. -/
private noncomputable def rank {k : ℕ} (s : Finset Q) (hs : s.card ≤ k) (v : Q)
    (hv : v ∈ s) : Fin k :=
  Fin.castLE hs (s.equivFin ⟨v, hv⟩)

private theorem rank_injective {k : ℕ} {s t : Finset Q} (e : s = t)
    {hs : s.card ≤ k} {ht : t.card ≤ k} {v u : Q} {hv : v ∈ s} {hu : u ∈ t}
    (h : rank s hs v hv = rank t ht u hu) : v = u := by
  subst t
  have hvu := congrArg Fin.val h
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext hvu))

/-- A certificate for an array predicts distinct slots. Its lists are
unchanged by arbitrary replacements at those slots. -/
def Predicts (k : ℕ) (pos : C → P → Ω) (guess : C → (Ω → Q) → P → Finset Q)
    (f : Ω → Q) (c : C) : Prop :=
  Injective (pos c) ∧
  (∀ g : Ω → Q, (∀ i, (¬ ∃ p, pos c p = i) → f i = g i) → guess c f = guess c g) ∧
  (∀ p, (guess c f p).card ≤ k) ∧
  (∀ p, f (pos c p) ∈ guess c f p)

/-- Compression: if the certificates together with the ranks cost less than
the slots they predict, some array admits no certificate. -/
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

/-- A group is a pair consisting of a level and a column. The active indices
in that group describe the agreement sets. An array entry is addressed by
the group, an active index and a letter of the column. No information from
the group's active entries is used to compute its observations. -/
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

/-- A word hits at least M of the short lists in a group. -/
def Heavy (M : ℕ) (f : Ω → Q) (g : G) (L : I → Z → Finset Q) (w : W) : Prop :=
  ∃ s : Finset I, M ≤ s.card ∧ ∀ i ∈ s,
    d.active g i ∧ f (d.slot g i (d.letter g w)) ∈ L i (d.view f g i w)

/-- Every family of short lists has fewer than B heavy column letters. -/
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

/-- Extract B rows with distinct column letters, or bound the exceptional set. -/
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

/-- A certificate consists of the chosen group, all numerical lists, the
table of words, and M selected hits in each row. -/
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

/-- Uniform list lemma. The sole numerical condition is a bound on the
number of certificates times the number of stored ranks. The list family
may depend on the entire chosen array and on any extra fixed parameters. -/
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



variable {ι α : Type*}

/-- The short-list conclusion in the word construction. The agreement set
S may be any subset of the specified size avoiding j. The predictor is
allowed to depend on the word only through the smaller sets' outputs and
the other outputs for S. -/
def WordUniform (B M k sMax : ℕ) (f : Set ι → ι → α → Q) : Prop :=
  ∀ (s : ℕ), s ≤ sMax → ∀ (j : ι) (L : Set ι → (ι → α) → Finset Q),
    (∀ S x, (L S x).card ≤ k) →
    (∀ S : Set ι, S.ncard = s → j ∉ S → ∀ x y : ι → α,
      (∀ T ⊂ S, ∀ i ∉ T, f T i (x i) = f T i (y i)) →
      (∀ i ∉ S, i ≠ j → f S i (x i) = f S i (y i)) → L S x = L S y) →
    ∃ H : Finset α, H.card < B ∧ ∀ (x : ι → α) (t : Finset (Set ι)), M ≤ t.card →
      (∀ S ∈ t, S.ncard = s ∧ j ∉ S ∧ f S j (x j) ∈ L S x) → x j ∈ H

/-- Fixing side data separately for each list family incurs no union bound.
In the application the side data fix the letters on a common coordinate set. -/
theorem WordUniform.withExtras {sMax : ℕ} {f : Set ι → ι → α → Q}
    (h : WordUniform B M k sMax f) (s : ℕ) (hs : s ≤ sMax) (j : ι)
    {δ : Type*} (L : δ → Set ι → (ι → α) → Finset Q)
    (len : ∀ a S x, (L a S x).card ≤ k)
    (agree : ∀ a (S : Set ι), S.ncard = s → j ∉ S → ∀ x y : ι → α,
      (∀ T ⊂ S, ∀ i ∉ T, f T i (x i) = f T i (y i)) →
      (∀ i ∉ S, i ≠ j → f S i (x i) = f S i (y i)) → L a S x = L a S y) :
    ∃ H : δ → Finset α, ∀ a, (H a).card < B ∧ ∀ (x : ι → α) (t : Finset (Set ι)),
      M ≤ t.card →
      (∀ S ∈ t, S.ncard = s ∧ j ∉ S ∧ f S j (x j) ∈ L a S x) → x j ∈ H a :=
  ⟨fun a => (h s hs j (L a) (len a) (agree a)).choose,
    fun a => (h s hs j (L a) (len a) (agree a)).choose_spec⟩

section Words

variable [Fintype ι] {sMax : ℕ}

/-- There are at most 2^sMax subsets to encode. We keep an extra dummy
position to use the same length L as for the collision argument. -/
private noncomputable def label (S : Set ι) (h : S.ncard ≤ sMax) :
    (Set.powerset S) ↪ Fin (2 ^ sMax + 1) := by
  classical
  have size : card (Set.powerset S) ≤ 2 ^ sMax + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_powerset]
    exact Nat.le_succ_of_le (Nat.pow_le_pow_right (by decide) h)
  exact (equivFin _).toEmbedding.trans (Fin.castLEEmb size)

private abbrev Raw (ι α : Type*) := Set ι × ι × α
private abbrev Data (sMax : ℕ) (ι Q : Type*) := Fin (2 ^ sMax + 1) → ι → Q

/-- Pad the observation, hiding exactly the output we are trying to predict.
Unused proper subsets and coordinates can remain visible: they have no
effect on the list. -/
private noncomputable def observe (sMax : ℕ) (q₀ : Q)
    (f : Raw ι α → Q) (S : Set ι) (j : ι) (x : ι → α) : Data sMax ι Q := by
  classical
  exact if hs : S.ncard ≤ sMax then
    extend (label S hs)
      (fun T i => if T.val = S ∧ i = j then q₀ else f (T.val, i, x i))
      (fun _ _ => q₀)
  else fun _ _ => q₀

private theorem observe_at (q₀ : Q) (f : Raw ι α → Q) (S : Set ι) (j : ι) (x : ι → α)
    (hs : S.ncard ≤ sMax) (T : Set ι) (ht : T ⊆ S) (i : ι) (hne : ¬ (T = S ∧ i = j)) :
    observe sMax q₀ f S j x (label S hs ⟨T, ht⟩) i = f (T, i, x i) := by
  classical
  rw [observe, dite_eq_left hs, (label S hs).injective.extend_apply]
  exact ite_eq_right hne

private noncomputable def wordScheme (ι α : Type*) [Fintype ι] (q₀ : Q) (sMax : ℕ) :
    Scheme (Raw ι α) Q (Fin (sMax+1) × ι) (Set ι) α (Data sMax ι Q) (ι → α) where
  letter g x := x g.2
  active g S := S.ncard = g.1.val ∧ g.2 ∉ S
  slot g S v := (S, g.2, v)
  separate _ _ _ _ _ e := ⟨(Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).2⟩
  view f g S x := observe sMax q₀ f S g.2 x
  invariant := by
    classical
    intro g S x hS f f' he
    have hs : S.ncard ≤ sMax := hS.1.trans_le (Nat.le_of_lt_succ g.1.isLt)
    rw [observe, observe, dite_eq_left hs, dite_eq_left hs]
    apply congrArg (fun h => extend (label S hs) h (fun _ _ => q₀))
    funext T i
    by_cases hij : T.val = S ∧ i = g.2
    · rw [ite_eq_left hij, ite_eq_left hij]
    · rw [ite_eq_right hij, ite_eq_right hij]
      apply he
      rintro ⟨A, v, ha, e⟩
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      have hT : T.val = S := Set.eq_of_subset_of_ncard_le T.property (le_of_eq (hS.1.trans ha.1.symm))
      exact hij ⟨hT, (Prod.mk.inj e').1.symm⟩

private theorem uniform_words (q₀ : Q) (f : Raw ι α → Q)
    (hu : Uniform (wordScheme ι α q₀ sMax) B M k f) :
    WordUniform B M k sMax (fun S j v => f (S, j, v)) := by
  classical
  intro s hs j L hlen hagree
  let g : Fin (sMax+1) × ι := (⟨s, Nat.lt_succ_of_le hs⟩, j)
  let obs (S : Set ι) := observe sMax q₀ f S j
  let L' (S : Set ι) := extend (obs S) (L S) (fun _ => ∅)
  have hlen' (S z) : (L' S z).card ≤ k := by
    rw [show L' S z = _ from extend_def _ _ _ _]
    split
    · exact hlen _ _
    · exact Nat.zero_le _
  obtain ⟨H, hH, he⟩ := hu g L' hlen'
  refine ⟨H, hH, ?_⟩
  intro x t hM ht
  apply he x
  refine ⟨t, hM, ?_⟩
  intro S hS
  obtain ⟨hc, hj, hit⟩ := ht S hS
  refine ⟨⟨hc, hj⟩, ?_⟩
  have hfac : FactorsThrough (L S) (obs S) := by
    intro y z hyz
    have read (T : Set ι) (hT : T ⊆ S) (i : ι) (hi : ¬ (T = S ∧ i = j)) :
        f (T, i, y i) = f (T, i, z i) := by
      have hmax : S.ncard ≤ sMax := hc.trans_le hs
      rw [← observe_at q₀ f S j y hmax T hT i hi,
        ← observe_at q₀ f S j z hmax T hT i hi]
      exact congrFun (congrFun hyz _) _
    apply hagree S hc hj y z
    · intro T hT i _
      exact read T hT.1 i (fun h => hT.ne h.1)
    · intro i _ hi
      exact read S (Set.Subset.rfl) i (fun h => hi h.2)
  change f (S, j, x j) ∈ extend (obs S) (L S) (fun _ => ∅) (obs S x)
  rw [hfac.extend_apply]
  exact hit

/-- The exact cardinality inequality required for the word construction. -/
def WordCost (sMax d m q B M k : ℕ) : Prop :=
  ((sMax + 1) * d) * (((2 ^ q) ^ (q ^ (d * (2 ^ sMax + 1)))) ^ (2 ^ d) *
      ((m ^ d) ^ B * ((2 ^ (2 ^ d)) ^ B))) * k ^ (B * M) < q ^ (B * M)

theorem wordUniform_of_cost [Fintype α] [Fintype Q] [Nonempty Q]
    (cost : WordCost sMax (card ι) (card α) (card Q) B M k) :
    ∃ f : Set ι → ι → α → Q, WordUniform B M k sMax f := by
  classical
  let q₀ : Q := Classical.choice inferInstance
  obtain ⟨f, hf⟩ := uniformLists (wordScheme ι α q₀ sMax) B M k (by
    simp only [Data, card_prod, card_fun, card_set, card_fin,
      ← Nat.pow_mul (card Q) (card ι) (2 ^ sMax + 1)]
    exact cost)
  exact ⟨_, uniform_words q₀ f hf⟩

end Words

section Arithmetic

/-- Count certificates using q^(L+1) ≤ B. Here e bounds the number of
indices in a group and g is the number of groups. -/
theorem certificate_lt {q m g e L d B : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hB : q ^ (L + 1) ≤ B) (hm : g * 2 ^ (2 * e) < m) :
    g * (((2 ^ q) ^ (q ^ L)) ^ e * ((m ^ d) ^ B * ((2 ^ e) ^ B))) <
      m ^ (d * B + d * B) := by
  have hB₀ : 0 < B := Nat.lt_of_lt_of_le (Nat.pow_pos hq) hB
  have hm₀ : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  have hlists : ((2 ^ q) ^ (q ^ L)) ^ e ≤ (2 ^ e) ^ B := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [← Nat.mul_assoc, Nat.mul_comm _ e]
    apply Nat.mul_le_mul_left
    rwa [← Nat.pow_succ']
  have hsmall : g * ((2 ^ e) ^ B * (2 ^ e) ^ B) < m ^ (d * B) := by
    calc
      _ = g * (2 ^ (2 * e)) ^ B := by
        rw [two_mul, Nat.pow_add, Nat.mul_pow]
      _ ≤ (g * 2 ^ (2 * e)) ^ B := by
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow hB₀.ne' _)
      _ < m ^ B := Nat.pow_lt_pow_left hm hB₀.ne'
      _ ≤ m ^ (d * B) := Nat.pow_le_pow_right hm₀ (Nat.le_mul_of_pos_left B hd)
  calc
    _ ≤ g * ((2 ^ e) ^ B * ((m ^ d) ^ B * ((2 ^ e) ^ B))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlists)
    _ = g * ((2 ^ e) ^ B * (2 ^ e) ^ B) * m ^ (d * B) := by
      rw [Nat.pow_mul m]
      ring
    _ < m ^ (d * B) * m ^ (d * B) :=
      Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos hm₀)
    _ = _ := (Nat.pow_add _ _ _).symm

/-- The discarded digits free two full tables' worth of information. -/
private theorem rank_saving {r d : ℕ} (B : ℕ) (hdvd : 2 * d ∣ r) :
    ((r ^ r) ^ (d ^ 3)) ^ (d * B + d * B) *
      (r ^ (r - r / (2 * d))) ^ (B * (4 * d ^ 5)) =
      (r ^ r) ^ (B * (4 * d ^ 5)) := by
  have hexp : r * d ^ 3 * (d * B + d * B) =
      r / (2 * d) * (B * (4 * d ^ 5)) := by
    calc
      _ = (r / (2 * d) * (2 * d)) * d ^ 3 * (d * B + d * B) := by
        rw [Nat.div_mul_cancel hdvd]
      _ = _ := by ring
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.mul_assoc, hexp, Nat.pow_mul r (r / (2 * d)),
    ← Nat.mul_pow, ← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self _ _)]

theorem wordCost_of_powers {sMax B d r : ℕ}
    (hd : 0 < d) (hr : 0 < r) (hdvd : 2 * d ∣ r)
    (hB : (r ^ r) ^ (d * (2 ^ sMax + 1) + 1) ≤ B)
    (hm : ((sMax + 1) * d) * 2 ^ (2 * 2 ^ d) < (r ^ r) ^ (d ^ 3)) :
    WordCost sMax d ((r ^ r) ^ (d ^ 3)) (r ^ r) B (4 * d ^ 5) (r ^ (r - r / (2 * d))) := by
  unfold WordCost
  exact (Nat.mul_lt_mul_of_pos_right (certificate_lt hd (Nat.pow_pos hr) hB hm)
    (Nat.pow_pos (Nat.pow_pos hr))).trans_eq (rank_saving B hdvd)

/-- Uniform lists for all words and all groups in the construction. -/
theorem wordUniformMaps [Fintype ι] [Fintype α] [Fintype Q] (sMax B d r : ℕ)
    (hd : 0 < d) (hr : 0 < r) (hdvd : 2 * d ∣ r)
    (hB : (r ^ r) ^ (d * (2 ^ sMax + 1) + 1) ≤ B)
    (hm : ((sMax + 1) * d) * 2 ^ (2 * 2 ^ d) < (r ^ r) ^ (d ^ 3))
    (hi : card ι = d) (hα : card α = (r ^ r) ^ (d ^ 3)) (hQ : card Q = r ^ r) :
    ∃ f : Set ι → ι → α → Q, WordUniform B (4 * d ^ 5) (r ^ (r - r / (2 * d))) sMax f := by
  have : Nonempty Q := card_pos_iff.mp (hQ.symm ▸ Nat.pow_pos hr)
  apply wordUniform_of_cost
  rw [hi, hα, hQ]
  exact wordCost_of_powers hd hr hdvd hB hm

end Arithmetic

end Lists
end LongHoles
