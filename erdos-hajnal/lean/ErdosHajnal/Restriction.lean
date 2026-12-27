module

public import ErdosHajnal.Assignment
public import ErdosHajnal.Classes
public import ErdosHajnal.NineSets
public import ErdosHajnal.UnionBound

/-!
# From adjacency to restrictions on coordinates (Lemma 4.3)
-/

@[expose] public section

open Finset

namespace ErdosHajnal

variable {a : ℕ}

/-- The hypothesis of Lemma 4.3 on the set `U`: the vertices agree on `I`, and two vertices with
`S(x, y) = I ∪ J` for a nine-element set `J ⊆ A` are adjacent in `G₀`. -/
def Admissible (c : Choice a) (I A : Finset (Fin (dim a))) (U : Finset (Word (dim a) (len a))) :
    Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ I, x i = y i) ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ J ⊆ A, #J = 9 → agree x y = I ∪ J → (G₀ a c.f).Adj x y

open scoped Classical in
/-- The assignment for one set `S = I ∪ J` in `F`: among the vertices assigned `j`, the coordinates
in `J`, the images for the proper subsets of `S` and the other entries of `f_S(x)` leave at most `k`
values of `f_S(x)_j`. -/
theorem exists_assignment_one (ha : Large a) (c : Choice a) {I A J : Finset (Fin (dim a))}
    (hIA : Disjoint I A) (hI : #I ≤ 3 * a) {U : Finset (Word (dim a) (len a))}
    (hU : Admissible c I A U) (hJA : J ⊆ A) (hJ : #J = 9) {k : ℕ}
    (hk : q a ^ (2 * dim a - 1) < (k + 1) ^ (2 * dim a)) :
    ∃ τ : Word (dim a) (len a) → Fin (dim a), (∀ x, τ x ∉ I ∪ J) ∧
      ∀ j ∉ I ∪ J, ∀ y : Word (dim a) (len a), #((U.filter fun x => τ x = j ∧ (∀ i ∈ J, x i = y i) ∧
        (∀ R, R ⊂ I ∪ J → 9 ≤ #R → c.f.app R x = c.f.app R y) ∧
        ∀ i, i ≠ j → c.f.app (I ∪ J) x i = c.f.app (I ∪ J) y i).image
          fun x => c.f.app (I ∪ J) x j) ≤ k := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = I ∪ J := ⟨_, rfl⟩
  rw [← hS]
  have hScard : #S = #I + 9 := by
    rw [hS, card_union_of_disjoint (hIA.mono_right hJA), hJ]
  have hd := le_dim a
  have ha9 := ha.le (n := 9)
  let D := ↥Sᶜ
  have hDcard : Fintype.card D ≤ dim a := by
    rw [Fintype.card_coe]
    simpa using card_le_univ Sᶜ
  have : Nonempty D := by
    refine (card_pos.1 ?_).to_subtype
    rw [card_compl, Fintype.card_fin]
    omega
  -- the class of `x` and the tuples `(f_S(x)_i)`, `i ∉ S`, for this class
  let same (x y : Word (dim a) (len a)) : Prop := (∀ i ∈ J, x i = y i) ∧
    ∀ R, R ⊂ S → 9 ≤ #R → c.f.app R x = c.f.app R y
  have same_symm : ∀ {x y}, same x y → same y x := fun h =>
    ⟨fun i hi => (h.1 i hi).symm, fun R hR h9 => (h.2 R hR h9).symm⟩
  have same_trans : ∀ {x y z}, same x y → same y z → same x z := fun h h' =>
    ⟨fun i hi => (h.1 i hi).trans (h'.1 i hi), fun R hR h9 => (h.2 R hR h9).trans (h'.2 R hR h9)⟩
  let res (x : Word (dim a) (len a)) : D → ↥(box a) := fun i => c.f.app S x i
  let E (y : Word (dim a) (len a)) : Finset (D → ↥(box a)) := (U.filter fun x => same x y).image res
  have hE : ∀ {x y}, same x y → E x = E y := by
    intro x y hxy
    have h : (U.filter fun z => same z x) = U.filter fun z => same z y := filter_congr fun z _ =>
      ⟨fun h => same_trans h hxy, fun h => same_trans h (same_symm hxy)⟩
    simp only [E, h]
  -- adjacency in `G₀` rules out a common nonzero difference
  have hno : ∀ y, NoTranslates (E y) := by
    intro y u hu v hv w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hv
    obtain ⟨hxU, hx⟩ := mem_filter.1 hx
    obtain ⟨hxU', hx'⟩ := mem_filter.1 hx'
    have hxx := same_trans hx (same_symm hx')
    by_cases hw0 : w = 0
    · exact funext fun i => (Subtype.ext (sub_eq_zero.1 ((hw i).trans hw0))).symm
    exfalso
    have hw' : ∀ i ∉ S, (c.f.app S x' i : Fin (dim a ^ 9) → ℤ) - c.f.app S x i = w :=
      fun i hi => hw ⟨i, mem_compl.2 hi⟩
    have hag : agree x x' = S := by
      ext i
      refine ⟨fun hi => ?_, fun hi => mem_agree.2 ?_⟩
      · by_contra hiS
        refine hw0 ((hw' i hiS).symm.trans ?_)
        simp only [Maps.app, mem_agree.1 hi, sub_self]
      · rcases mem_union.1 (hS ▸ hi) with hi | hi
        · exact hU.1 x hxU x' hxU' i hi
        · exact hxx.1 i hi
    refine (hU.2 x hxU x' hxU' J hJA hJ (hag.trans hS)).2 ⟨?_, ?_, w, hw0, ?_⟩
    · rw [hag]; omega
    · rw [hag]; exact hxx.2
    · rw [hag]; exact hw'
  have hσ : ∀ E : Finset (D → ↥(box a)), ∃ σ : (D → ↥(box a)) → D, NoTranslates E →
      ∀ j z, #(line (E.filter fun u => σ u = j) j z) ≤ k := by
    intro E
    by_cases h : NoTranslates E
    · obtain ⟨σ, hσ⟩ := lemma_4_2 (by omega) (Nat.pow_pos (by omega)) hDcard hk E h
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ => Classical.arbitrary D, fun h' => absurd h' h⟩
  choose σ hσ using hσ
  refine ⟨fun x => σ (E x) (res x), fun x => mem_compl.1 (σ (E x) (res x)).2, fun j hj y => ?_⟩
  let j' : D := ⟨j, mem_compl.2 hj⟩
  refine (card_le_card (t := (line ((E y).filter fun u => σ (E y) u = j') j' (res y)).image
    fun u => u j') fun b hb => ?_).trans (card_image_le.trans (hσ (E y) (hno y) j' (res y)))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
  obtain ⟨hxU, h1, h2, h3, h4⟩ := mem_filter.1 hx
  have hxy : same x y := ⟨h2, h3⟩
  refine mem_image.2 ⟨res x, mem_filter.2 ⟨mem_filter.2 ⟨?_, ?_⟩, ?_⟩, rfl⟩
  · exact mem_image_of_mem res (mem_filter.2 ⟨hxU, hxy⟩)
  · rw [← hE hxy]; exact Subtype.ext h1
  · exact fun i hi => h4 i fun h => hi (Subtype.ext h)

/-! ### The random maps -/

/-- The slots of the random array: a pair `(|S|, K(S))`, a coordinate and an input. -/
abbrev Slot (a : ℕ) := (Fin (3 * a + 10) × Finset (Fin (dim a))) × Fin (dim a) × Fin (len a)

/-- An element of `Q`. -/
noncomputable def someVec (ha : 0 < a) : ↥(box a) := ⟨_, (box_nonempty ha).choose_spec⟩

/-- The choice given by the sets `K(S)` and an array. -/
noncomputable def ofArray (ha : 0 < a) (K : Finset (Fin (dim a)) → Finset (Fin (dim a)))
    (hK : ∀ S, 9 ≤ #S → K S ∈ S.powersetCard 9) (F : Slot a → ↥(box a)) : Choice a where
  K := K
  K_mem := hK
  g s T j u := if h : s < 3 * a + 10 then F ((⟨s, h⟩, T), j, u) else someVec ha

section Array

variable (ha : 0 < a) (K : Finset (Fin (dim a)) → Finset (Fin (dim a)))
  (hK : ∀ S, 9 ≤ #S → K S ∈ S.powersetCard 9)

/-- The nine-element subsets of `[d]`. -/
abbrev Nine (a : ℕ) := ↥((univ : Finset (Fin (dim a))).powersetCard 9)

/-- The tuple (4.2) for `S = I ∪ J`, where the `j`th entry of `f_S(x)` is omitted. -/
noncomputable def omitted (F : Slot a → ↥(box a)) (I J : Finset (Fin (dim a))) (j : Fin (dim a))
    (x : Word (dim a) (len a)) : Choice.Tuples (I ∪ J) := fun p i =>
  if p.1 = (#I + 9, J) ∧ i = j then someVec ha else (ofArray ha K hK F).tuple (I ∪ J) x p i

open scoped Classical in
/-- An injection of the possible tuples into a set with `n` elements. -/
noncomputable def code (n : ℕ) [NeZero n] (S : Finset (Fin (dim a))) : Choice.Tuples S → Fin n :=
  if h : Nonempty (Choice.Tuples S ↪ Fin n) then h.some else fun _ => 0

theorem code_injective {n : ℕ} [NeZero n] {S : Finset (Fin (dim a))}
    (h : Fintype.card (Choice.Tuples S) ≤ n) : Function.Injective (code n S) := by
  have h' : Nonempty (Choice.Tuples S ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  unfold code
  rw [dite_eq_left h']
  exact h'.some.injective

/-- For fixed `I, A, j`, the undetermined values are those of `f_S(x)_j` for `S = I ∪ J` in `F` with
`j ∉ S`. -/
noncomputable def scheme (n : ℕ) [NeZero n] : UnionBound.Scheme (Slot a) ↥(box a)
    (Finset (Fin (dim a)) × Finset (Fin (dim a)) × Fin (dim a)) (Nine a) (Fin (len a)) (Fin n)
    (Word (dim a) (len a)) where
  letter g x := x g.2.2
  active g J := Disjoint g.1 g.2.1 ∧ #g.1 ≤ 3 * a ∧ J.1 ∈ family K g.1 g.2.1 ∧ g.2.2 ∉ g.1 ∪ J.1
  slot g J u := ((Fin.ofNat (3 * a + 10) (#g.1 + 9), J.1), g.2.2, u)
  separate g J J' u u' h := by
    simp only [Prod.mk.injEq] at h
    exact ⟨Subtype.ext h.1.2, h.2.2⟩
  view F g J x := code n (g.1 ∪ J.1) (omitted ha K hK F g.1 J.1 g.2.2 x)
  invariant := by
    rintro ⟨I, A, j⟩ J x ⟨hIA, hI, hJ, -⟩ F F' h
    refine congrArg _ (funext fun p => funext fun i => ?_)
    unfold omitted
    split_ifs with hp
    · rfl
    obtain ⟨⟨s, T⟩, hsT⟩ := p
    obtain ⟨hs, hT⟩ := mem_product.1 hsT
    obtain ⟨hTS, hT9⟩ := mem_powersetCard.1 hT
    have hs' : s < 3 * a + 10 := by have := (mem_Icc.1 hs).2; simp only at this; omega
    simp only [Choice.tuple, ofArray, dite_eq_left hs']
    refine h _ ?_
    rintro ⟨J', u, ⟨-, -, hJ', -⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨he1, he2⟩, he3, -⟩ := he
    -- a nine-element subset of `I ∪ J` contained in `A` is equal to `J`
    obtain ⟨hJA, hJ9⟩ := mem_powersetCard.1 (mem_filter.1 hJ).1
    obtain ⟨hJA', hJ9'⟩ := mem_powersetCard.1 (mem_filter.1 hJ').1
    have hsub : J'.1 ⊆ J.1 := by
      intro i hi
      rcases mem_union.1 (hTS (he2 ▸ hi)) with h | h
      · exact absurd (hJA' hi) (disjoint_left.1 hIA h)
      · exact h
    have hJJ : J'.1 = J.1 := eq_of_subset_of_card_le hsub (by rw [hJ9, hJ9'])
    refine hp ⟨Prod.ext ?_ (he2.symm.trans hJJ), he3.symm⟩
    have hI' : #I ≤ 3 * a := hI
    have he1' := congrArg Fin.val he1
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at he1'
    exact he1'.symm

end Array

/-- **Lemma 4.3.** -/
theorem lemma_4_3 (ha : Large a) : ∃ c : Choice a, ∀ I A : Finset (Fin (dim a)), Disjoint I A →
    #I ≤ 3 * a → #A = a ^ 6 → ∀ U : Finset (Word (dim a) (len a)), Admissible c I A U →
    ∃ σ : Word (dim a) (len a) → Fin (dim a), (∀ x ∈ U, σ x ∉ I) ∧
      ∀ j, ∀ z : Word (dim a) (len a),
        #((U.filter fun x => σ x = j ∧ ∀ i ∈ A.erase j, x i = z i).image fun x => x j) < B a := by
  classical
  have ha0 := ha.pos
  have hq := q_pos ha0
  obtain ⟨K, hK, hfam⟩ := exists_K ha
  obtain ⟨k, hk, hk'⟩ := exists_root a (dim_pos ha0)
  -- the number of possible tuples
  let n := B a / q a
  have hqB : q a ≤ B a := by
    refine le_trans ?_ (images_lt ha).le
    exact Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hn0 : NeZero n := ⟨(Nat.div_pos hqB hq).ne'⟩
  have hn : n * q a ≤ B a := Nat.div_mul_le_self _ _
  have hne : Nonempty ↥(box a) := (box_nonempty ha0).to_subtype
  -- the choice of the maps
  obtain ⟨F, hF⟩ := UnionBound.uniformLists (scheme ha0 K hK n) (B a) (a ^ 36) k (by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun, card_box, card_powersetCard, card_univ]
    refine union_lt ha ?_ (Nat.choose_le_pow _ _) hn hk
    calc
      2 ^ dim a * (2 ^ dim a * dim a) ≤ 2 ^ dim a * (2 ^ dim a * 2 ^ dim a) := by
        gcongr; exact Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring)
  let c := ofArray ha0 K hK F
  refine ⟨c, fun I A hIA hI hA U hU => ?_⟩
  have hJ : ∀ J ∈ family K I A, (J ⊆ A ∧ #J = 9) ∧ K (I ∪ J) = J := fun J hJ =>
    ⟨mem_powersetCard.1 (mem_filter.1 hJ).1, (mem_filter.1 hJ).2⟩
  have hcard : ∀ J ∈ family K I A, #(I ∪ J) = #I + 9 := fun J h => by
    rw [card_union_of_disjoint (hIA.mono_right (hJ J h).1.1), (hJ J h).1.2]
  -- the assignments for the sets `S = I ∪ J` in `F`
  have hτ : ∀ J, ∃ τ : Word (dim a) (len a) → Fin (dim a), J ∈ family K I A →
      (∀ x, τ x ∉ I ∪ J) ∧ ∀ j ∉ I ∪ J, ∀ y : Word (dim a) (len a),
        #((U.filter fun x => τ x = j ∧ (∀ i ∈ J, x i = y i) ∧
          (∀ R, R ⊂ I ∪ J → 9 ≤ #R → c.f.app R x = c.f.app R y) ∧
          ∀ i, i ≠ j → c.f.app (I ∪ J) x i = c.f.app (I ∪ J) y i).image
            fun x => c.f.app (I ∪ J) x j) ≤ k := by
    intro J
    by_cases h : J ∈ family K I A
    · obtain ⟨τ, hτ⟩ := exists_assignment_one ha c hIA hI hU (hJ J h).1.1 (hJ J h).1.2 hk'
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨fun _ => ⟨0, dim_pos ha0⟩, fun h' => absurd h' h⟩
  choose τ hτ using hτ
  -- a coordinate assigned to `x` for at least `|F| / d ≥ a ^ 36` sets
  have hσ : ∀ x, ∃ j, a ^ 36 ≤ #((family K I A).filter fun J => τ J x = j) := by
    intro x
    have h := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := family K I A)
      (t := (univ : Finset (Fin (dim a)))) (f := fun J => τ J x) (n := a ^ 36)
      (fun _ _ => mem_univ _) ⟨⟨0, dim_pos ha0⟩, mem_univ _⟩ (by
        rw [card_univ, Fintype.card_fin]; exact hfam I A hIA hI hA)
    exact h.imp fun j hj => hj.2
  choose σ hσ using hσ
  refine ⟨σ, fun x _ hx => ?_, fun j z => ?_⟩
  · obtain ⟨J, hJx⟩ := card_pos.1 (lt_of_lt_of_le (Nat.pow_pos ha0) (hσ x))
    obtain ⟨hJF, he⟩ := mem_filter.1 hJx
    exact (hτ J hJF).1 x (he ▸ mem_union_left _ hx)
  -- the subsets of `Q` for the coordinate `j` and the values `z` on `A \ {j}`
  let sch := scheme ha0 K hK n
  let g : Finset (Fin (dim a)) × Finset (Fin (dim a)) × Fin (dim a) := (I, A, j)
  let L (J : Nine a) (ζ : Fin n) : Finset ↥(box a) := (U.filter fun x =>
    (J.1 ∈ family K I A ∧ τ J.1 x = j ∧ ∀ i ∈ A.erase j, x i = z i) ∧ sch.view F g J x = ζ).image
      fun x => c.f.app (I ∪ J.1) x j
  have hL : ∀ J ζ, #(L J ζ) ≤ k := by
    intro J ζ
    rcases (L J ζ).eq_empty_or_nonempty with h | ⟨b, hb⟩
    · rw [h]; exact Nat.zero_le _
    obtain ⟨y, hy, -⟩ := mem_image.1 hb
    obtain ⟨-, ⟨hJF, hyj, hyz⟩, hyζ⟩ := mem_filter.1 hy
    have hjS : j ∉ I ∪ J.1 := hyj ▸ (hτ J.1 hJF).1 y
    have hjJ : j ∉ J.1 := fun h => hjS (mem_union_right _ h)
    have hS9 : 9 ≤ #(I ∪ J.1) := by rw [hcard J.1 hJF]; omega
    have hS : #(I ∪ J.1) ≤ 3 * a + 9 := by rw [hcard J.1 hJF]; omega
    refine le_trans (card_le_card (image_subset_image fun x hx => ?_)) ((hτ J.1 hJF).2 j hjS y)
    obtain ⟨hxU, ⟨-, hxj, hxz⟩, hxζ⟩ := mem_filter.1 hx
    -- the omitted tuples of `x` and `y` coincide
    have hview : omitted ha0 K hK F I J.1 j x = omitted ha0 K hK F I J.1 j y := by
      refine code_injective (n := n) ?_ (hxζ.trans hyζ.symm)
      exact (Nat.le_div_iff_mul_le hq).2 (Choice.card_tuples ha hS).le
    have hent : ∀ R (hR : R ⊆ I ∪ J.1) (h9 : 9 ≤ #R), ∀ i, ¬ ((#R, K R) = (#I + 9, J.1) ∧ i = j) →
        c.f.app R x i = c.f.app R y i := by
      intro R hR h9 i hi
      have h : (if (#R, K R) = (#I + 9, J.1) ∧ i = j then someVec ha0 else c.f.app R x i) =
          if (#R, K R) = (#I + 9, J.1) ∧ i = j then someVec ha0 else c.f.app R y i :=
        congrFun (congrFun hview ⟨_, c.pair_mem hR h9 ((card_le_card hR).trans hS)⟩) i
      rwa [ite_eq_right hi, ite_eq_right hi] at h
    refine mem_filter.2
      ⟨hxU, hxj, fun i hi => ?_, fun R hR h9 => funext fun i => ?_, fun i hi => ?_⟩
    · have hi' : i ∈ A.erase j := mem_erase.2 ⟨fun h => hjJ (h ▸ hi), (hJ J.1 hJF).1.1 hi⟩
      exact (hxz i hi').trans (hyz i hi').symm
    · refine hent R hR.1 h9 i fun h => ?_
      have h1 := card_lt_card hR
      have h2 : #R = #I + 9 := congrArg Prod.fst h.1
      rw [hcard J.1 hJF] at h1
      omega
    · exact hent _ Subset.rfl hS9 i fun h => hi h.2
  obtain ⟨H, hH, hheavy⟩ := hF g L hL
  refine lt_of_le_of_lt (card_le_card fun u hu => ?_) hH
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hu
  obtain ⟨hxU, hxj, hxz⟩ := mem_filter.1 hx
  refine hheavy x
    ⟨(univ : Finset (Nine a)).filter fun J => J.1 ∈ family K I A ∧ τ J.1 x = j, ?_, ?_⟩
  · refine (hxj ▸ hσ x).trans ?_
    refine (card_le_card (t := ((univ : Finset (Nine a)).filter fun J => J.1 ∈ family K I A ∧
      τ J.1 x = j).image Subtype.val) fun J hJx => ?_).trans card_image_le
    obtain ⟨hJF, he⟩ := mem_filter.1 hJx
    exact mem_image.2 ⟨⟨J, mem_powersetCard.2 ⟨subset_univ _, (hJ J hJF).1.2⟩⟩,
      mem_filter.2 ⟨mem_univ _, hJF, he⟩, rfl⟩
  · intro J hJx
    obtain ⟨-, hJF, he⟩ := mem_filter.1 hJx
    refine ⟨⟨hIA, hI, hJF, (he ▸ (hτ J.1 hJF).1 x : j ∉ I ∪ J.1)⟩, ?_⟩
    have hval : F (sch.slot g J (sch.letter g x)) = c.f.app (I ∪ J.1) x j := by
      have hlt : #(I ∪ J.1) < 3 * a + 10 := by rw [hcard J.1 hJF]; omega
      simp only [c, Maps.app, Choice.f, ofArray, dite_eq_left hlt]
      refine congrArg F (Prod.ext (Prod.ext (Fin.ext ?_) (hJ J.1 hJF).2.symm) rfl)
      change (#I + 9) % (3 * a + 10) = #(I ∪ J.1)
      rw [hcard J.1 hJF, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    exact mem_image.2 ⟨x, mem_filter.2 ⟨hxU, ⟨hJF, he, hxz⟩, rfl⟩, rfl⟩

end ErdosHajnal
