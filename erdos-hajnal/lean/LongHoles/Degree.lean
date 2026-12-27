module

public import LongHoles.Conditioning
public import LongHoles.Collision
public import LongHoles.Fibres
public import LongHoles.Frequent
public import LongHoles.Groups

/-!
# Large sets of words contain a vertex of high degree

The proof has four steps: fix the frequent letters, compare every word with a representative of its
group, predict a letter in every block, and count the words read from both sides.
-/

@[expose] public section

namespace LongHoles.Nine

open Finset Function
open scoped Classical

variable {d s m p r ρ b B M k t a : ℕ}

/-! ### Predicting a letter -/

section Letters

variable {V : Type*} {g : Maps d s m p r} {I : Finset (Fin d)}

/-- All values with a key in `I ∪ J` except the hidden one. -/
private def key (g : Maps d s m p r) (I : Finset (Fin d)) (j : Fin d) (J : Key d)
    (x : Fin d → Fin m) :=
  fun c : {c : Key d × Fin (s + 1) × Fin d // c.1.1 ⊆ I ∪ J.1 ∧ ¬ Hidden s I j J c.1 c.2.1 c.2.2} =>
    g c.1.1 c.1.2.1 c.1.2.2 (x c.1.2.2)

private theorem key_eq {j : Fin d} {J : Key d} {x y : Fin d → Fin m} :
    key g I j J x = key g I j J y ↔ ∀ K : Key d, K.1 ⊆ I ∪ J.1 → ∀ i l,
      ¬ Hidden s I j J K i l → g K i l (x l) = g K i l (y l) :=
  ⟨fun h K hK i l hn => congrFun h ⟨(K, i, l), hK, hn⟩,
    fun h => funext fun c => h c.1.1 c.2.1 c.1.2.1 c.1.2.2 c.2.2⟩

private noncomputable def byKey {Z Q : Type*} (valid : V → Prop) (f : V → Z)
    (h : V → Finset Q) (z : Z) : Finset Q :=
  if hz : ∃ v, valid v ∧ f v = z then h hz.choose else ∅

private theorem byKey_card {Z Q : Type*} {n : ℕ} (valid : V → Prop) (f : V → Z)
    (h : V → Finset Q) (hn : ∀ v, valid v → #(h v) ≤ n) (z : Z) : #(byKey valid f h z) ≤ n := by
  unfold byKey
  split
  next hex => exact hn _ hex.choose_spec.1
  next => simp

private theorem byKey_spec {Z Q : Type*} (valid : V → Prop) (f : V → Z)
    (h : V → Finset Q) (v : V) (hv : valid v)
    (hc : ∀ w, valid w → f w = f v → h w = h v) : byKey valid f h (f v) = h v := by
  have hex : ∃ w, valid w ∧ f w = f v := ⟨v, hv, rfl⟩
  rw [byKey, dite_eq_left hex]
  exact hc _ hex.choose_spec.1 hex.choose_spec.2

/-- If every good word has the same values as the representative of its group, then in every block
one of its letters is contained in a short list that depends on the other letters of the block. -/
theorem exists_letters {good : Finset V} {word : V → Fin d → Fin m} {o : Fin p → Fin r}
    (hρ : s.choose 9 ≤ ρ) (hu : KeyUniform B M b g) (h : #I + 9 ≤ s) (hsd : s < d)
    (𝒜 : Finset (Finset (Fin d)))
    (hsub : ∀ A ∈ 𝒜, A ⊆ Iᶜ) (hbig : ∀ A ∈ 𝒜, d * M < (#A).choose 9)
    (hproj : ∀ J : Key d, Fintype.card (Proj d p r (pivot (I := I) h hsd J)) <
      b ^ Fintype.card (Out I J))
    (rep : ∀ J : Key d, Data d s m p r ρ J × Proj d p r (pivot (I := I) h hsd J) → V)
    (hrep : ∀ x ∈ good, ∀ J ∈ univ.filter (fun J : Key d => Disjoint J.1 I),
      value g I J (word x) = value g I J (word (rep J (data g I J hρ o h (word x),
        proj g J h hsd (word x))))) :
    ∃ H : ∀ A : Finset (Fin d), ∀ j : Fin d, (↥(A.erase j) → Fin m) → Finset (Fin m),
      (∀ A j z, #(H A j z) < B) ∧
      ∀ x ∈ good, ∀ A ∈ 𝒜, ∃ j ∈ Iᶜ, word x j ∈ H A j (fun i => word x i.1) := by
  let 𝒥 := univ.filter (fun J : Key d => Disjoint J.1 I)
  obtain ⟨L, hlen, hhit⟩ := Fibres.representative_lists 𝒥 good
    (fun J x => data g I J hρ o h (word x)) (fun J x => proj g J h hsd (word x))
    (fun J x => value g I J (word x)) rep (fun J => univ) (Nat.cast_nonneg (α := ℝ) b)
    (fun J _ => by rw [card_univ]; exact_mod_cast hproj J)
    (fun _ _ _ _ => mem_univ _) hrep
  let G (j : Fin d) (J : Key d) (x : V) : Finset (Fin p → Fin r) :=
    if hj : j ∉ I ∪ J.1 then
      L J (data g I J hρ o h (word x)) ⟨j, hj⟩ (Fibres.dropAt ⟨j, hj⟩ (value g I J (word x)))
    else ∅
  have hits : ∀ x ∈ good, ∀ J ∈ 𝒥, ∃ j ∈ Iᶜ, j ∉ I ∪ J.1 ∧
      g J (level s (#I + 9)) j (word x j) ∈ G j J x := by
    intro x hx J hJ
    obtain ⟨j, hj⟩ := hhit x hx J hJ
    refine ⟨j, mem_compl.mpr fun hI => j.2 (mem_union_left _ hI), j.2, ?_⟩
    simp only [G, dite_eq_left j.2]
    exact hj
  let cand (A : Finset (Fin d)) := univ.filter (fun J : Key d => J.1 ⊆ A)
  have hcand : ∀ A, #(cand A) = (#A).choose 9 := by
    intro A
    rw [← card_powersetCard]
    refine card_bij (fun J _ => J.1) ?_ ?_ ?_
    · exact fun J hJ => mem_powersetCard.mpr ⟨(mem_filter.mp hJ).2, J.2⟩
    · exact fun J _ K _ he => Subtype.ext he
    · intro K hK
      obtain ⟨h1, h2⟩ := mem_powersetCard.mp hK
      exact ⟨⟨K, h2⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
  have hcsub : ∀ A ∈ 𝒜, cand A ⊆ 𝒥 := by
    intro A hA J hJ
    refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun i hi hI => ?_⟩
    exact mem_compl.mp (hsub A hA ((mem_filter.mp hJ).2 hi)) hI
  let valid (A : Finset (Fin d)) (j : Fin d) (z : ↥(A.erase j) → Fin m) (J : Key d) (x : V) :=
    J.1 ⊆ A ∧ j ∉ I ∪ J.1 ∧ Disjoint J.1 I ∧ ∀ i : ↥(A.erase j), word x i.1 = z i
  let raw (A : Finset (Fin d)) (j : Fin d) (z : ↥(A.erase j) → Fin m) (J : Key d)
      (u : Fin d → Fin m) : Finset (Fin p → Fin r) :=
    byKey (valid A j z J) (fun x => key g I j J (word x)) (G j J) (key g I j J u)
  have hraw (A j z J u) : #(raw A j z J u) ≤ b := by
    refine byKey_card _ _ _ ?_ _
    rintro x ⟨_, hj, hJ, _⟩
    simp only [G, dite_eq_left hj]
    exact_mod_cast hlen J (mem_filter.mpr ⟨mem_univ _, hJ⟩) _ _ _
  have results (A : Finset (Fin d)) (j : Fin d) (z : ↥(A.erase j) → Fin m) :=
    hu I h j (raw A j z) (hraw A j z) (by
      intro J _ x y hxy
      simp only [raw, key_eq.mpr hxy])
  choose H hB hH using results
  refine ⟨H, hB, ?_⟩
  intro x hx A hA
  have hR : #(Iᶜ : Finset (Fin d)) ≤ d := (card_le_univ _).trans_eq (Fintype.card_fin d)
  obtain ⟨j, hj, t, ht, htM, ht'⟩ := Collision.block_hits (W₀ := good) (I := 𝒥) (R := Iᶜ) (M := M)
    (blocks := 𝒜) cand (fun x J j => j ∉ I ∪ J.1 ∧ g J (level s (#I + 9)) j (word x j) ∈ G j J x)
    hcsub (fun A hA => by
      rw [hcand]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hR) (hbig A hA)) hits x hx A hA
  refine ⟨j, hj, hH A j (fun i => word x i.1) (word x) t htM ?_⟩
  intro J hJ
  obtain ⟨hjJ, hF⟩ := ht' J hJ
  have hJA : J.1 ⊆ A := (mem_filter.mp (ht hJ)).2
  have hJI : Disjoint J.1 I := (mem_filter.mp (hcsub A hA (ht hJ))).2
  refine ⟨hJI, ?_⟩
  suffices hs : raw A j (fun i => word x i.1) J (word x) = G j J x by
    rw [hs]
    exact hF
  apply byKey_spec _ _ _ x ⟨hJA, hjJ, hJI, fun _ => rfl⟩
  rintro y ⟨_, _, _, hz⟩ he
  have he' := key_eq.mp he
  have hd : data g I J hρ o h (word y) = data g I J hρ o h (word x) := by
    refine (data_eq_iff hρ o h).mpr ⟨fun i hi => ?_, fun K hK i l hn => ?_⟩
    · have hij : i ≠ j := fun hh => hjJ (mem_union_right _ (hh ▸ hi))
      exact hz ⟨i, mem_erase.mpr ⟨hij, hJA hi⟩⟩
    · exact he' K hK i l fun hh => hn ⟨hh.1, hh.2.1⟩
  have hv : Fibres.dropAt ⟨j, hjJ⟩ (value g I J (word y)) =
      Fibres.dropAt ⟨j, hjJ⟩ (value g I J (word x)) := by
    funext l
    refine he' J subset_union_right _ _ fun hh => l.2 (Subtype.ext hh.2.2)
  simp only [G, dite_eq_left hjJ]
  rw [hd, hv]

end Letters

/-! ### The degree estimate -/

/-- Numerical assumptions for the degree estimate. -/
structure Budget (a d k t s ρ p m r B M : ℕ) : Prop where
  hapos : 0 < a
  hm1 : 1 < m
  hd : 2 * a < d
  hs : 3 * a + 9 ≤ s
  hsd : s < d
  hρ : s.choose 9 ≤ ρ
  hp : 0 < p
  hdvd : 2 * d ∣ p
  hr : (3 * d) ^ (2 * d) ≤ r
  hk : 0 < k
  hBpos : 0 < B
  hD : (B ^ 4) ^ (10 * a) ≤ m
  hc : B ^ 2 * B ≤ m
  hhits : d * M < k.choose 9
  hblocks : k * t ≤ d - 3 * a
  hex : 4 * t * d * B ^ 2 * B ≤ B ^ 4
  hsmall : (4 * d ^ t) ^ 2 * m ^ (2 * d) < (B ^ 2) ^ t * (m ^ (d - 2 * a - 1)) ^ 2
  hcode : 2 * m * (d ^ 9 * (m ^ 9 * (r ^ p) ^ (ρ * ((s + 1) * d) + d))) ≤ m ^ 20

variable {V : Type*}

private theorem frequent_vertices (hn : Budget a d k t s ρ p m r B M)
    (word : V → Fin d → Fin m) (hi : Injective word)
    (W : Finset V) (hw : m ^ (d - 2 * a) ≤ #W) :
    ∃ I : Finset (Fin d), ∃ W₀ ⊆ W,
      (∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ I, word x i = word y i) ∧
      (∀ j ∉ I, ∀ v, B ^ 4 * #{x ∈ W₀.image word | x j = v} ≤ #(W₀.image word)) ∧
      #I < 3 * a ∧ #W ≤ m * #W₀ ∧ m ^ (d - 2 * a - 1) ≤ #W₀ := by
  have hw' : Fintype.card (Fin m) ^ (Fintype.card (Fin d) - 2 * a) ≤ #(W.image word) := by
    simpa only [Fintype.card_fin, card_image_of_injective _ hi] using hw
  obtain ⟨I, U, hus, _, hfix, hmarg, _, hI, hbig⟩ :=
    fixFrequent_large (W.image word) (B^4) a hn.hapos
      (by rw [Fintype.card_fin]; exact hn.hm1)
      (by rw [Fintype.card_fin]; exact hn.hD) hw'
  let W₀ := W.filter (fun x => word x ∈ U)
  have e : W₀.image word = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hus hy)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hy⟩, rfl⟩
  rw [← e, card_image_of_injective _ hi, card_image_of_injective _ hi, Fintype.card_fin] at hbig
  refine ⟨I, W₀, filter_subset _ _, ?_, ?_, hI, hbig, ?_⟩
  · intro x hx y hy
    exact hfix _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  · rw [e]
    exact hmarg
  · apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt hn.hm1)
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.sub_pos_of_lt hn.hd)]
    exact hw.trans hbig

private theorem few_covered (hn : Budget a d k t s ρ p m r B M)
    (word : V → Fin d → Fin m) (hi : Injective word)
    {I : Finset (Fin d)} {W₀ good : Finset V}
    (hfix : ∀ x ∈ W₀, ∀ y ∈ W₀, ∀ i ∈ I, word x i = word y i)
    (hmarg : ∀ j ∉ I, ∀ v, B ^ 4 * #{x ∈ W₀.image word | x j = v} ≤ #(W₀.image word))
    (hW : m ^ (d - 2 * a - 1) ≤ #W₀) {𝒜 : Finset (Finset (Fin d))} (hcard : #𝒜 = t)
    (hdis : (𝒜 : Set (Finset (Fin d))).PairwiseDisjoint id) (hA : ∀ A ∈ 𝒜, A ⊆ Iᶜ)
    (H : Conditioning.Lists (Fin d) (Fin m))
    (hB : ∀ A j z, #(H A j z) < B) (hg : good ⊆ W₀)
    (hcover : ∀ x ∈ good, ∀ A ∈ 𝒜, ∃ j ∈ Iᶜ, word x j ∈ H A j (fun i => word x i.val)) :
    2 * #good < #W₀ := by
  let R := (Iᶜ : Finset (Fin d))
  have hR : #R ≤ d := (card_le_univ R).trans_eq (Fintype.card_fin d)
  have hinj : Set.InjOn (Conditioning.view (α := Fin m) R) ↑(W₀.image word) := by
    intro x hx y hy hxy
    obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
    funext i
    by_cases h : i ∈ I
    · exact hfix x hx' y hy' i h
    · exact congrFun hxy ⟨i, mem_compl.mpr h⟩
  have he : 4 * #𝒜 * #R * B ^ 2 * B ≤ B ^ 4 := by
    rw [hcard]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hR)))
      hn.hex
  have hs : (4 * #R ^ #𝒜) ^ 2 * Fintype.card (Fin m) ^ (2 * #R) <
      (B ^ 2) ^ #𝒜 * #(W₀.image word) ^ 2 := by
    rw [Fintype.card_fin, card_image_of_injective _ hi, hcard]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hR _)) _)
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hn.hm1) (Nat.mul_le_mul_left _ hR)))
      (hn.hsmall.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)))
  have hp : ∀ z ∈ good.image word, ∀ A ∈ 𝒜, ∃ j ∈ R,
      z j ∈ H A j (Conditioning.view (A.erase j) z) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hcover x hx
  have h := Conditioning.few_hits_blocks H hinj hdis hA
    (fun j hj => hmarg j (mem_compl.mp hj))
    (fun A _ j _ z => (hB A j z).le)
    (by rw [Fintype.card_fin]; exact hn.hc) he
    (Nat.pow_pos hn.hBpos) hs (image_mono word hg) hp
  simpa only [card_image_of_injective _ hi] using h

private theorem code_loss (hn : Budget a d k t s ρ p m r B M)
    {N n c u D : ℕ} (hbig : N ≤ m * n) (hg : 2 * c < n) (hu : u ≤ d ^ 9)
    (herr : n ≤ c + u * (m ^ 9 * (r ^ p) ^ (ρ * ((s + 1) * d) + d)) * D) :
    N ≤ m ^ 20 * D := by
  let K := m ^ 9 * (r ^ p) ^ (ρ * ((s + 1) * d) + d)
  change n ≤ c + u * K * D at herr
  have h1 : n ≤ 2 * (u * K * D) := by omega
  calc
    N ≤ m * (2 * (u * K * D)) := hbig.trans (Nat.mul_le_mul_left _ h1)
    _ = 2 * m * (u * K) * D := by ring
    _ ≤ 2 * m * (d ^ 9 * K) * D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu))
    _ ≤ m ^ 20 * D := Nat.mul_le_mul_right _ hn.hcode

/-- Every large set of vertices contains a vertex that is adjacent to at least a fraction
`1 / m ^ 20` of the set. -/
theorem large_degree (hn : Budget a d k t s ρ p m r B M) {g : Maps d s m p r}
    (hu : KeyUniform B M (r ^ (p - p / (2 * d))) g) (o : Fin p → Fin r)
    {W : Finset (Fin d → Fin m)} (hW : Constant g W)
    [DecidableRel (model g o W hW hn.hsd).graph.Adj]
    (U : Finset ↥W) (hU : m ^ (d - 2 * a) ≤ #U) :
    ∃ x ∈ U, #U ≤ m ^ 20 * #(U.filter ((model g o W hW hn.hsd).graph.Adj x)) := by
  let word : ↥W → Fin d → Fin m := Subtype.val
  obtain ⟨I, W₀, hsub, hfix, hmarg, hI, hbig, hW₀⟩ :=
    frequent_vertices hn word Subtype.val_injective U hU
  have h : #I + 9 ≤ s := by have := hn.hs; omega
  have hne : W₀.Nonempty :=
    card_pos.mp (lt_of_lt_of_le (Nat.pow_pos (Nat.zero_lt_of_lt hn.hm1)) hW₀)
  obtain ⟨x, hx, hmax⟩ :=
    U.exists_max_image (fun v => #(U.filter ((model g o W hW hn.hsd).graph.Adj v))) (hne.mono hsub)
  obtain ⟨rep, _, good, hg, herr, hrep⟩ := Collision.exists_correct
    (G := (model g o W hW hn.hsd).graph) (I := univ.filter (fun J : Key d => Disjoint J.1 I))
    (fun J (x : ↥W) => (data g I J hn.hρ o h (word x), proj g J h hn.hsd (word x)))
    (fun J x => value g I J (word x)) hne hsub
    (fun J _ => (card_le_univ _).trans (card_codes h hn.hsd hn.hp hn.hdvd hn.hr))
    hmax
    (fun J hJ y hy z hz he hv => adj_of_group hn.hρ h (mem_filter.mp hJ).2 (hfix y hy z hz)
      (congrArg Prod.fst he) (congrArg Prod.snd he) hv)
  have hIc : d - 3 * a ≤ #(Iᶜ : Finset (Fin d)) := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨𝒜, hcard, hdis, hA⟩ := Conditioning.exists_blocks (Iᶜ : Finset (Fin d)) hn.hk t
    (hn.hblocks.trans hIc)
  obtain ⟨H, hB, hcover⟩ := exists_letters (word := word) hn.hρ hu h hn.hsd 𝒜
    (fun A hh => (hA A hh).1) (fun A hh => by rw [(hA A hh).2]; exact hn.hhits)
    (fun J => card_proj_lt h hn.hsd hn.hp hn.hdvd hn.hr) rep hrep
  have hfew := few_covered hn word Subtype.val_injective hfix hmarg hW₀ hcard hdis
    (fun A hh => (hA A hh).1) H hB hg hcover
  refine ⟨x, hx, code_loss hn hbig hfew ?_ herr⟩
  exact (card_le_univ _).trans (card_key_le d)

end LongHoles.Nine
