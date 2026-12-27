module

public import Six.PrismDefs

/-! A four-vertex mixed trace obstruction, via the two internal vertices
of the forced path. -/

namespace Six.Intervals
open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V} {X R A B : Finset V}

private theorem cap_two {Y : Finset V}
    (no : ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z → False) :
    Y.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by omega)
  have he : 1 < (Y.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp he
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  exact no x hx y hy z hz hyx.symm hzx.symm hyz

private theorem sees_one
    (hri : ∀ x ∈ X, ∀ u ∈ R, ∀ v ∈ R, Gᶜ.Adj x u → Gᶜ.Adj x v → ¬ Gᶜ.Adj u v)
    {x u v : V} (hx : x ∈ X) (hu : u ∈ R) (hv : v ∈ R)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) (e : ¬G.Adj u v) :
    G.Adj x u ∨ G.Adj x v := by
  by_contra! h
  exact hri x hx u hu v hv ⟨hxu,h.1⟩ ⟨hxv,h.2⟩ ⟨huv,e⟩

variable [DecidableEq V]

/-- A red vertex with two red neighbours has no blue neighbour. -/
private theorem no_blue_neighbour
    (hb : B ⊆ X) (hrb : Disjoint R B)
    (hri : ∀ x ∈ X, ∀ u ∈ R, ∀ v ∈ R, Gᶜ.Adj x u → Gᶜ.Adj x v → ¬ Gᶜ.Adj u v)
    (hfree : ∀ x ∈ R ∪ B, ∀ u ∈ R ∪ B, ∀ v ∈ R ∪ B,
      G.Adj x u → G.Adj x v → ¬G.Adj u v)
    {p q r : V} (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R)
    (hqr : q ≠ r) (pq : G.Adj p q) (pr : G.Adj p r) :
    ∀ b ∈ B, ¬G.Adj p b := by
  intro b hB pb
  have h := hfree p (mem_union_left B hp)
  have bq : b ≠ q := fun e => disjoint_left.mp hrb hq (e ▸ hB)
  have br : b ≠ r := fun e => disjoint_left.mp hrb hr (e ▸ hB)
  have nqr := h q (mem_union_left _ hq) r (mem_union_left _ hr) pq pr
  rcases sees_one hri (hb hB) hq hr bq br hqr nqr with e | e
  · exact h b (mem_union_right _ hB) q (mem_union_left _ hq) pb pq e
  · exact h b (mem_union_right _ hB) r (mem_union_left _ hr) pb pr e

/-- The cardinality and internal edges of B are unnecessary. The witness
triangle and the hitting hypothesis already provide a first vertex in B. -/
public theorem no_four_trace
    (hr : R ⊆ X) (ha : A ⊆ X) (hb : B ⊆ X) (cr : 4 ≤ R.card)
    (hrb : Disjoint R B)
    (hri : ∀ x ∈ X, ∀ u ∈ R, ∀ v ∈ R, Gᶜ.Adj x u → Gᶜ.Adj x v → ¬ Gᶜ.Adj u v)
    (hfree : ∀ x ∈ R ∪ B, ∀ u ∈ R ∪ B, ∀ v ∈ R ∪ B,
      G.Adj x u → G.Adj x v → ¬G.Adj u v)
    (hex : ∃ a ∈ A, ∃ u ∈ R, ∃ v ∈ R, G.Adj a u ∧ G.Adj a v ∧ G.Adj u v)
    (hhit : ∀ a ∈ A, ∀ u ∈ R, ∀ v ∈ R, G.Adj a u → G.Adj a v → G.Adj u v →
      ∀ t ∈ R, t ≠ u → t ≠ v → ∃ b ∈ B, G.Adj t b) : False := by
  classical
  obtain ⟨a,haA,u,hu,v,hv,au,av,uv⟩ := hex
  have aout : a ∉ R := fun h =>
    hfree a (mem_union_left _ h) u (mem_union_left _ hu) v (mem_union_left _ hv) au av uv
  have hit := hhit a haA u hu v hv au av uv
  have hextra : ∃ t ∈ R, t ≠ u ∧ t ≠ v := by
    by_contra! h
    have sub : R ⊆ {u,v} := by
      intro t ht
      by_cases e : t = u
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (h t ht e)))
    have hh := (card_le_card sub).trans (card_insert_le u {v})
    rw [card_singleton] at hh
    omega
  obtain ⟨t₀,ht₀,tu,tv⟩ := hextra
  obtain ⟨b,hbB,_⟩ := hit _ ht₀ tu tv
  have bne : ∀ z ∈ R, b ≠ z := fun z hz e => disjoint_left.mp hrb hz (e ▸ hbB)
  let N := R.filter (G.Adj b)
  let K := R.filter fun x => ¬ G.Adj b x
  have tog : N.card + K.card = R.card := by
    unfold N K
    rw [card_filter_add_card_filter_not]
  have nk : ∀ {x y}, x ∈ N → y ∈ K → x ≠ y := by
    intro x y hx hy e
    subst y
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have NR : N ⊆ R := filter_subset _ _
  have KR : K ⊆ R := filter_subset _ _
  have stab : ∀ x ∈ N, ∀ y ∈ N, ¬G.Adj x y := by
    intro x hx y hy
    exact hfree b (mem_union_right _ hbB) x (mem_union_left _ (NR hx)) y
      (mem_union_left _ (NR hy)) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have cl : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    by_contra h
    exact hri b (hb hbB) x (KR hx) y (KR hy) ⟨bne x (KR hx),(mem_filter.mp hx).2⟩
      ⟨bne y (KR hy),(mem_filter.mp hy).2⟩ ⟨hxy,h⟩
  have n2 : N.card ≤ 2 := by
    apply cap_two
    intro x hx y hy z hz xy xz yz
    exact hri x (hr (NR hx)) y (NR hy) z (NR hz)
      ⟨xy,stab _ hx _ hy⟩ ⟨xz,stab _ hx _ hz⟩ ⟨yz,stab _ hy _ hz⟩
  have k2 : K.card ≤ 2 := by
    apply cap_two
    intro x hx y hy z hz xy xz yz
    exact hfree x (mem_union_left _ (KR hx)) y (mem_union_left _ (KR hy))
      z (mem_union_left _ (KR hz)) (cl _ hx _ hy xy) (cl _ hx _ hz xz) (cl _ hy _ hz yz)
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp (show 1 < N.card by omega)
  have friend (x) (hx : x ∈ K) : ∃ y ∈ N, G.Adj x y := by
    rcases sees_one hri (hr (KR hx)) (NR hz) (NR hw) (nk hz hx).symm (nk hw hx).symm
      zw (stab _ hz _ hw) with h | h
    · exact ⟨z,hz,h⟩
    · exact ⟨w,hw,h⟩
  obtain ⟨s,hs,ps⟩ := friend p hp
  obtain ⟨t,ht,qt⟩ := friend q hq
  have epq := cl _ hp _ hq pq
  have st : s ≠ t := by
    rintro rfl
    exact hfree s (mem_union_left _ (NR hs)) p (mem_union_left _ (KR hp))
      q (mem_union_left _ (KR hq)) ps.symm qt.symm epq
  have noP := no_blue_neighbour hb hrb hri hfree (KR hp) (KR hq) (NR hs)
    (nk hs hq).symm epq ps
  have noQ := no_blue_neighbour hb hrb hri hfree (KR hq) (KR hp) (NR ht)
    (nk ht hp).symm epq.symm qt
  have must (x) (hx : x ∈ R) (hn : ∀ y ∈ B, ¬G.Adj x y) : G.Adj a x := by
    by_cases xu : x = u
    · exact xu.symm ▸ au
    by_cases xv : x = v
    · exact xv.symm ▸ av
    obtain ⟨y,hy,hxy⟩ := hit _ hx xu xv
    exact (hn y hy hxy).elim
  have ap := must p (KR hp) noP
  have aq := must q (KR hq) noQ
  rcases sees_one hri (ha haA) (NR hs) (NR ht) (fun e => aout (e.symm ▸ NR hs))
    (fun e => aout (e.symm ▸ NR ht)) st (stab _ hs _ ht) with e | e
  · obtain ⟨y,hy,hqy⟩ := hhit a haA p (KR hp) s (NR hs) ap e ps q (KR hq)
      pq.symm (nk hs hq).symm
    exact noQ y hy hqy
  · obtain ⟨y,hy,hpy⟩ := hhit a haA q (KR hq) t (NR ht) aq e qt p (KR hp)
      pq (nk ht hp).symm
    exact noP y hy hpy

end Six.Intervals
