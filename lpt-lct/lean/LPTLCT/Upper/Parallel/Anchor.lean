module

public import LPTLCT.Upper.Sampling.Draws
public import LPTLCT.Upper.Parallel.Parent

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Poly.TableBook
open Finset Search Cube.Hull

variable {k r b N j : ℕ} {U V : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}
    (B : TableBook k r b U rank loJ hiJ)

/-- Clipping the enclosing interval on the right preserves every chosen
start. Its endpoints depend only on the anchor and the recorded code. -/
def draw (N : ℕ) (V : Finset ℕ) (p : ℕ) : Draw :=
  let hi := min N (B.hi p (B.code V p))
  ⟨p, ⟨min hi (B.lo p (B.code V p)),hi,min_le_left _ _⟩⟩

@[simp] theorem draw_anchor (N : ℕ) (V : Finset ℕ) (p : ℕ) :
    (B.draw N V p).anchor = p := rfl

theorem draw_eq {V' : Finset ℕ} {p : ℕ} (N : ℕ) (eq : B.code V p = B.code V' p) :
    B.draw N V p = B.draw N V' p := by
  simp only [draw,eq]

theorem drawContains (hV : Sample k U V) (bound : ∀ i ∈ U, hiJ i ≤ N)
    {p : ℕ} (hp : p ∈ B.good V) (l : Fin 144) (a : Fin 120) :
    (B.draw N V p).box.lo ≤ loJ (B.row V p l a) ∧
      hiJ (B.row V p l a) ≤ (B.draw N V p).box.hi := by
  exact ⟨(min_le_right _ _).trans (B.left hV hp l a),
    le_min (bound _ (hV.sub (B.mem hV hp l a))) (B.right hV hp l a)⟩

theorem drawHas (hV : Sample k U V) (bound : ∀ i ∈ U, hiJ i ≤ N)
    {p : ℕ} (hp : p ∈ B.good V) (l : Fin 144) (a : Fin 120) {x : ℕ}
    (lo : loJ (B.row V p l a) ≤ x) (hi : x ≤ hiJ (B.row V p l a)) :
    (B.draw N V p).box.Has x := by
  have h := B.drawContains hV bound hp l a
  exact ⟨h.1.trans lo, hi.trans h.2⟩

end LargeTransversals.Upper.Poly.TableBook

end

end

section

noncomputable section

/-! # Avoiding the old endpoints with a large set of anchors -/

namespace LargeTransversals.Upper.Poly.TableBook
open Finset Search Cube.Hull
open scoped Classical

variable {k r b N j : ℕ} {U V : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}
    (B : TableBook k r b U rank loJ hiJ)

theorem draw_base (ho : ParentOrder k U rank loJ hiJ) (hV : Sample k U V)
    (bound : ∀ i ∈ U, hiJ i ≤ N) {p : ℕ} (hp : p ∈ B.good V) :
    (B.draw N V p).box.Has p := by
  have hu := hV.sub (B.sub hV hp)
  apply B.drawHas hV bound hp 0 0
  · rw [B.anchor hV hp]
    exact ho.low p hu
  rw [B.anchor hV hp]
  exact ho.high p hu

/-- At an eligible anchor the clipping does not move the left end to the
left. Thus the load estimate also holds after clipping, at every point. -/
theorem draw_load (ho : ParentOrder k U rank loJ hiJ) (hV : Sample k U V)
    (bound : ∀ i ∈ U, hiJ i ≤ N) (x : ℕ) :
    ((B.good V).filter fun p => (B.draw N V p).box.Has x).card ≤ b := by
  apply le_trans _ (B.load hV x)
  apply card_le_card
  intro p hp
  obtain ⟨hgood,hx⟩ := mem_filter.mp hp
  have hpU := hV.sub (B.sub hV hgood)
  have left := B.left hV hgood 0 0
  rw [B.anchor hV hgood] at left
  have fit : B.lo p (B.code V p) ≤ min N (B.hi p (B.code V p)) :=
    left.trans ((ho.low p hpU).trans (B.draw_base ho hV bound hgood).2)
  exact mem_filter.mpr ⟨hgood,(le_min fit le_rfl).trans hx.1,hx.2.trans (min_le_right _ _)⟩

/-- Uniformity of the old group means there are only two endpoints per
level to exclude over the entire sampled list. -/
theorem avoid_endpoints (A : Panel j) (ho : ParentOrder k U rank loJ hiJ)
    (hV : Sample k U V) (live : V.Nonempty)
    (same : ∀ i ∈ V, ∀ l ∈ V, A.group i = A.group l)
    (bound : ∀ i ∈ U, hiJ i ≤ N) :
    ∃ S ⊆ B.good V, (B.good V).card ≤ S.card + 2*j*b ∧
      ∀ p ∈ S, (B.draw N V p).Valid A N := by
  obtain ⟨u,hu⟩ := live
  let Z := A.zone (A.group u)
  let E := (univ.image fun l => (Z l).lo) ∪ (univ.image fun l => (Z l).hi)
  have few : E.card ≤ 2*j := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_univ,Fintype.card_fin,two_mul]
  let hit (x : ℕ) := (B.good V).filter fun p => (B.draw N V p).box.Has x
  let bad := E.biUnion hit
  have cost : bad.card ≤ 2*j*b :=
    (card_biUnion_le_card_mul E hit b (fun x _ => B.draw_load ho hV bound x)).trans
      (Nat.mul_le_mul_right b few)
  refine ⟨B.good V \ bad, sdiff_subset,?_,?_⟩
  · have pay := card_le_card_sdiff_add_card (s := B.good V) (t := bad)
    exact pay.trans (Nat.add_le_add_left cost _)
  intro p hp
  obtain ⟨hgood,out⟩ := mem_sdiff.mp hp
  have avoids (x : ℕ) (hx : x ∈ E) : ¬(B.draw N V p).box.Has x := by
    intro inBox
    exact out (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hgood,inBox⟩⟩)
  refine ⟨B.draw_base ho hV bound hgood,min_le_left _ _,?_⟩
  rw [draw_anchor,same p (B.sub hV hgood) u hu]
  intro l
  exact ⟨avoids _ (mem_union.mpr (Or.inl (mem_image_of_mem _ (mem_univ l)))),
    avoids _ (mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ l))))⟩

private theorem enough {L n m s : ℕ} (digits : 10 ≤ L) (depth : j ≤ L)
    (size : n = L^740) (many : (n-m)*L^8 ≤ n)
    (drops : m ≤ s + 2*j*L^700) : L^700 * L^8 ≤ s := by
  have lift : L ≤ L^8 := Nat.le_self_pow (by decide) _
  have half : (n-m)*2 ≤ n :=
    (Nat.mul_le_mul_left _ (show 2 ≤ L^8 by omega)).trans many
  have old : 2*j*L^700 ≤ 2*(L^700*L^8) := by
    rw [Nat.mul_comm (L^700),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (depth.trans lift))
  have room : 6*(L^700*L^8) ≤ n := by
    have scale : 6 ≤ L^32 := (show 6 ≤ L by omega).trans (Nat.le_self_pow (by decide) _)
    exact (Nat.mul_le_mul_right _ scale).trans_eq (by
      rw [← pow_add,← pow_add,size])
  omega

private theorem live_of_size (m : ℕ) (size : V.card = logK k ^ m) : V.Nonempty := by
  rw [← card_pos,size]
  exact Nat.pow_pos (Nat.succ_pos _)

/-- Even after all exclusions the point load is at most L⁻⁸ times
the number of remaining choices. -/
theorem many_valid (B : Book k U rank loJ hiJ) (A : Panel j)
    (ho : ParentOrder k U rank loJ hiJ) (size : V.card = logK k ^ 740) (sub : V ⊆ U)
    (same : ∀ i ∈ V, ∀ l ∈ V, A.group i = A.group l)
    (depth : j ≤ logK k) (digits : 10 ≤ logK k) (bound : ∀ p ∈ U, hiJ p ≤ N) :
    ∃ S ⊆ B.good V, logK k ^ 700 * logK k ^ 8 ≤ S.card ∧
      ∀ p ∈ S, (B.draw N V p).Valid A N := by
  have hV : Sample k U V := ⟨sub,by rw [size]; omega,by rw [size]; omega⟩
  have live := live_of_size 740 size
  obtain ⟨S,inc,drops,valid⟩ := B.avoid_endpoints A ho hV live same bound
  exact ⟨S,inc,enough digits depth size (B.many hV) drops,valid⟩

end LargeTransversals.Upper.Poly.TableBook

end

end

section

noncomputable section

/-! # Choosing an anchor against nonnegative point weights -/

namespace LargeTransversals.Upper.Poly.TableBook
open Finset Search
open scoped Classical

variable {k j N : ℕ} {U V : Finset ℕ} {rank loJ hiJ : ℕ → ℕ}

private theorem point_bound {S : Finset ℕ} {b : ℕ} (many : b * logK k ^ 8 ≤ S.card)
    (hits : ℕ → Prop) (load : (S.filter hits).card ≤ b) :
    (∑ p ∈ S, ind (hits p)) ≤ (S.card : ℝ) * Atlas.tol k := by
  have pos : 0 < (logK k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  unfold ind Atlas.tol
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos pos _)]
  exact_mod_cast (Nat.mul_le_mul_right _ load).trans many

private theorem average {S : Finset ℕ} (live : S.Nonempty) (hits : ℕ → ℕ → Prop)
    (each : ∀ x, (∑ p ∈ S, ind (hits p x)) ≤ (S.card : ℝ) * Atlas.tol k)
    (t : ℕ → ℝ) (ht : ∀ x ∈ Iic N, 0 ≤ t x) :
    ∃ p ∈ S, (∑ x ∈ Iic N, t x * ind (hits p x)) ≤
      (∑ x ∈ Iic N, t x) * Atlas.tol k := by
  have sum : (∑ p ∈ S, ∑ x ∈ Iic N, t x * ind (hits p x)) ≤
      ∑ _ ∈ S, (∑ x ∈ Iic N, t x) * Atlas.tol k := by
    rw [sum_comm,sum_const,nsmul_eq_mul,sum_mul,mul_sum]
    apply sum_le_sum
    intro x hx
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (each x) (ht x hx)).trans_eq (by ring)
  exact exists_le_of_sum_le live sum

private theorem live_of_mass {S : Finset ℕ} (m : ℕ)
    (many : logK k ^ m * logK k ^ 8 ≤ S.card) : S.Nonempty := by
  have pos : 0 < logK k := Nat.succ_pos _
  apply card_pos.mp
  exact (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos)).trans_le many

/-- A single choice avoids both endpoints at every ancestor level and
charges at most L⁻⁸ of the total given point weight. -/
theorem weightedAnchor (B : Book k U rank loJ hiJ) (A : Panel j)
    (ho : ParentOrder k U rank loJ hiJ) (size : V.card = logK k ^ 740) (sub : V ⊆ U)
    (same : ∀ i ∈ V, ∀ l ∈ V, A.group i = A.group l)
    (depth : j ≤ logK k) (digits : 10 ≤ logK k) (bound : ∀ p ∈ U, hiJ p ≤ N)
    (t : ℕ → ℝ) (ht : ∀ x ∈ Iic N, 0 ≤ t x) :
    ∃ p ∈ B.good V, (B.draw N V p).Valid A N ∧
      (∑ x ∈ Iic N, t x * ind ((B.draw N V p).box.Has x)) ≤
        (∑ x ∈ Iic N, t x) * Atlas.tol k := by
  obtain ⟨S,inc,many,valid⟩ := B.many_valid A ho size sub same depth digits bound
  have live := live_of_mass 700 many
  have hV : Sample k U V := ⟨sub,by rw [size]; omega,by rw [size]; omega⟩
  have each (x : ℕ) : (∑ p ∈ S, ind ((B.draw N V p).box.Has x)) ≤
      (S.card : ℝ) * Atlas.tol k := by
    apply point_bound many
    exact (card_le_card (filter_subset_filter _ inc)).trans (B.draw_load ho hV bound x)
  obtain ⟨p,hp,bill⟩ := average live (fun p x => (B.draw N V p).box.Has x) each t ht
  exact ⟨p,inc hp,valid p hp,bill⟩

end LargeTransversals.Upper.Poly.TableBook

end

end
