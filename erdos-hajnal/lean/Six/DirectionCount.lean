module

public import Six.DirectionSidon
public import LongHoles.Lists

/-! A single array of keys suffices for every large set of scaled pivots and
every assignment of table values to those pivots. -/

@[expose] public section

namespace Six.Direction

open Finset

variable {E : ℕ} {P T I J Q K : Type}

abbrev V (E : ℕ) := Fin E → ℝ

/-- The array slot of an unsigned difference is a subset of the pairs in U.
Using subsets keeps the slot type finite without an ambient lattice. -/
noncomputable def slot (U : Finset (V E)) (w : V E) : Finset (↥U × ↥U) := by
  classical
  exact univ.filter fun z => z.2.1 - z.1.1 = w ∨ z.1.1 - z.2.1 = w

theorem slot_neg (U : Finset (V E)) (w : V E) : slot U (-w) = slot U w := by
  classical
  ext z
  simp only [slot,mem_filter,mem_univ,true_and]
  constructor
  · rintro (h|h)
    · right; simpa only [neg_sub,neg_neg] using congrArg Neg.neg h
    · left; simpa only [neg_sub,neg_neg] using congrArg Neg.neg h
  · rintro (h|h)
    · right; simpa only [neg_sub] using congrArg Neg.neg h
    · left; simpa only [neg_sub] using congrArg Neg.neg h

theorem slot_eq {U : Finset (V E)} {x y : ↥U} {w : V E}
    (h : slot U (y.val - x.val) = slot U w) :
    y.val - x.val = w ∨ x.val - y.val = w := by
  classical
  have hz : (x,y) ∈ slot U (y.val - x.val) := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  rw [h] at hz
  exact (mem_filter.mp hz).2

/-- The number of possible witness arrays for an empty pair of sides. -/
def certificates (p m i j q n t : ℕ) : ℕ :=
  p * (m * (q ^ i * ((n * q ^ j) ^ t * (n * q ^ j) ^ t)))

def KeyCost (p m i j q n t z : ℕ) : Prop :=
  certificates p m i j q n t * (z-1)^(t*t) < z^(t*t)

private abbrev Arr (J Q : Type) (U : Finset (V E)) (t : ℕ) :=
  Fin t → ↥U × (J → Q)

private abbrev Cert (P T I J Q : Type) (U : Finset (V E)) (t : ℕ) :=
  P × T × (I → Q) × Arr J Q U t × Arr J Q U t

private noncomputable def castInto {U X : Finset (V E)} {t : ℕ} (hs : X ⊆ U)
    (ht : #X = t) (f : V E → J → Q) : Arr J Q U t :=
  fun i =>
    let y := X.equivFin.symm (Fin.cast ht.symm i)
    (⟨y.1,hs y.2⟩, f y.1)

private theorem castInto_mem {U X : Finset (V E)} {t : ℕ} (hs : X ⊆ U)
    (ht : #X = t) (f : V E → J → Q) (i : Fin t) :
    (castInto hs ht f i).1.1 ∈ X :=
  (X.equivFin.symm (Fin.cast ht.symm i)).2

private theorem castInto_inj {U X : Finset (V E)} {t : ℕ} (hs : X ⊆ U)
    (ht : #X = t) (f : V E → J → Q) (i j : Fin t)
    (h : (castInto hs ht f i).1.1 = (castInto hs ht f j).1.1) : i = j :=
  Fin.cast_injective ht.symm (X.equivFin.symm.injective (Subtype.ext h))

theorem exists_keys [Fintype P] [Fintype T] [Fintype I] [Fintype J] [Fintype Q]
    [Fintype K] [Nonempty K]
    (U : Finset (V E)) (t k : ℕ)
    (allow : K → T → (I → Q) → (J → Q) → (J → Q) → Prop)
    (ha : ∀ a s x y, ∃ z, allow z a s x y)
    (hs : t + t + t*t + t*t*t + t*t*t < k)
    (cost : KeyCost (Fintype.card P) (Fintype.card T) (Fintype.card I)
      (Fintype.card J) (Fintype.card Q) #U t (Fintype.card K)) :
    ∃ key : P → V E → K, (∀ p w, key p (-w) = key p w) ∧
    ∀ (p : P) (a : T) (s : I → Q) (X : Finset (V E)) (f : V E → J → Q),
      X ⊆ U → k ≤ #X → ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ allow (key p (y-x)) a s (f x) (f y) := by
  classical
  choose wish hwish using ha
  let ℧ := P × Finset (↥U × ↥U)
  let C := Cert P T I J Q U t
  let pos (c : C) (i : Fin t × Fin t) : ℧ :=
    (c.1, slot U ((c.2.2.2.2 i.2).1.1 - (c.2.2.2.1 i.1).1.1))
  let guess (c : C) (_ : ℧ → K) (i : Fin t × Fin t) : Finset K :=
    univ.erase (wish c.2.1 c.2.2.1 (c.2.2.2.1 i.1).2 (c.2.2.2.2 i.2).2)
  have hc : Fintype.card C * (Fintype.card K - 1) ^ Fintype.card (Fin t × Fin t) <
      Fintype.card K ^ Fintype.card (Fin t × Fin t) := by
    simpa only [KeyCost, certificates, C, Cert, Arr, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin] using (show KeyCost _ _ _ _ _ _ _ _ from cost)
  obtain ⟨tab,htab⟩ := LongHoles.Lists.exists_avoiding (Fintype.card K - 1) pos guess hc
  refine ⟨fun p w => tab (p,slot U w), fun p w => by simp only [slot_neg], ?_⟩
  intro p a s X f hX hcard
  obtain ⟨L,hL,R,hR,hLt,hRt,hsep⟩ := exists_separated X t (hs.trans_le hcard)
  let l := castInto (hL.trans hX) hLt f
  let r := castInto (hR.trans hX) hRt f
  let c : C := (p,a,s,l,r)
  have hl (i : Fin t) : (l i).1.1 ∈ L := castInto_mem _ _ _ i
  have hr (i : Fin t) : (r i).1.1 ∈ R := castInto_mem _ _ _ i
  by_contra hn
  apply htab c
  refine ⟨?_, fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ hij
    have hp : slot U ((r j).1.1 - (l i).1.1) = slot U ((r j').1.1 - (l i').1.1) :=
      congrArg Prod.snd hij
    have he := slot_eq hp
    have hd : (r j).1.1 - (l i).1.1 = (r j').1.1 - (l i').1.1 ∨
        (r j).1.1 - (l i).1.1 = (l i').1.1 - (r j').1.1 := by
      rcases he with e | e
      · exact Or.inl e
      · right; simpa only [neg_sub] using congrArg Neg.neg e
    obtain ⟨h₁,h₂⟩ := hsep.2 _ (hl i) _ (hr j) _ (hl i') _ (hr j') hd
    exact Prod.ext (castInto_inj (hL.trans hX) hLt f i i' h₁)
      (castInto_inj (hR.trans hX) hRt f j j' h₂)
  · intro ij
    simp only [guess,card_erase_of_mem (mem_univ _),card_univ,le_refl]
  · rintro ⟨i,j⟩
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro he
    apply hn
    refine ⟨_,hL (hl i),_,hR (hr j),?_,?_⟩
    · intro e
      exact disjoint_left.mp hsep.1 (hl i) (e.symm ▸ hr j)
    · change allow (tab (pos c (i,j))) a s (l i).2 (r j).2
      rw [he]
      exact hwish a s _ _

end Six.Direction
