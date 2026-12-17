module

public import LPTLCT.Upper.Closing.Interface

@[expose] public section

section

noncomputable section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X Y : Finset V} {m s L T k B : ℕ}
    {R : Field G F D m s L} {rows : Finset (Fin m)} {i j : Fin m}

namespace Shield

/-! ## Numbering intervals of the receiving row

The rank at a departure is the number of cut vertices up to that
position. A cut-free departure and a later departure of the same
rank are connected along the row without hitting the cut.
-/

omit [Fintype V] in
private theorem interval_clear {a b : V} {p : G.Walk a b} {l r : ℕ}
    (hp : p.IsPath) (le : l ≤ r) (bound : r ≤ p.length)
    (ok : p.getVert l ∉ Y)
    (eq : (walkSpan p 0 l ∩ Y).card = (walkSpan p 0 r ∩ Y).card) :
    Disjoint (walkSpan p l r) Y := by
  have same : walkSpan p 0 l ∩ Y = walkSpan p 0 r ∩ Y :=
    eq_of_subset_of_card_le (inter_subset_inter (walkSpan_mono p le_rfl le)
      (Subset.refl _)) eq.ge
  apply Finset.disjoint_left.mpr
  intro v hv hy
  obtain ⟨u,lo,hi,rfl⟩ := mem_walkSpan.mp hv
  have first : p.getVert u ∈ walkSpan p 0 l ∩ Y := by
    rw [same]
    exact mem_inter.mpr ⟨walkSpan_getVert p (Nat.zero_le _) hi,hy⟩
  obtain ⟨w,_,hw,h⟩ := mem_walkSpan.mp (mem_inter.mp first).1
  have wu := hp.getVert_injOn (hw.trans (le.trans bound)) (hi.trans bound) h
  have ul : u = l := by omega
  exact ok (ul ▸ hy)

/-- A shield separates two of its terminals by a cut even on a row
whose sites are not in the common terminal pool. -/
theorem rank_ne_ordered (H : Shield R rows i X B) (wall : Disjoint (R.row j).J H.wall)
    {y z : V} (hy : y ∈ X) (hz : z ∈ X) (ne : y ≠ z)
    {l r : ℕ} (le : l ≤ r) (bound : r ≤ (R.row j).path.length)
    (a : G.Walk y ((R.row j).path.getVert l))
    (b : G.Walk z ((R.row j).path.getVert r))
    (first : Disjoint a.support.toFinset (H.wall ∪ H.cut))
    (last : Disjoint b.support.toFinset (H.wall ∪ H.cut)) :
    (walkSpan (R.row j).path 0 l ∩ H.cut).card ≠
      (walkSpan (R.row j).path 0 r ∩ H.cut).card := by
  intro eq
  have no : (R.row j).path.getVert l ∉ H.cut :=
    Finset.disjoint_left.mp (disjoint_union_right.mp first).2
      (List.mem_toFinset.mpr a.end_mem_support)
  have safe := interval_clear (R.row j).simple le bound no eq
  refine H.split y hy z hz ne ((a.append (walkSlice (R.row j).path le)).append b.reverse) ?_
  rw [vertices_append,vertices_append,vertices_reverse,walkSlice_verts _ _ bound,
    disjoint_union_left,disjoint_union_left]
  exact ⟨⟨first,disjoint_union_right.mpr
    ⟨wall.mono_left (walkSpan_subset _ _ _),safe⟩⟩,last⟩

/-- A family of disjoint-from-cut arrivals at different shield terminals
occupies different gaps between successive cut vertices on the row. -/
theorem rank_bound (H : Shield R rows i X B) (wall : Disjoint (R.row j).J H.wall)
    (S : Finset V) (target : S ⊆ X)
    (pos : S → ℕ) (bound : ∀ y, pos y ≤ (R.row j).path.length)
    (link : ∀ y : S, G.Walk y.val ((R.row j).path.getVert (pos y)))
    (clean : ∀ y, Disjoint (link y).support.toFinset (H.wall ∪ H.cut)) :
    S.card ≤ ((R.row j).J ∩ H.cut).card + 1 := by
  let rank (y : S) := (walkSpan (R.row j).path 0 (pos y) ∩ H.cut).card
  have small (y : S) : rank y ≤ ((R.row j).J ∩ H.cut).card :=
    card_le_card (inter_subset_inter (walkSpan_subset _ _ _) (Subset.refl _))
  have inj : Function.Injective rank := by
    intro y z eq
    by_contra ne
    have diff : y.val ≠ z.val := fun h => ne (Subtype.ext h)
    rcases le_total (pos y) (pos z) with h | h
    · exact H.rank_ne_ordered wall (target y.property) (target z.property) diff h (bound z)
        (link y) (link z) (clean y) (clean z) eq
    exact H.rank_ne_ordered wall (target z.property) (target y.property) diff.symm h (bound y)
      (link z) (link y) (clean z) (clean y) eq.symm
  let f (y : S) : Fin (((R.row j).J ∩ H.cut).card + 1) := ⟨rank y,Nat.lt_succ_of_le (small y)⟩
  have card := Fintype.card_le_of_injective f (fun _ _ eq => inj (congrArg Fin.val eq))
  rwa [Fintype.card_coe,Fintype.card_fin] at card

end Shield

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X Y : Finset V} {m s L T k B : ℕ}
    {R : Field G F D m s L} {rows : Finset (Fin m)} {i j : Fin m}

namespace Shield

variable (H : Shield R rows i X B) (p : Fan R j T)

/-- If a ray from a shared terminal fails to reach the row cleanly,
it has a cut vertex inside this row's private region. -/
theorem obstructed (others : Disjoint (R.row j).C H.wall) {y : V}
    (hy : y ∈ X) (ey : y ∈ p.ends)
    (hit : ¬ Disjoint (p.ray y ey).verts (H.wall ∪ H.cut)) :
    ∃ v ∈ (R.row j).C ∩ H.cut, v ∈ (p.ray y ey).verts := by
  obtain ⟨v,hv,bad⟩ := not_disjoint_iff.mp hit
  have inside : v ∈ (R.row j).C := by
    rcases mem_union.mp (p.via _ _ hv) with h | h
    · exact h
    exact (Finset.disjoint_left.mp H.free ((mem_singleton.mp h).symm ▸ hy) bad).elim
  exact ⟨v,mem_inter.mpr ⟨inside,(mem_union.mp bad).resolve_left
    (Finset.disjoint_left.mp others inside)⟩,hv⟩

/-- Distinct dirty rays are charged to distinct cut vertices. -/
theorem dirty (others : Disjoint (R.row j).C H.wall) (S : Finset V)
    (sub : S ⊆ X ∩ p.ends)
    (hit : ∀ y ∈ S, ∀ h : y ∈ p.ends, ¬ Disjoint (p.ray y h).verts (H.wall ∪ H.cut)) :
    S.card ≤ ((R.row j).C ∩ H.cut).card := by
  have valid (y : S) := mem_inter.mp (sub y.property)
  choose v hv h using fun y : S =>
    H.obstructed p others (valid y).1 (valid y).2 (hit y y.property _)
  let f (y : S) : ↥((R.row j).C ∩ H.cut) := ⟨v y,hv y⟩
  have inj : Function.Injective f := by
    intro y z eq
    by_contra ne
    have same : v y = v z := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp (p.apart _ (valid y).2 _ (valid z).2
      (fun yz => ne (Subtype.ext yz))) (h y) (same.symm ▸ h z)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The launch site is ordered by its coordinate along the extended row.
The reversed ray witnesses a clean connection from the terminal. -/
theorem clean (wall : Disjoint (R.row j).J H.wall) (S : Finset V)
    (sub : S ⊆ X ∩ p.ends)
    (ok : ∀ y ∈ S, ∃ h : y ∈ p.ends, Disjoint (p.ray y h).verts (H.wall ∪ H.cut)) :
    S.card ≤ ((R.row j).J ∩ H.cut).card + 1 := by
  have valid (y : S) := mem_inter.mp (sub y.property)
  let l (y : S) := p.ray y (valid y).2
  have launch (y : S) : (l y).x ∈ (R.row j).path.support :=
    List.mem_toFinset.mp ((R.row j).inside (mem_inter.mp (l y).hx).1)
  let pos (y : S) := (R.row j).path.support.idxOf (l y).x
  have bound (y : S) : pos y ≤ (R.row j).path.length := by
    have h := List.idxOf_lt_length_of_mem (launch y)
    rw [Walk.length_support] at h
    exact Nat.le_of_lt_succ h
  have point (y : S) : (l y).x = (R.row j).path.getVert (pos y) :=
    ((R.row j).path.getVert_support_idxOf (launch y)).symm
  let link (y : S) : G.Walk y.val ((R.row j).path.getVert (pos y)) :=
    (l y).p.reverse.copy (p.target y (valid y).2) (point y)
  refine H.rank_bound wall S (sub.trans inter_subset_left) pos bound link ?_
  intro y
  obtain ⟨_,h⟩ := ok y y.property
  unfold link
  rw [Walk.support_copy,vertices_reverse]
  exact h

/-- Bound a single nonexceptional row. A vertex that lies both on the
extended start and in its private region is allowed both charges. -/
theorem local_bound (others : Disjoint ((R.row j).C ∪ (R.row j).J) H.wall) :
    (X ∩ p.ends).card ≤ 1 + ((R.row j).C ∩ H.cut).card + ((R.row j).J ∩ H.cut).card := by
  classical
  let good (y : V) := ∃ h : y ∈ p.ends, Disjoint (p.ray y h).verts (H.wall ∪ H.cut)
  let S := (X ∩ p.ends).filter good
  let T' := (X ∩ p.ends).filter fun y => ¬good y
  have bound := H.clean p (disjoint_union_left.mp others).2 S (filter_subset _ _)
    (fun _ hy => (mem_filter.mp hy).2)
  have rest := H.dirty p (disjoint_union_left.mp others).1 T' (filter_subset _ _)
    (fun _ hy h hh => (mem_filter.mp hy).2 ⟨h,hh⟩)
  have eq : S.card + T'.card = (X ∩ p.ends).card := card_filter_add_card_filter_not good
  omega

end Shield

end LargeTransversals.Upper.Cube

end

end

section

noncomputable section

namespace LargeTransversals.Upper.Cube
open SimpleGraph Finset Search

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {F : Set (Finset V)} {D X Y : Finset V} {m s L T k B : ℕ}
    {R : Field G F D m s L} {rows : Finset (Fin m)} {i j : Fin m}

/-! ## Shared terminal bound

There are two exceptional rows. Every other row pays for at most one
initial gap and then uses one of two disjointness estimates, one on its
private vertices and the other on its extended starting path.
-/

namespace Shield

private theorem exception (rows : Finset (Fin m)) (i : Fin m) (k : ℕ) :
    (∑ j : ↥rows, if j.val = i then k else 0) ≤ k := by
  have bound : (univ.filter fun j : ↥rows => j.val = i).card ≤ 1 :=
    card_le_one.mpr (fun a ha b hb => Subtype.ext
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right k bound).trans_eq (one_mul k)

omit [Fintype V] in
private theorem charge (rows : Finset (Fin m)) (cut : Finset V)
    (p : Fin m → Finset V) (apart : Pairwise fun i j => Disjoint (p i) (p j)) :
    (∑ i : ↥rows, (p i.val ∩ cut).card) ≤ cut.card := by
  let q (i : ↥rows) := p i.val ∩ cut
  have diff : (↑(univ : Finset ↥rows) : Set ↥rows).PairwiseDisjoint q := by
    intro i _ j _ ne
    exact Disjoint.mono inter_subset_left inter_subset_left (apart (fun e => ne (Subtype.ext e)))
  change (∑ i, (q i).card) ≤ cut.card
  rw [← card_biUnion diff]
  exact card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_right))

end Shield

theorem shared_bound_strong (rows : Finset (Fin m))
    (f : ∀ j : ↥rows, Fan R j.val T) (i : ↥rows)
    (shield : Shield R rows i.val (f i).ends B)
    (hi : ∀ j, (f j).ends.card ≤ k) :
    (∑ j : ↥rows, ((f i).ends ∩ (f j).ends).card) ≤ 2*k + m + 2*B := by
  have one (j : ↥rows) :
      ((f i).ends ∩ (f j).ends).card ≤
        (if j.val = i.val then k else 0) + (if j.val = shield.aux then k else 0) + 1 +
          ((R.row j).C ∩ shield.cut).card + ((R.row j).J ∩ shield.cut).card := by
    have trivial := (card_le_card (show (f i).ends ∩ (f j).ends ⊆ (f j).ends from
      inter_subset_right)).trans (hi j)
    by_cases a : j.val = i.val
    · rw [ite_eq_left a]
      omega
    by_cases b : j.val = shield.aux
    · rw [ite_eq_left b]
      omega
    simpa only [ite_eq_right a,ite_eq_right b,zero_add] using
      shield.local_bound (f j) (shield.others j j.property a b)
  refine (sum_le_sum (s := univ) (fun j _ => one j)).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one]
  have fi := Shield.exception rows i.val k
  have second := Shield.exception rows shield.aux k
  have firstCost := Shield.charge rows shield.cut (fun i => (R.row i).C)
    (fun _ _ ne => (R.cells ne).mono_right subset_union_left)
  have secondCost := Shield.charge rows shield.cut (fun i => (R.row i).J) R.starts
  have nrows := card_le_univ rows
  rw [Fintype.card_fin] at nrows
  have := shield.small
  omega

/-- A version with an allowance for the entire pool. No pool vertex
has to be removed from a clean interval in the proof above. -/
theorem shared_bound (rows : Finset (Fin m))
    (f : ∀ j : ↥rows, Fan R j.val T) (i : ↥rows)
    (shield : Shield R rows i.val (f i).ends B)
    (hi : ∀ j, (f j).ends.card ≤ k) :
    (∑ j : ↥rows, ((f i).ends ∩ (f j).ends).card) ≤ 2*k + m + 2*(R.pool.card+B) := by
  exact (shared_bound_strong rows f i shield hi).trans (by omega)

end LargeTransversals.Upper.Cube

end

end
