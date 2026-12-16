module

public import LPTLCT.Upper.Search.Clock

@[expose] public section

section

noncomputable section

/-!
# Counting occupied slots and private contacts

The points in a graph of labels are pairs (label, coordinate). The track
is indexed by natural numbers up to and including n. A finer partition
can split a block at the obstacles of many different labels.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset

abbrev Points := Finset (ℕ × ℕ)

def pairs (Q : Points) (block : ℕ → ℕ) : Points :=
  Q.image (fun e => (e.1, block e.2))

def cost (Q : Points) (S : ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ Q.image Prod.fst, (S i).card

def Convex (block : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ x y z, x ≤ y → y ≤ z → z ≤ n → block x = block z → block x = block y

/-- It is enough to test cuts between pairs of tags of the same label. -/
def Cuts (Q : Points) (block slot : ℕ → ℕ) (cuts : Finset ℕ) : Prop :=
  ∀ i x y, (i,x) ∈ Q → (i,y) ∈ Q → x < y → block x = block y →
    slot x ≠ slot y → ∃ c ∈ cuts, x < c ∧ c ≤ y

/-- A private obstacle of either label has to intervene. -/
def NoTriple (Q : Points) (block : ℕ → ℕ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ i j x y z, i ≠ j → (i,x) ∈ Q → (j,y) ∈ Q → (i,z) ∈ Q →
    x < y → y < z → block x = block y → block y = block z →
    Disjoint (Icc x z) (S i ∪ S j) → False

/-- A collision at the middle position is required for the contact test. -/
def NoDouble (Q : Points) (block : ℕ → ℕ) (S : ℕ → Finset ℕ) : Prop :=
  ∀ i j x y z, i ≠ j → (i,x) ∈ Q → (j,y) ∈ Q → (i,z) ∈ Q → (i,y) ∈ Q →
    x < y → y < z → block x = block y → block y = block z →
    Disjoint (Icc x z) (S i ∪ S j) → False

def fiber (Q : Points) (slot : ℕ → ℕ) (i s : ℕ) : Finset ℕ :=
  (Q.filter (fun e => e.1 = i ∧ slot e.2 = s)).image Prod.snd

def tips (Q : Points) (slot : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  ((pairs Q slot).filter (fun p => p.1 = i)).biUnion (fun p =>
    {Clock.low (fiber Q slot i p.2), Clock.high (fiber Q slot i p.2)})

/-- Cut the free gaps at the extremes of the label's recorded ranges. -/
def extend (Q : Points) (slot : ℕ → ℕ) (S : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ :=
  S i ∪ tips Q slot i

variable {Q : Points} {block slot : ℕ → ℕ} {S : ℕ → Finset ℕ}
variable {i s x : ℕ}

theorem mem_pairs : (i,s) ∈ pairs Q block ↔ ∃ y, (i,y) ∈ Q ∧ block y = s := by
  simp only [pairs, mem_image, Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨a,b,h,e,g⟩ => ⟨b,e ▸ h,g⟩, fun ⟨b,h,e⟩ => ⟨i,b,h,rfl,e⟩⟩

theorem mem_fiber : x ∈ fiber Q slot i s ↔ (i,x) ∈ Q ∧ slot x = s := by
  simp only [fiber, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a,b,⟨h,rfl,e⟩,rfl⟩
    exact ⟨h,e⟩
  · exact fun ⟨h,e⟩ => ⟨i,x,⟨h,rfl,e⟩,rfl⟩

theorem mem_extend : x ∈ extend Q slot S i ↔ x ∈ S i ∨
    ∃ s, (fiber Q slot i s).Nonempty ∧
      (x = Clock.low (fiber Q slot i s) ∨ x = Clock.high (fiber Q slot i s)) := by
  rw [extend, mem_union]
  apply or_congr_right
  simp only [tips, mem_biUnion, mem_filter, Prod.exists, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a,b,⟨h,rfl⟩,e⟩
    obtain ⟨y,hy,g⟩ := mem_pairs.mp h
    exact ⟨b,⟨y,mem_fiber.mpr ⟨hy,g⟩⟩,e⟩
  · rintro ⟨b,⟨y,hy⟩,e⟩
    exact ⟨i,b,⟨mem_pairs.mpr ⟨y,mem_fiber.mp hy⟩,rfl⟩,e⟩

end LargeTransversals.Upper.Search.Clear

end

end

section

noncomputable section

/-!
# Charging private range endpoints

Each occupied pair contributes at most two private obstacles. The labels
being charged need not comprise every owner of a range.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset

theorem tips_le (Q : Points) (slot : ℕ → ℕ) (i : ℕ) :
    (tips Q slot i).card ≤ 2 * ((pairs Q slot).filter (fun p => p.1 = i)).card := by
  unfold tips
  refine card_biUnion_le.trans ?_
  rw [Nat.mul_comm, ← sum_const_nat (f := fun _ : ℕ × ℕ => 2) (fun _ _ => rfl)]
  exact sum_le_sum (fun _ _ => card_le_two)

theorem sum_tips_le (Q : Points) (slot : ℕ → ℕ) (L : Finset ℕ) :
    ∑ i ∈ L, (tips Q slot i).card ≤ 2 * (pairs Q slot).card := by
  refine (sum_le_sum (fun i _ => tips_le Q slot i)).trans ?_
  rw [← mul_sum, sum_card_fiberwise_eq_card_filter (pairs Q slot) L Prod.fst]
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

theorem cost_extend (Q R : Points) (slot : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    cost R (extend Q slot S) ≤ cost R S + 2 * (pairs Q slot).card := by
  unfold cost extend
  refine (sum_le_sum (fun i _ => card_union_le (S i) (tips Q slot i))).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add_left (sum_tips_le Q slot _) _

theorem cost_mono {R Q : Points} (sub : R ⊆ Q) (S : ℕ → Finset ℕ) :
    cost R S ≤ cost Q S := by
  unfold cost
  exact sum_le_sum_of_subset (image_mono _ sub)

theorem pairs_mono {R Q : Points} (sub : R ⊆ Q) (block : ℕ → ℕ) :
    pairs R block ⊆ pairs Q block := image_mono _ sub

theorem all_tips_le (Q : Points) (slot : ℕ → ℕ) (L : Finset ℕ) :
    (L.biUnion (tips Q slot)).card ≤ 2 * (pairs Q slot).card :=
  card_biUnion_le.trans (sum_tips_le Q slot L)

end LargeTransversals.Upper.Search.Clear

end

end

section

noncomputable section

/-!
# Dyadic clearance groups

A point is charged to the nearest obstacle of its own label in its block.
A single virtual obstacle at n+1 per occupied label-block pair suffices.
On one side of a fixed obstacle, points of the same dyadic scale are
closer than the smaller of their two clearances.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset

variable {block : ℕ → ℕ} {S : ℕ → Finset ℕ} {n i j x y z w : ℕ} {Q : Points}

def sites (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) : Finset ℕ :=
  insert (n+1) ((S i).filter (fun w => w ≤ n ∧ block w = block x))

theorem has_site (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) :
    ∃ p ∈ sites block S n i x, ∀ b ∈ sites block S n i x, Nat.dist x p ≤ Nat.dist x b :=
  exists_min_image _ (Nat.dist x) ⟨n+1, mem_insert_self _ _⟩

def site (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) : ℕ :=
  (has_site block S n i x).choose

def radius (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) : ℕ :=
  Nat.dist x (site block S n i x)

theorem site_spec (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) :
    site block S n i x = n+1 ∨
      site block S n i x ∈ S i ∧ site block S n i x ≤ n ∧
        block (site block S n i x) = block x := by
  simpa only [site, sites, mem_insert, mem_filter] using (has_site block S n i x).choose_spec.1

theorem radius_le (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) (hx : x ≤ n) :
    radius block S n i x ≤ n+1 := by
  have h := (has_site block S n i x).choose_spec.2 (n+1) (mem_insert_self _ _)
  change Nat.dist x (site block S n i x) ≤ Nat.dist x (n+1) at h
  unfold radius Nat.dist at *
  omega

theorem radius_pos (block : ℕ → ℕ) (hx : x ≤ n) (free : x ∉ S i) :
    0 < radius block S n i x := by
  have diff : site block S n i x ≠ x := by
    intro h
    have alt := site_spec block S n i x
    rw [h] at alt
    exact alt.elim (by omega) (fun a => free a.1)
  unfold radius Nat.dist
  omega

theorem free_of_close (hw : w ≤ n) (same : block w = block x)
    (close : Nat.dist x w < radius block S n i x) : w ∉ S i := by
  intro mem
  exact Nat.not_le_of_gt close ((has_site block S n i x).choose_spec.2 w
    (mem_insert_of_mem (mem_filter.mpr ⟨mem,hw,same⟩)))

/-- A real obstacle is encoded in 0..n. The higher codes index blocks. -/
def code (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) : ℕ :=
  if site block S n i x = n+1 then n+1 + block x else site block S n i x

def side (x p : ℕ) : ℕ := if x < p then 0 else 1

abbrev Key := (ℕ × ℕ) × ℕ × ℕ

def key (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n : ℕ) (e : ℕ × ℕ) : Key :=
  ((e.1, code block S n e.1 e.2), side e.2 (site block S n e.1 e.2),
      Nat.log 2 (radius block S n e.1 e.2))

theorem code_eq (same : code block S n i x = code block S n i y) :
    site block S n i x = site block S n i y ∧ block x = block y := by
  have hx := site_spec block S n i x
  have hy := site_spec block S n i y
  unfold code at same
  split_ifs at same with a b c
  · exact ⟨a.trans b.symm,by omega⟩
  · have := (hy.resolve_left b).2.1
    omega
  · have := (hx.resolve_left a).2.1
    omega
  · have bx := (hx.resolve_left a).2.2
    have by' := (hy.resolve_left c).2.2
    exact ⟨same,bx.symm.trans ((congrArg block same).trans by')⟩

theorem same_dyad {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (e : Nat.log 2 a = Nat.log 2 b) :
    ∃ u, u ≤ a ∧ a < 2*u ∧ u ≤ b ∧ b < 2*u := by
  have bounds (v : ℕ) (hv : 0 < v) :
      2 ^ Nat.log 2 v ≤ v ∧ v < 2 * 2 ^ Nat.log 2 v := by
    refine ⟨Nat.pow_log_le_self _ hv.ne',?_⟩
    simpa only [pow_succ, Nat.mul_comm] using
      Nat.lt_pow_succ_log_self (b := 2) (by decide) v
  have h := bounds b hb
  rw [← e] at h
  exact ⟨_,(bounds a ha).1,(bounds a ha).2,h⟩

theorem key_close (hx : x ≤ n ∧ x ∉ S i) (hy : y ≤ n ∧ y ∉ S j)
    (same : key block S n (i,x) = key block S n (j,y)) :
    i = j ∧ block x = block y ∧
      Nat.dist x y < radius block S n i x ∧ Nat.dist x y < radius block S n j y := by
  simp only [key, Prod.mk.injEq] at same
  obtain ⟨⟨rfl,c⟩,s,l⟩ := same
  obtain ⟨p,b⟩ := code_eq c
  obtain ⟨u,a1,a2,b1,b2⟩ :=
    same_dyad (radius_pos block hx.1 hx.2) (radius_pos block hy.1 hy.2) l
  refine ⟨rfl,b,?_⟩
  unfold side at s
  unfold radius Nat.dist at a1 a2 b1 b2 ⊢
  rw [p] at s a1 a2 ⊢
  split_ifs at s <;> omega

def charges (Q : Points) (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n : ℕ) : Points :=
  ((pairs Q block).image (fun e => (e.1,n+1+e.2))) ∪
    ((Q.image Prod.fst).biUnion (fun i => (S i).image (fun w => (i,w))))

theorem charges_le (Q : Points) (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n : ℕ) :
    (charges Q block S n).card ≤ (pairs Q block).card + cost Q S := by
  unfold charges cost
  exact (card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_biUnion_le.trans
      (sum_le_sum (fun _ _ => card_image_le))))

theorem code_mem (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n : ℕ) (h : (i,x) ∈ Q) :
    (i, code block S n i x) ∈ charges Q block S n := by
  unfold code
  split
  · exact mem_union_left _ (mem_image.mpr
      ⟨(i,block x),mem_pairs.mpr ⟨x,h,rfl⟩,rfl⟩)
  · rename_i diff
    have hs := ((site_spec block S n i x).resolve_left diff).1
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_image_of_mem Prod.fst h,mem_image.mpr ⟨_,hs,rfl⟩⟩)

theorem keys_le (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (bd : ∀ e ∈ Q, e.2 ≤ n) :
    (Q.image (key block S n)).card ≤
      2 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1) := by
  have sub : Q.image (key block S n) ⊆
      charges Q block S n ×ˢ (range 2 ×ˢ range (Nat.log 2 (n+1) + 1)) := by
    intro k hk
    obtain ⟨⟨i,x⟩,h,rfl⟩ := mem_image.mp hk
    refine mem_product.mpr ⟨code_mem block S n h,mem_product.mpr ⟨?_,?_⟩⟩
    · apply mem_range.mpr
      change side x (site block S n i x) < 2
      unfold side
      split <;> decide
    · apply mem_range.mpr
      change Nat.log 2 (radius block S n i x) < _
      exact Nat.lt_succ_of_le (Nat.log_mono_right (radius_le block S n i x (bd _ h)))
  refine (card_le_card sub).trans ?_
  rw [card_product, card_product, card_range, card_range, ← Nat.mul_assoc, Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (charges_le Q block S n))

end LargeTransversals.Upper.Search.Clear

end

end

section

noncomputable section

/-!
# Points with two nearby witnesses

Only the first and last point within each dyadic group can lack a
witness on a given side. The shorter of two such brackets is private
obstacle free for both labels.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset

variable {block : ℕ → ℕ} {S : ℕ → Finset ℕ} {n i j x y z l r : ℕ} {Q : Points}

structure Interior (Q : Points) (block : ℕ → ℕ) (S : ℕ → Finset ℕ) (n i x : ℕ) : Prop where
  left : ∃ l, (i,l) ∈ Q ∧ block l = block x ∧ l < x ∧ x - l < radius block S n i x
  right : ∃ r, (i,r) ∈ Q ∧ block x = block r ∧ x < r ∧ r - x < radius block S n i x

theorem exceptions (block : ℕ → ℕ) (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1) :
    ∃ B : Points, B.card ≤
        4 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1) ∧
      ∀ i x, (i,x) ∈ Q → (i,x) ∉ B → Interior Q block S n i x := by
  let k := key block S n
  let K := Q.image k
  have ext : ∀ u ∈ K, ∃ a b : ℕ × ℕ, a ∈ Q ∧ b ∈ Q ∧ k a = u ∧ k b = u ∧
      ∀ p ∈ Q, k p = u → a.2 ≤ p.2 ∧ p.2 ≤ b.2 := by
    intro u hu
    obtain ⟨e,he,eu⟩ := mem_image.mp hu
    let R := Q.filter (fun p => k p = u)
    have h : R.Nonempty := ⟨e,mem_filter.mpr ⟨he,eu⟩⟩
    obtain ⟨a,ha,la⟩ := R.exists_min_image Prod.snd h
    obtain ⟨b,hb,rb⟩ := R.exists_max_image Prod.snd h
    obtain ⟨aq,ae⟩ := mem_filter.mp ha
    obtain ⟨bq,be⟩ := mem_filter.mp hb
    exact ⟨a,b,aq,bq,ae,be,fun p hp e => ⟨la p (mem_filter.mpr ⟨hp,e⟩),
      rb p (mem_filter.mpr ⟨hp,e⟩)⟩⟩
  choose! a b ext using ext
  refine ⟨K.image a ∪ K.image b,?_,?_⟩
  · have h := (card_union_le (K.image a) (K.image b)).trans
      (Nat.add_le_add card_image_le card_image_le)
    have bound : K.card ≤ 2 * ((pairs Q block).card + cost Q S) * (Nat.log 2 (n+1) + 1) :=
      keys_le block S (fun e he => (bd e he).1)
    refine h.trans ((Nat.add_le_add bound bound).trans ?_)
    exact le_of_eq (by ring)
  · intro c v hv good
    let u := k (c,v)
    have hu : u ∈ K := mem_image_of_mem k hv
    obtain ⟨ha,hb,ae,be,limits⟩ := ext u hu
    obtain ⟨la,rb⟩ := limits (c,v) hv rfl
    have left : (a u).2 < v := by
      refine lt_of_le_of_ne la ?_
      intro val
      have eq : a u = (c,v) := Prod.ext (congrArg (fun p : Key => p.1.1) ae) val
      exact good (mem_union_left _ (mem_image.mpr ⟨u,hu,eq⟩))
    have right : v < (b u).2 := by
      refine lt_of_le_of_ne rb ?_
      intro val
      have eq : b u = (c,v) := Prod.ext (congrArg (fun p : Key => p.1.1) be) val.symm
      exact good (mem_union_right _ (mem_image.mpr ⟨u,hu,eq⟩))
    obtain ⟨ai,ablock,_,aclose⟩ := key_close (bd _ ha) (bd _ hv) ae
    obtain ⟨bi,bblock,_,bclose⟩ := key_close (bd _ hb) (bd _ hv) be
    change (a u).1 = c at ai
    change (b u).1 = c at bi
    have amem : (c,(a u).2) ∈ Q := by rw [← ai]; exact ha
    have bmem : (c,(b u).2) ∈ Q := by rw [← bi]; exact hb
    change Nat.dist (a u).2 v < radius block S n c v at aclose
    change Nat.dist (b u).2 v < radius block S n c v at bclose
    unfold Nat.dist at aclose bclose
    exact ⟨⟨_,amem,ablock,left,by omega⟩,⟨_,bmem,bblock.symm,right,by omega⟩⟩

theorem free_span (conv : Convex block n) (hr : r ≤ n) (bl : block l = block x)
    (br : block x = block r) (lx : l ≤ x) (xr : x ≤ r)
    (nearL : x - l < radius block S n i x) (nearR : r - x < radius block S n i x) :
    Disjoint (Icc l r) (S i) := by
  refine disjoint_left.mpr ?_
  intro w hw
  obtain ⟨lw,wr⟩ := mem_Icc.mp hw
  have same := conv l w r lw wr hr (bl.trans br)
  exact free_of_close (wr.trans hr) (same.symm.trans bl) (by unfold Nat.dist; omega)

/-- For coincident contacts, the shorter bracket avoids both private lists. -/
theorem NoDouble.order (free : NoDouble Q block S) (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1)
    (hi : (i,x) ∈ Q) (hj : (j,x) ∈ Q) (a : Interior Q block S n i x)
    (le : radius block S n i x ≤ radius block S n j x) : i = j := by
  by_contra ne
  obtain ⟨l,hl,bl,lx,dl⟩ := a.left
  obtain ⟨r,hr,br,xr,dr⟩ := a.right
  apply free i j l x r ne hl hj hr hi lx xr bl br
  exact disjoint_union_right.mpr
    ⟨free_span conv (bd _ hr).1 bl br lx.le xr.le dl dr,
     free_span conv (bd _ hr).1 bl br lx.le xr.le (dl.trans_le le) (dr.trans_le le)⟩

theorem NoDouble.unique (free : NoDouble Q block S) (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1)
    (hi : (i,x) ∈ Q) (hj : (j,x) ∈ Q) (a : Interior Q block S n i x)
    (b : Interior Q block S n j x) : i = j := by
  rcases le_total (radius block S n i x) (radius block S n j x) with le | le
  · exact free.order conv bd hi hj a le
  · exact (free.order conv bd hj hi b le).symm

/-- Consecutive interior representatives within a block have the same label. -/
theorem NoTriple.neighbors (free : NoTriple Q block S) (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1)
    (uniq : ∀ i j x, (i,x) ∈ Q → (j,x) ∈ Q → i = j)
    (hi : (i,x) ∈ Q) (hj : (j,y) ∈ Q) (xy : x < y) (same : block x = block y)
    (a : Interior Q block S n i x) (b : Interior Q block S n j y)
    (next : ∀ c z, (c,z) ∈ Q → block x = block z → x < z → y ≤ z) : i = j := by
  by_contra ne
  rcases le_total (radius block S n i x) (radius block S n j y) with le | le
  · obtain ⟨r,hr,br,xr,dr⟩ := a.right
    have yr : y < r := by
      refine lt_of_le_of_ne (next i r hr br xr) ?_
      exact fun eq => ne (uniq _ _ _ hr (eq ▸ hj))
    apply free i j x y r ne hi hj hr xy yr same (same.symm.trans br)
    exact disjoint_union_right.mpr
      ⟨free_span conv (bd _ hr).1 rfl br le_rfl xr.le (by omega) dr,
       free_span conv (bd _ hr).1 same (same.symm.trans br) xy.le yr.le (by omega) (by omega)⟩
  · obtain ⟨l,hl,bl,ly,dl⟩ := b.left
    have lx : l < x := by
      rcases lt_trichotomy l x with lt | eq | gt
      · exact lt
      · exact False.elim (ne (uniq _ _ _ hi (eq ▸ hl)))
      · exact False.elim ((Nat.not_le_of_gt ly) (next j l hl (same.trans bl.symm) gt))
    apply free j i l x y (Ne.symm ne) hl hi hj lx xy (bl.trans same.symm) same
    exact disjoint_union_right.mpr
      ⟨free_span conv (bd _ hj).1 bl rfl ly.le le_rfl dl (by omega),
       free_span conv (bd _ hj).1 (bl.trans same.symm) same lx.le xy.le (by omega) (by omega)⟩

end LargeTransversals.Upper.Search.Clear

end

end

section

noncomputable section

/-!
# Counting runs after global subdivision

Choose one point per occupied label-slot pair. Consecutive points of
different labels force a private exception at one endpoint. Consecutive
points of the same label instead force a global cut. Assign the remaining
points to the preceding exception or cut or to their own block.
-/

namespace LargeTransversals.Upper.Search.Clear
open Finset
variable {Q R : Points} {block slot : ℕ → ℕ} {walls : Finset ℕ} {S : ℕ → Finset ℕ} {n : ℕ}

theorem representatives (Q : Points) (slot : ℕ → ℕ) :
    ∃ R : Points, R ⊆ Q ∧ R.card = (pairs Q slot).card ∧
      ∀ i x y, (i,x) ∈ R → (i,y) ∈ R → slot x = slot y → x = y := by
  let p : ℕ × ℕ → ℕ × ℕ := fun e => (e.1,slot e.2)
  let K := pairs Q slot
  have rep : ∀ q ∈ K, ∃ e ∈ Q, p e = q := fun _ h => mem_image.mp h
  choose! r spec using rep
  have ret : ∀ q ∈ K.image r, r (p q) = q := by
    intro q h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [(spec a ha).2]
  refine ⟨K.image r,?_,?_,?_⟩
  · intro q h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (spec a ha).1
  · apply card_image_of_injOn
    intro a ha b hb h
    exact (spec a ha).2.symm.trans ((congrArg p h).trans (spec b hb).2)
  · intro i x y hx hy same
    have e : p (i,x) = p (i,y) := Prod.ext rfl same
    exact congrArg Prod.snd ((ret _ hx).symm.trans ((congrArg r e).trans (ret _ hy)))

/-- The zero coordinate stands for the left end and need not be an actual wall. -/
def preceding (walls : Finset ℕ) (block : ℕ → ℕ) (x : ℕ) : ℕ :=
  (insert 0 (walls.filter (fun c => block x = block c ∧ c ≤ x))).max'
    ⟨0,mem_insert_self _ _⟩

theorem preceding_spec (walls : Finset ℕ) (block : ℕ → ℕ) (x : ℕ) :
    preceding walls block x = 0 ∨
      preceding walls block x ∈ walls ∧
      block x = block (preceding walls block x) ∧ preceding walls block x ≤ x := by
  unfold preceding
  exact (mem_insert.mp (max'_mem _ _)).imp_right mem_filter.mp

theorem preceding_lt {x y : ℕ} (same : block x = block y)
    (sep : ∃ c ∈ walls, block x = block c ∧ x < c ∧ c ≤ y) :
    preceding walls block x < preceding walls block y := by
  obtain ⟨c,hc,bc,xc,cy⟩ := sep
  have le : preceding walls block x ≤ x :=
    (preceding_spec walls block x).elim (by omega) (fun h => h.2.2)
  exact (le.trans_lt xc).trans_le (le_max' _ c
    (mem_insert_of_mem (mem_filter.mpr ⟨hc,same.symm.trans bc,cy⟩)))

theorem separated_le (uniq : ∀ i j x, (i,x) ∈ R → (j,x) ∈ R → i = j)
    (sep : ∀ i x j y, (i,x) ∈ R → (j,y) ∈ R → x < y → block x = block y →
      ∃ c ∈ walls, block x = block c ∧ x < c ∧ c ≤ y) :
    R.card ≤ (pairs R block).card + walls.card := by
  let marks := ((pairs R block).image (fun p => (p.2,0))) ∪
    walls.image (fun c => (block c,c))
  let mark (p : ℕ × ℕ) := (block p.2,preceding walls block p.2)
  have maps : Set.MapsTo mark R marks := by
    rintro ⟨i,x⟩ hx
    change (block x,preceding walls block x) ∈ marks
    rcases preceding_spec walls block x with e | ⟨h,hb,_⟩
    · rw [e]
      exact mem_union_left _ (mem_image.mpr
        ⟨(i,block x),mem_pairs.mpr ⟨x,hx,rfl⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,h,Prod.ext hb.symm rfl⟩)
  have inj : Set.InjOn mark R := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    obtain ⟨same,prior⟩ : block x = block y ∧
        preceding walls block x = preceding walls block y := Prod.mk.inj eq
    rcases lt_trichotomy x y with lt | rfl | gt
    · exact False.elim ((preceding_lt same (sep _ _ _ _ hx hy lt same)).ne prior)
    · exact Prod.ext (uniq _ _ _ hx hy) rfl
    · exact False.elim
        ((preceding_lt same.symm (sep _ _ _ _ hy hx gt same.symm)).ne prior.symm)
  exact (card_le_card_of_injOn mark maps inj).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem NoTriple.subset (h : NoTriple Q block S) (sub : R ⊆ Q) : NoTriple R block S := by
  intro i j x y z ne hx hy hz
  exact h i j x y z ne (sub hx) (sub hy) (sub hz)

theorem NoDouble.subset (h : NoDouble Q block S) (sub : R ⊆ Q) : NoDouble R block S := by
  intro i j x y z ne hx hy hz hw
  exact h i j x y z ne (sub hx) (sub hy) (sub hz) (sub hw)

theorem Cuts.subset (h : Cuts Q block slot walls) (sub : R ⊆ Q) : Cuts R block slot walls := by
  intro i x y hx hy
  exact h i x y (sub hx) (sub hy)

theorem NoTriple.separate (free : NoTriple Q block S) (conv : Convex block n)
    (bd : ∀ e ∈ Q, e.2 ≤ n ∧ e.2 ∉ S e.1)
    (uniq : ∀ i j x, (i,x) ∈ Q → (j,x) ∈ Q → i = j)
    (rep : ∀ i x y, (i,x) ∈ Q → (i,y) ∈ Q → slot x = slot y → x = y)
    (split : Cuts Q block slot walls)
    (B : Points) (int : ∀ i x, (i,x) ∈ Q → (i,x) ∉ B → Interior Q block S n i x) :
    (Q \ B).card ≤ (pairs Q block).card + (walls.card + B.card) := by
  have sep : ∀ i x j z, (i,x) ∈ Q \ B → (j,z) ∈ Q \ B → x < z → block x = block z →
      ∃ c ∈ walls ∪ B.image Prod.snd, block x = block c ∧ x < c ∧ c ≤ z := by
    intro i x j z hx hz xz same
    obtain ⟨hi,hgood⟩ := mem_sdiff.mp hx
    let R := Q.filter (fun p => block x = block p.2 ∧ x < p.2)
    have zmem : (j,z) ∈ R := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,same,xz⟩
    obtain ⟨⟨a,y⟩,hy,left⟩ := R.exists_min_image Prod.snd ⟨_,zmem⟩
    obtain ⟨ha,same',xy⟩ := mem_filter.mp hy
    have yz : y ≤ z := left (j,z) zmem
    by_cases bad : (a,y) ∈ B
    · exact ⟨y,mem_union_right _ (mem_image_of_mem Prod.snd bad),same',xy,yz⟩
    have eq := free.neighbors conv bd uniq hi ha xy same' (int i x hi hgood) (int a y ha bad)
      (fun c w hw ew xw => left (c,w) (mem_filter.mpr ⟨hw,ew,xw⟩))
    subst a
    obtain ⟨c,hc,xc,cy⟩ := split i x y hi ha xy same'
      (fun e => xy.ne (rep _ _ _ hi ha e))
    exact ⟨c,mem_union_left _ hc,conv x c y xc.le cy (bd _ ha).1 same',xc,cy.trans yz⟩
  have unique : ∀ i j x, (i,x) ∈ Q \ B → (j,x) ∈ Q \ B → i = j :=
    fun i j x hi hj => uniq i j x (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
  exact (separated_le unique sep).trans (Nat.add_le_add
    (card_le_card (pairs_mono sdiff_subset _)) ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)))

end LargeTransversals.Upper.Search.Clear

end

end
