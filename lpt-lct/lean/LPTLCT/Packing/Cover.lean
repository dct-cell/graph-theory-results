module

public import LPTLCT.Packing.Cuts
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

section

/-!
# The intersecting case after removing singleton members

Each singleton outside the boundary pays for covering its own vertex.
If a larger member survives these choices and misses the boundary, it
pays for the local bound on all larger members. The remaining singletons
then lie on the boundary and miss every chosen witness.
-/

namespace LargeTransversals.Upper.Packing

open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {U D : Finset V} {F : Set (Finset V)} {a b : ℝ}

theorem clique (localBd : Local G a b) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (sub : ∀ A ∈ F, A ⊆ U) (h : ∀ A ∈ F, Deficit G A 0)
    (cl : ∀ A ∈ F, 2 ≤ A.card → ∀ B ∈ F, 2 ≤ B.card → ¬ Disjoint A B) :
    ∃ T P, Account F U D a b T P := by
  classical
  let S := univ.filter fun x : V => ({x} : Finset V) ∈ F ∧ x ∉ D
  let W := S.image fun x => ({x} : Finset V)
  have single : ∀ x, x ∈ S ↔ ({x} : Finset V) ∈ F ∧ x ∉ D := by
    intro x
    simp only [S,mem_filter,mem_univ,true_and]
  have pack : Pack F W := by
    constructor
    · intro A hA
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact ((single _).mp hx).1
    · intro A hA B hB ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
      rw [disjoint_singleton_left,mem_singleton]
      exact fun eq => ne (eq ▸ rfl)
  have away : ∀ A ∈ W, Disjoint A D := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
    exact disjoint_singleton_left.mpr ((single _).mp hx).2
  have fresh : ∀ A : Finset V, Disjoint A S → ∀ B ∈ W, Disjoint A B := by
    intro A d B hB
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    exact d.mono_right (singleton_subset_iff.mpr hx)
  have small : ∀ A ∈ F, Disjoint A S → ¬ 2 ≤ A.card → A ⊆ D := by
    intro A hf d one
    have pos := card_pos.mpr (h A hf).nonempty
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    rw [singleton_subset_iff]
    exact by_contradiction fun hx =>
      disjoint_singleton_left.mp d ((single x).mpr ⟨hf,hx⟩)
  have count : W.card = S.card := by
    apply card_image_of_injective
    intro x y e
    exact singleton_injective e
  have bill : (S.card : ℝ) ≤ a * W.card := by
    rw [count]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) ha
  by_cases extra : ∃ B ∈ F, 2 ≤ B.card ∧ Disjoint B S ∧ Disjoint B D
  · obtain ⟨B,hB,big,bs,bd⟩ := extra
    let E := {A | A ∈ F ∧ 2 ≤ A.card}
    have inter : Intersecting E := fun A hA C hC => cl A hA.1 hA.2 C hC.1 hC.2
    obtain ⟨T,cover,cost⟩ := localBd U E (fun A hA => sub A hA.1)
      (fun A hA => h A hA.1) inter
    have saved : ∀ A ∈ F, Disjoint A (S ∪ T) → A ⊆ D := by
      intro A hf d
      obtain ⟨dS,dT⟩ := Finset.disjoint_union_right.mp d
      exact small A hf dS (fun large => cover A ⟨hf,large⟩ dT)
    have new : B ∉ W := by
      intro hw
      obtain ⟨x,_,e⟩ := mem_image.mp hw
      rw [← e,card_singleton] at big
      omega
    refine ⟨S ∪ T,insert B W,⟨?_,?_⟩,?_,?_,?_,?_⟩
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact hB
      · exact pack.mem C hc
    · intro A hA C hC ne
      rcases mem_insert.mp hA with rfl | oldA <;> rcases mem_insert.mp hC with rfl | oldC
      · exact (ne rfl).elim
      · exact fresh _ bs C oldC
      · exact (fresh _ bs A oldA).symm
      · exact pack.sep _ oldA _ oldC ne
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact bd
      · exact away _ hA
    · intro A hf d ad
      obtain ⟨x,hx⟩ := (h A hf).nonempty
      exact Finset.disjoint_left.mp ad hx (saved A hf d hx)
    · intro A hf d C hC
      rcases mem_insert.mp hC with rfl | hC
      · exact bd.symm.mono_left (saved A hf d)
      · exact fresh _ (Finset.disjoint_union_right.mp d).1 C hC
    · have cap : ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) := by
        exact_mod_cast card_union_le S T
      rw [card_insert_of_notMem new,Nat.cast_add,Nat.cast_one]
      linarith only [cap,bill,cost]
  · refine ⟨S,W,pack,away,?_,fun A _ => fresh A,?_⟩
    · intro A hf d ad
      have one := small A hf d (fun big => extra ⟨A,hf,big,d,ad⟩)
      obtain ⟨x,hx⟩ := (h A hf).nonempty
      exact Finset.disjoint_left.mp ad hx (one hx)
    · exact bill.trans (le_add_of_nonneg_right (mul_nonneg hb (Nat.cast_nonneg _)))

end LargeTransversals.Upper.Packing

end

section

/-!
# Combining two partial covers

Members charged on the first shore are entirely outside the second
shore. Survivors are separated from these members and have a nonempty
trace on the second shore. Taking one original representative of each
charged second trace gives a packing of the sum of the two sizes.
-/

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
  {U D L R A B T₁ T₂ : Finset V} {F : Set (Finset V)}
  {P₁ P₂ : Finset (Finset V)} {a b : ℝ}

private theorem shore_cost (s : Split G L R) (U : Finset V) :
    (U ∩ L).card - 1 + ((U ∩ R).card - 1) ≤ U.card - 1 := by
  have union : (U ∩ L) ∪ (U ∩ R) = U := by
    ext v
    simp only [mem_union,mem_inter]
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (s.full v).imp (fun hl => ⟨h,hl⟩) (fun hr => ⟨h,hr⟩)⟩
  have small : ((U ∩ L) ∩ (U ∩ R)).card ≤ 1 := by
    refine (card_le_card ?_).trans s.small
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).2,
      (mem_inter.mp (mem_inter.mp hv).2).2⟩
  have add := card_union_add_card_inter (U ∩ L) (U ∩ R)
  rw [union] at add
  have l : (U ∩ L).card ≤ U.card := card_le_card inter_subset_left
  have r : (U ∩ R).card ≤ U.card := card_le_card inter_subset_left
  omega

private theorem survives (s : Split G L R)
    (h : ∀ A ∈ F, Deficit G A 0)
    (first : Account (shore F L) (U ∩ L) (L ∩ R) a b T₁ P₁)
    (ha : A ∈ avoiding F T₁) :
    (A ∩ R).Nonempty ∧ ∀ B ∈ P₁, Disjoint A B := by
  have full : ∀ B ∈ P₁, B ⊆ L := by
    intro B hb
    obtain ⟨_,_,_,rfl⟩ := first.pack.mem B hb
    exact inter_subset_right
  by_cases nz : (A ∩ L).Nonempty
  · have mem : A ∩ L ∈ shore F L := ⟨A,ha.1,nz,rfl⟩
    have away : Disjoint (A ∩ L) T₁ := ha.2.mono_left inter_subset_left
    obtain ⟨x,hx,xx⟩ := not_disjoint_iff.mp (first.boundary _ mem away)
    refine ⟨⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp xx).2⟩⟩,?_⟩
    intro B hb
    exact Finset.disjoint_left.mpr fun _ hy hv =>
      Finset.disjoint_left.mp (first.fresh _ mem away _ hb)
        (mem_inter.mpr ⟨hy,full B hb hv⟩) hv
  obtain ⟨x,hx⟩ := (h A ha.1).nonempty
  have xr := (s.full x).resolve_left (fun hl => nz ⟨x,mem_inter.mpr ⟨hx,hl⟩⟩)
  exact ⟨⟨x,mem_inter.mpr ⟨hx,xr⟩⟩,fun B hb =>
    Finset.disjoint_left.mpr fun y hy hv => nz ⟨y,mem_inter.mpr ⟨hy,full B hb hv⟩⟩⟩

/-- Choose one original member over each packed trace on the right. -/
private theorem representatives (s : Split G L R)
    (h : ∀ A ∈ F, Deficit G A 0)
    (p : Pack (shore (avoiding F T₁) R) P₂) :
    ∃ Q : Finset (Finset V), Pack (avoiding F T₁) Q ∧ Q.card = P₂.card ∧
      ∀ B ∈ Q, (B ∩ R).Nonempty ∧ B ∩ R ∈ P₂ := by
  choose f hf hn eq using fun i : ↥P₂ => p.mem i.val i.property
  have inj : Function.Injective f := by
    intro i j e
    exact Subtype.ext ((eq i).symm.trans ((congrArg (· ∩ R) e).trans (eq j)))
  refine ⟨P₂.attach.image f,⟨?_,?_⟩,?_,?_⟩
  · intro A ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hf i
  · intro A ha B hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine s.symm.separated (h _ (hf i).1) (h _ (hf j).1) (hn i) (hn j) ?_
    rw [eq i,eq j]
    exact p.sep _ i.property _ j.property (fun e => ne (congrArg f (Subtype.ext e)))
  · rw [card_image_of_injective _ inj,card_attach]
  · intro B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact ⟨hn i,(eq i).symm ▸ i.property⟩

/-- Process the left shore first, and lift the right witnesses from
members avoiding the first partial cover. -/
theorem paste (s : Split G L R) (sub : D ⊆ R)
    (h : ∀ A ∈ F, Deficit G A 0) (hb : 0 ≤ b)
    (first : Account (shore F L) (U ∩ L) (L ∩ R) a b T₁ P₁)
    (second : Account (shore (avoiding F T₁) R) (U ∩ R) D a b T₂ P₂) :
    ∃ T P, Account F U D a b T P := by
  have whole (A) (ha : A ∈ P₁) : A ∈ F ∧ Disjoint A R := by
    obtain ⟨B,fb,nz,rfl⟩ := first.pack.mem _ ha
    obtain ⟨eq,d⟩ := s.inside (h B fb) nz (first.away _ ha)
    exact ⟨eq.symm ▸ fb,d.mono_left inter_subset_left⟩
  obtain ⟨Q,pack,card,tr⟩ := representatives s h second.pack
  have cross (A) (ha : A ∈ Q) (B) (hb : B ∈ P₁) : Disjoint A B :=
    (survives s h first (pack.mem _ ha)).2 _ hb
  have dis : Disjoint P₁ Q := by
    refine Finset.disjoint_left.mpr ?_
    intro A ha qa
    obtain ⟨x,hx⟩ := (h A (whole A ha).1).nonempty
    exact Finset.disjoint_left.mp (cross A qa A ha) hx hx
  have live (A) (ha : A ∈ F) (d : Disjoint A (T₁ ∪ T₂)) :
      A ∩ R ∈ shore (avoiding F T₁) R ∧ Disjoint (A ∩ R) T₂ ∧
      (A ∩ R).Nonempty ∧ ∀ B ∈ P₁, Disjoint A B := by
    obtain ⟨d₁,d₂⟩ := disjoint_union_right.mp d
    have ok := survives s h first (mem_avoiding.mpr ⟨ha,d₁⟩)
    exact ⟨⟨A,⟨ha,d₁⟩,ok.1,rfl⟩,d₂.mono_left inter_subset_left,ok⟩
  refine ⟨T₁ ∪ T₂,P₁ ∪ Q,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro A ha
    exact (mem_union.mp ha).elim (fun a => (whole _ a).1) (fun a => (pack.mem _ a).1)
  · intro A ha B hB ne
    rcases mem_union.mp ha with l | r <;> rcases mem_union.mp hB with l' | r'
    · exact first.pack.sep _ l _ l' ne
    · exact (cross B r' A l).symm
    · exact cross A r B l'
    · exact pack.sep _ r _ r' ne
  · intro A ha
    rcases mem_union.mp ha with l | r
    · exact (whole _ l).2.mono_right sub
    exact Finset.disjoint_left.mpr fun _ hx hd =>
      Finset.disjoint_left.mp (second.away _ (tr _ r).2) (mem_inter.mpr ⟨hx,sub hd⟩) hd
  · intro A ha d all
    obtain ⟨mem,dt,_,_⟩ := live A ha d
    exact second.boundary _ mem dt (all.mono_left inter_subset_left)
  · intro A ha d B hB
    obtain ⟨mem,dt,nz,old⟩ := live A ha d
    rcases mem_union.mp hB with l | r
    · exact old B l
    exact s.symm.separated (h A ha) (h B (pack.mem _ r).1) nz (tr _ r).1
      (second.fresh _ mem dt _ (tr _ r).2)
  · rw [card_union_of_disjoint dis,card,Nat.cast_add]
    have union : ((T₁ ∪ T₂).card : ℝ) ≤ T₁.card + (T₂.card : ℝ) := by
      exact_mod_cast card_union_le T₁ T₂
    have size : (((U ∩ L).card - 1 : ℕ) : ℝ) + (((U ∩ R).card - 1 : ℕ) : ℝ) ≤
        ((U.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast shore_cost s U
    linarith only [union,first.cost,second.cost,mul_le_mul_of_nonneg_left size hb]

end LargeTransversals.Upper.Packing

end

section

namespace LargeTransversals.Upper.Packing
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {U D : Finset V} {F : Set (Finset V)} {a b : ℝ}

/-- Charge only a packing on the first side. The second side is charged
after all the members hit by the first cover have been removed. -/
theorem account (localBd : Local G a b) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (bd : D.card ≤ 1) (sub : ∀ A ∈ F, A ⊆ U) (good : ∀ A ∈ F, Deficit G A 0) :
    ∃ T P, Account F U D a b T P := by
  induction U using Finset.strongInductionOn generalizing F D with
  | _ U ih =>
    by_cases cl : ∀ A ∈ F, 2 ≤ A.card → ∀ B ∈ F, 2 ≤ B.card → ¬ Disjoint A B
    · exact clique localBd ha hb sub good cl
    push Not at cl
    obtain ⟨A,hA,ha',B,hB,hb',sep⟩ := cl
    obtain ⟨L,R,s,d,ltL,ltR⟩ := split_of_disjoint (good _ hA) (good _ hB)
      ha' hb' sep (sub _ hA) (sub _ hB) bd
    have work (L R : Finset V) (s : Split G L R) (lt : (U ∩ L).card < U.card)
        (E : Set (Finset V)) (e : E ⊆ F) (C : Finset V) (small : C.card ≤ 1) :
        ∃ T P, Account (shore E L) (U ∩ L) C a b T P := by
      have proper : U ∩ L ⊂ U := ⟨inter_subset_left,fun h => (card_le_card h).not_gt lt⟩
      refine ih _ proper small ?_ ?_
      · rintro _ ⟨X,hX,_,rfl⟩
        exact inter_subset_inter (sub X (e hX)) (Subset.refl _)
      · rintro _ ⟨X,hX,nz,rfl⟩
        exact s.restrict (good _ (e hX)) nz
    obtain ⟨T₁,_,first⟩ := work L R s ltL F (Set.Subset.refl _) _ s.small
    obtain ⟨_,_,second⟩ := work R L s.symm ltR (avoiding F T₁) (fun _ e => e.1) D bd
    exact paste s d good hb first second

/-- Any affine upper bound a + b (u - 1) for intersecting families on
u vertices extends to a ν + b (n - 1) for arbitrary families. -/
theorem transfer (localBd : Local G a b) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (good : ∀ A ∈ F, Deficit G A 0) :
    (τ F : ℝ) ≤ a * number F + b * ((Fintype.card V - 1 : ℕ) : ℝ) := by
  obtain ⟨T,P,h⟩ := account (U := univ) (D := ∅) localBd ha hb (by simp)
    (fun _ _ => subset_univ _) good
  have hit : Pairs.Hits 1 F T :=
    hits_iff.mpr fun A hA miss => h.boundary A hA miss (by simp)
  have charge := h.cost
  rw [card_univ] at charge
  refine le_trans (by exact_mod_cast τ_le hit : (τ F : ℝ) ≤ T.card) (charge.trans ?_)
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast h.pack.le)
    (zero_le_one.trans ha)) _

end LargeTransversals.Upper.Packing

end

section

namespace LargeTransversals.Upper.Packing

open Finset SimpleGraph Real Filter

variable {α : ℝ}

private theorem price {x : ℝ} (hx : 1 ≤ x) (pos : 0 ≤ α) (cap : α ≤ 1)
    {N : ℕ} {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ)^α ≤ (N : ℝ) + x ^ α + x ^ (α-1) * ((t-1 : ℕ) : ℝ) := by
  have x0 : 0 < x := zero_lt_one.trans_le hx
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have t0 := zero_lt_one.trans_le t1
  have N0 : (0:ℝ) ≤ N := by positivity
  rcases le_total (t:ℝ) x with low|high
  · have h := rpow_le_rpow t0.le low pos
    exact h.trans (le_add_of_le_of_nonneg (by linarith only [N0]) (by positivity))
  have h := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos x0 high (sub_nonpos.mpr cap)) t0.le
  rw [rpow_sub_one t0.ne',div_mul_cancel₀ _ t0.ne'] at h
  have step := rpow_le_rpow_of_exponent_le hx (show α - 1 ≤ α by linarith)
  rw [Nat.cast_sub ht,Nat.cast_one]
  linarith

/-- Transfer a power estimate without requiring a lower bound on the
order of each side of a separation. -/
theorem uniform_of_exponent (main : Exponent α) (pos : 0 ≤ α) (cap : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)), F.Nonempty →
      (∀ A ∈ F, Deficit G A 0) →
      (τ F : ℝ) ≤ C * number F * ((Fintype.card V:ℝ) / number F)^α := by
  obtain ⟨N,large⟩ := main
  refine ⟨N+2,by positivity,?_⟩
  intro V dec fin G F ne good
  let n : ℝ := Fintype.card V
  let p : ℝ := number F
  let x : ℝ := n/p
  have pp : 0 < p := by
    unfold p
    exact_mod_cast number_pos ne
  have hx : 1 ≤ x := by
    apply (one_le_div pp).mpr
    unfold p n
    exact_mod_cast number_le good
  have hp := zero_lt_one.trans_le hx
  have cost : Local G ((N:ℝ) + x^α) (x^(α-1)) :=
    local_of_power (le_add_of_nonneg_right (by positivity)) (by positivity) large
      (fun _ h => price hx pos cap h)
  have xp := one_le_rpow hx pos
  have a := transfer cost (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity) good
  have n0 : (((Fintype.card V-1:ℕ) : ℝ)) ≤ n := by
    unfold n
    exact_mod_cast Nat.sub_le (Fintype.card V) 1
  have xp' : x^(α-1) * n = x^α * p := by
    calc
      _ = x^(α-1) * (x*p) := by rw [show x*p = n from div_mul_cancel₀ _ pp.ne']
      _ = _ := by rw [← mul_assoc,← rpow_add_one hp.ne',sub_add_cancel]
  calc
    (τ F:ℝ) ≤ ((N:ℝ) + x^α)*p + x^(α-1)*n :=
      a.trans (add_le_add_right (mul_le_mul_of_nonneg_left n0 (by positivity)) _)
    _ ≤ (N+2:ℝ)*p*x^α := by
      rw [xp']
      have h := mul_le_mul_of_nonneg_left xp (show 0 ≤ (N:ℝ)*p by positivity)
      linarith

/-- Write the asymptotic estimate in terms of the average order n/ν.
The threshold depends on ε alone. -/
theorem large_ratio (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V]
      (G : SimpleGraph V) (F : Set (Finset V)), F.Nonempty →
      (∀ A ∈ F, Deficit G A 0) → N * number F ≤ Fintype.card V →
      (τ F:ℝ) < number F * ((Fintype.card V:ℝ) / number F)^(1/3 + ε) := by
  let δ : ℝ := min (ε/2) (1/3)
  have dpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have dle : δ ≤ 1/3 := min_le_right _ _
  have diff : 0 < ε-δ := by linarith [show δ ≤ ε/2 from min_le_left _ _]
  obtain ⟨C,_,all⟩ := uniform_of_exponent (intersecting_upper δ dpos)
    (by positivity) (by linarith)
  obtain ⟨x₀,hx⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop diff).eventually (eventually_gt_atTop C))
  obtain ⟨N,hN⟩ := exists_nat_gt x₀
  refine ⟨N,?_⟩
  intro V dec fin G F ne good high
  have hp : (0:ℝ) < number F := by exact_mod_cast number_pos ne
  let x : ℝ := (Fintype.card V:ℝ) / number F
  have step : (N:ℝ) ≤ x := (le_div_iff₀ hp).mpr (by exact_mod_cast high)
  have big := hx x (hN.le.trans step)
  have x0 : 0 < x := zero_lt_one.trans_le ((one_le_div hp).mpr
    (by exact_mod_cast number_le good))
  refine (all G F ne good).trans_lt ?_
  calc
    C * number F * x^(1/3+δ) < x^(ε-δ) * number F * x^(1/3+δ) := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right big hp) (by positivity)
    _ = (number F:ℝ) * x^(1/3+ε) := by
      rw [mul_comm _ (number F:ℝ),mul_assoc,← rpow_add x0]
      congr 2
      ring

end LargeTransversals.Upper.Packing

end

section

namespace LargeTransversals.Upper.Packing
open SimpleGraph Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- The supports of all nontrivial paths that are longest for their own
ends, allowing the pair of ends to vary. Every globally longest cycle can
be opened and is represented as well. -/
def tracks (G : SimpleGraph V) : Set (Finset V) :=
  {A | Deficit G A 0 ∧ 2 ≤ A.card}

theorem tracks_intersecting (h : TwoConnected G) : Intersecting (tracks G) := by
  intro A hA B hB
  exact not_disjoint_iff_nonempty_inter.mpr
    ((twoOn_univ_iff.mpr h).meet_of_small_deficit
      hA.1 hB.1 (subset_univ _) (subset_univ _) hA.2 hB.2 (by decide))

theorem hit_tracks (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], N ≤ Fintype.card W →
      ∀ H : SimpleGraph W, TwoConnected H →
        ∃ T : Finset W, (T.card:ℝ) < (Fintype.card W:ℝ)^(1/3+ε) ∧ Covers (tracks H) T := by
  obtain ⟨N,high⟩ := intersecting_upper ε pos
  refine ⟨N,?_⟩
  intro W _ _ size H conn
  have inter := tracks_intersecting conn
  obtain ⟨S,hit,eq,_⟩ := τ_minimum inter.empty_notMem
  have up := high size H _ inter (fun _ ha => ha.1)
  exact ⟨S,by rwa [eq],hits_iff.mp hit⟩

/-- One deletion makes the longest path length strictly smaller for
every pair of distinct surviving ends which remain connected. -/
theorem shorten_all (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ {W : Type} [DecidableEq W] [Fintype W], N ≤ Fintype.card W →
      ∀ H : SimpleGraph W, TwoConnected H →
        ∃ S : Finset W, (S.card:ℝ) < (Fintype.card W:ℝ)^(1/3+ε) ∧
          ∀ x y : W, x ≠ y → ∀ p : H.Walk x y, p.IsPath →
            (∀ v ∈ p.support, v ∉ S) → ∃ q : H.Walk x y, q.IsPath ∧ p.length < q.length := by
  obtain ⟨N,small⟩ := hit_tracks ε pos
  refine ⟨N,?_⟩
  intro W _ _ size H conn
  obtain ⟨T,sz,all⟩ := small size H conn
  refine ⟨T,sz,?_⟩
  intro x y ne p simple miss
  by_contra! no
  apply all p.support.toFinset
  · refine ⟨Or.inl ⟨x,y,p,simple,rfl,?_⟩,?_⟩
    · simpa using no
    rw [path_card simple]
    have h : 0 < p.length := path_length_pos ne
    omega
  exact Finset.disjoint_left.mpr fun _ h => miss _ (List.mem_toFinset.mp h)

end LargeTransversals.Upper.Packing

end
