module

public import LPTLCT.Packing.Transport

@[expose] public section

section

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {p t : ℕ} {G : SimpleGraph V}
  {z : V} {A : Finset (Space V p t)} {i : Fin p}

/-! ## Longest paths confined to one copy -/

/-- A connected support avoiding the center stays in its first block. -/
theorem confined (h : ConnectedOn (graph G z p t) A)
    (touch : (A ∩ block t i).Nonempty) (miss : center ∉ A) : A ⊆ block t i := by
  obtain ⟨x,hx⟩ := touch
  intro y hy
  obtain ⟨w,sub⟩ := h x (mem_inter.mp hx).1 y hy
  have clear : Disjoint w.support.toFinset {center} :=
    Finset.disjoint_left.mpr fun _ hv hv' => miss (mem_singleton.mp hv' ▸ sub hv)
  refine walk_propagate w (P := fun v => v ∈ block t i) ?_ clear (mem_inter.mp hx).2
  intro u v e hu no
  obtain ⟨a,rfl⟩ := mem_block.mp hu
  rcases v with ⟨j,b⟩ | _ | x
  · have eq : i = j := e.1
    subst j
    exact mem_block.mpr ⟨b,rfl⟩
  · exact (no (mem_singleton_self _)).elim
  contradiction

/-- Pull a confined longest path back to an optimal path of the base. -/
theorem best_in_copy (mem : A ∈ LongPaths (graph G z p t)) (sub : A ⊆ block t i) :
    ∃ R, Route.Best (Route.Path G) R ∧ R.verts.map (put t i) = A := by
  obtain ⟨Q,best,rfl⟩ := mem
  obtain ⟨R,good,eq⟩ := pull_path best.1 sub
  refine ⟨R,⟨good,?_⟩,eq⟩
  intro S path
  obtain ⟨S',path',e⟩ := lift_path path z t i
  have le := best.2 S' path'
  unfold Route.order at le
  rw [← eq,← e,card_map,card_map] at le
  exact le

/-- A second copy supplies a disjoint path of the very same order. -/
theorem no_single_copy (hp : 2 ≤ p) (c : G.Connected)
    (mem : A ∈ LongPaths (graph G z p t)) (sub : A ⊆ block t i) : False := by
  obtain ⟨Q,best,rfl⟩ := mem
  obtain ⟨R,path,eq⟩ := pull_path best.1 sub
  obtain ⟨j,_,ne⟩ := exists_mem_ne
    (by rw [card_univ,Fintype.card_fin]; exact hp : 1 < (univ : Finset (Fin p)).card) i
  obtain ⟨S,path',eq'⟩ := lift_path path z t j
  have same : Q.order = S.order := by
    unfold Route.order
    rw [← eq,← eq',card_map,card_map]
  have best' : Route.Best (Route.Path (graph G z p t)) S :=
    ⟨path',fun R hr => (best.2 R hr).trans_eq same⟩
  obtain ⟨x,hx⟩ := longestPaths_meet (connected c z p t) best best'
  rw [← eq,← eq'] at hx
  obtain ⟨u,_,hu⟩ := mem_map.mp (mem_inter.mp hx).1
  obtain ⟨v,_,hv⟩ := mem_map.mp (mem_inter.mp hx).2
  exact ne (Prod.mk.inj (Sum.inl.inj (hv.trans hu.symm))).1

/-- The family of longest paths is nonempty on any inhabited graph. -/
theorem has_long_path (G : SimpleGraph V) (z : V) : (LongPaths G).Nonempty := by
  classical
  let eligible (A : Finset V) := ∃ Q, Route.Path G Q ∧ Q.verts = A
  let pool := univ.filter eligible
  have one : (Route.read (Walk.nil : G.Walk z z)).verts ∈ pool :=
    mem_filter.mpr ⟨mem_univ _,_,⟨z,z,.nil,.nil,rfl⟩,rfl⟩
  obtain ⟨A,ha,top⟩ := exists_max_image pool Finset.card ⟨_,one⟩
  obtain ⟨Q,path,rfl⟩ := (mem_filter.mp ha).2
  exact ⟨_,Q,⟨path,fun R hr => top R.verts
    (mem_filter.mpr ⟨mem_univ _,R,hr,rfl⟩)⟩,rfl⟩

end LargeTransversals.Upper.Packing.Star

end

section

/-! # Packing the longest paths and cycles of the star

Visit a copy at two or more vertices. Such a copy can be charged to
only one member of a packing, since both traces remain optimal in the
ambient graph and their common block is two-connected.
-/

namespace LargeTransversals.Upper.Packing.Star

open Finset SimpleGraph
variable {V : Type} [DecidableEq V] [Fintype V] {p t : ℕ} {G : SimpleGraph V}
    {z : V} {A B : Finset (Space V p t)} {i : Fin p}

omit [Fintype V] in
/-- A cycle in a copy provides a long enough comparison for every
longest path, including when the star has only one copy. -/
theorem path_order (hp : 0 < p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    {Q : Route (Space V p t)} (best : Route.Best (Route.Path (graph G z p t)) Q) :
    4 ≤ Q.order := by
  obtain ⟨_,R,hR,_⟩ := ne
  have long : 4 ≤ R.order := by
    obtain ⟨_,c,hc,rfl⟩ := hR.1
    rw [cycle_read_order hc]
    exact gr.trans hc.girth_le_length
  obtain ⟨S,hS,e⟩ := lift_cycle hR.1 z t ⟨0,hp⟩
  have same : S.order = R.order := by rw [Route.order,← e,card_map]; rfl
  exact (long.trans_eq same.symm).trans (cycle_order_le_longestPath best hS)

theorem visits (hp : 0 < p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    (mem : A ∈ both (graph G z p t)) :
    ∃ i : Fin p, 2 ≤ (A ∩ block t i).card := by
  rcases mem with ⟨Q,best,rfl⟩ | ⟨Q,best,rfl⟩
  · have long := path_order hp ne gr best
    obtain ⟨_,_,w,hw,rfl⟩ := best.1
    rw [path_read_order hw] at long
    exact path_large w hw (by omega)
  · have long := cycle_order_ge_three best.1
    obtain ⟨_,w,hw,rfl⟩ := best.1
    obtain ⟨i,sub⟩ := contained w hw
    refine ⟨i,?_⟩
    change 2 ≤ (w.support.toFinset ∩ block t i).card
    rw [inter_eq_left.mpr sub]
    exact le_trans (by decide) long

/-- The traces on the same block must meet, even for a mixed pair. -/
theorem shared_block (h : TwoConnected G)
    (ha : A ∈ both (graph G z p t)) (hb : B ∈ both (graph G z p t))
    (a : 2 ≤ (A ∩ block t i).card) (b : 2 ≤ (B ∩ block t i).card) :
    ¬ Disjoint A B := by
  have side := split G z t i
  have first := side.restrict (longestBoth_deficit ha) (card_pos.mp (by omega))
  have last := side.restrict (longestBoth_deficit hb) (card_pos.mp (by omega))
  have meet := (twoOn h z t i).meet_of_small_deficit first last
    inter_subset_right inter_subset_right a b (by decide)
  exact fun d => not_disjoint_iff_nonempty_inter.mpr meet
    (Disjoint.mono inter_subset_left inter_subset_left d)

theorem order_le (hp : 0 < p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    (h : TwoConnected G) (z : V) (t : ℕ) :
    number (both (graph G z p t)) ≤ p := by
  obtain ⟨P,pack,eq⟩ := attained (both (graph G z p t))
  choose index visit using fun A : ↥P => visits hp ne gr (pack.mem _ A.property)
  have inj : Function.Injective index := by
    intro A B same
    by_contra diff
    have first := visit A
    rw [same] at first
    exact shared_block h (pack.mem _ A.property) (pack.mem _ B.property) first (visit B)
      (pack.sep _ A.property _ B.property (fun e => diff (Subtype.ext e)))
  have size := Fintype.card_le_of_injective index inj
  rwa [Fintype.card_coe,Fintype.card_fin,eq] at size

end LargeTransversals.Upper.Packing.Star

end

section

namespace LargeTransversals.Upper.Packing.Star
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {p t : ℕ} {G : SimpleGraph V}
  {z : V} {A : Finset (Space V p t)} {i : Fin p}

/-! ## Hitting the longest paths of the star -/

/-- A path missing all roots is confined to a block, so there it
still has to meet the lifted transversal of the base graph. -/
theorem cover_paths (hp : 0 < p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    {S : Finset V} (root : z ∈ S) (hit : Pairs.Hits 1 (LongPaths G) S) (t : ℕ) :
    Pairs.Hits 1 (LongPaths (graph G z p t)) (coverSet S p t) := by
  apply hits_iff.mpr
  intro A ha away
  have mem : A ∈ both (graph G z p t) := Or.inl ha
  obtain ⟨i,size⟩ := visits hp ne gr mem
  have cut : Disjoint (A ∩ block t i) (block t i ∩ insert (put t i z) (block t i)ᶜ) := by
    apply Finset.disjoint_left.mpr
    intro v hv hx
    obtain ⟨va,vi⟩ := mem_inter.mp hv
    have eq : v = put t i z :=
      (mem_insert.mp (mem_inter.mp hx).2).resolve_right (fun h => mem_compl.mp h vi)
    exact Finset.disjoint_left.mp away va (eq.symm ▸ put_mem_coverSet.mpr root)
  have eq := ((split G z t i).inside (longestBoth_deficit mem)
    (card_pos.mp (by omega)) cut).1
  obtain ⟨R,best,lift⟩ := best_in_copy ha (inter_eq_left.mp eq)
  obtain ⟨v,hv,vs⟩ := not_disjoint_iff.mp
    (hits_iff.mp hit R.verts ⟨R,best,rfl⟩)
  exact Finset.disjoint_left.mp away (lift ▸ mem_map_of_mem (put t i) hv)
    (put_mem_coverSet.mpr vs)

/-- The center is common to all longest paths once there are two copies. -/
theorem center_mem (hp : 2 ≤ p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    (c : G.Connected) (ha : A ∈ LongPaths (graph G z p t)) :
    center ∈ A := by
  have mem : A ∈ both (graph G z p t) := Or.inl ha
  obtain ⟨i,size⟩ := visits (by omega : 0 < p) ne gr mem
  by_contra miss
  have sub : A ⊆ block t i :=
    confined (longestBoth_deficit mem).connectedOn (card_pos.mp (by omega)) miss
  exact no_single_copy hp c ha sub

theorem path_number (hp : 2 ≤ p) (ne : (LongCycles G).Nonempty) (gr : 4 ≤ G.girth)
    (c : G.Connected) (z : V) (t : ℕ) : lpt (graph G z p t) = 1 := by
  apply le_antisymm
  · have hit : Pairs.Hits 1 (LongPaths (graph G z p t)) {center} :=
      hits_iff.mpr (fun _ ha => not_disjoint_iff.mpr
        ⟨center,center_mem hp ne gr c ha,mem_singleton_self _⟩)
    exact (τ_le hit).trans (card_singleton _).le
  obtain ⟨A,ha⟩ := has_long_path (graph G z p t) center
  change 1 ≤ τ (LongPaths (graph G z p t))
  rcases τ_spec (LongPaths (graph G z p t)) with e | ⟨S,hit,eq⟩
  · omega
  rw [← eq]
  exact (hit A ha).trans (card_le_card inter_subset_left)

end LargeTransversals.Upper.Packing.Star

end

section

namespace LargeTransversals.Upper.Packing

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {n m p k h t d : ℕ}

/-- A connected graph with a prescribed number of disjoint longest cycles.
Allowing the longest paths as additional members changes neither the covering
nor the packing number. -/
def Realizes (G : SimpleGraph V) (p k h : ℕ) : Prop :=
  G.Connected ∧ G.IsBipartite ∧ h ≤ G.girth ∧
    lct G = p * k ∧ joint G = p * k ∧ number (LongCycles G) = p ∧
    number (LongPaths G ∪ LongCycles G) = p ∧ (2 ≤ p → lpt G = 1)

theorem Realizes.map {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (r : Realizes G p k h) (f : G ≃g H) : Realizes H p k h := by
  obtain ⟨c,b,g,x,y,j,u,v⟩ := Star.iso f
  obtain ⟨gc,gb,gg,lc,ju,nu,nb,lp⟩ := r
  exact ⟨c gc,b gb,gg.trans_eq g,y.symm.trans lc,j.symm.trans ju,
    u.symm.trans nu,v.symm.trans nb,fun size => x.symm.trans (lp size)⟩

omit [DecidableEq V] in
theorem number_mono {E F : Set (Finset V)} (sub : E ⊆ F) : number E ≤ number F := by
  obtain ⟨_,q,e⟩ := attained E
  exact e.symm.trans_le (Pack.le ⟨fun _ h => sub (q.mem _ h), q.sep⟩)

open _root_.LargeTransversals.Upper.Packing.Star in
theorem copies_realize (hp : 0 < p) (t : ℕ) {G' : SimpleGraph (Fin m)} (base : Achieves G' 2 k d h)
    (gr : 4 ≤ h) : ∃ z, Realizes (graph G' z p t) p (k+1) h := by
  obtain ⟨bip,conn,exactly,_,gh,_,lc,_,S,sp,sc,_⟩ := base
  have ne : (LongCycles G').Nonempty := by
    by_contra e
    have z : LongCycles G' = ∅ := Set.not_nonempty_iff_eq_empty.mp e
    change τ (LongCycles G') = _ at lc
    rw [z,τ_empty] at lc
    omega
  have two : TwoConnected G' := by
    obtain ⟨_,Q,best,_⟩ := ne
    exact ⟨conn,(cycle_order_ge_three best.1).trans Q.verts.card_le_univ,exactly.1⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by rw [sc.2.1]; omega)
  let H := graph G' z p t
  have mc : Pairs.Minimum 1 (p*(k+1)) (LongCycles H) (coverSet S p t) := by
    rw [show LongCycles H = _ from cycles G' z p t]
    exact copies_minimum sc _ _
  have lcH : lct H = p*(k+1) := minimum_eq mc
  have cyc : number (LongCycles H) = p := by
    rw [show LongCycles H = _ from cycles G' z p t]
    exact copies_number (fun _ e _ f => longestBoth_intersecting two _
      (Or.inr e) _ (Or.inr f)) ne _ _
  have sub : LongCycles H ⊆ both H := fun _ ha => Or.inr ha
  have jointH : joint H = p*(k+1) := by
    apply le_antisymm _ (lcH.symm.trans_le (τ_mono sub))
    have paths := cover_paths hp ne (gr.trans gh) hz sp.1 t
    exact (τ_le (F := both H) (X := coverSet S p t) (fun A a => a.elim
      (fun hA => paths A hA) (fun hA => mc.1 A hA))).trans_eq mc.2.1
  exact ⟨z,connected conn _ _ _,bipartite bip _ _ _,gh.trans_eq (girth hp ne z t).symm,
    lcH,jointH,cyc,le_antisymm (order_le hp ne (gr.trans gh) two _ _)
    (cyc.symm.trans_le (number_mono sub)),fun big => path_number big ne (gr.trans gh) conn z t⟩

/-- Use the leftover vertices as leaves. This realizes all admissible orders. -/
theorem amplify (hp : 0 < p) {G' : SimpleGraph (Fin m)} (base : Achieves G' 2 k d h)
    (gr : 4 ≤ h) (size : 1 + p*m ≤ n) :
    ∃ H : SimpleGraph (Fin n), Realizes H p (k+1) h := by
  let t := n - (1+p*m)
  obtain ⟨z,r⟩ := copies_realize hp t base gr
  have card : Fintype.card (Star.Space (Fin m) p t) = n := by
    simp only [Star.Space,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
    unfold t
    omega
  let f := (Fintype.equivFinOfCardEq card).symm
  exact ⟨_, r.map (SimpleGraph.Iso.comap f _).symm⟩

/-- Exact values with logarithmic girth. -/
theorem prescribed :
    let C : ℕ := 24*10^12+43
    ∀ n p k h : ℕ, 0 < p → 1 ≤ k → 4 ≤ h → h % 2 = 0 →
      1 + p * (3^(C*2^2*k) * 2^(h-3)) ≤ n →
      ∃ G : SimpleGraph (Fin n), Realizes G p (k+1) h := by
  intro C n p k h hp hk high even big
  let m := 3^(C*2^2*k) * 2^(h-3)
  obtain ⟨_,ok⟩ := (Lower.girth_bound (C₀:=10^12) le_rfl 2 k m 3 h (by decide) hk
    (by decide) high even le_rfl).achieves (by decide)
  exact amplify hp ok high big

end LargeTransversals.Upper.Packing

end

section

namespace LargeTransversals.Upper.Packing
open SimpleGraph Real Filter

private theorem size_of_copy {p n M : ℕ} (pos : 0 < p) (bound : (M+1)*p ≤ n) (big : 1 ≤ M) :
    let m := (n-1) / p
    M ≤ m ∧ 1 + p*m ≤ n ∧ 1 ≤ (n:ℝ)/p ∧ (n:ℝ)/p ≤ 2*m := by
  let m := (n-1) / p
  rw [Nat.add_mul,one_mul] at bound
  have g : M ≤ m := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have h : 0 < n := by omega
  have pp : (0:ℝ) < p := by exact_mod_cast pos
  have plus : p*m ≤ n-1 := Nat.mul_div_le _ _
  have gap : n-1 < p*(m+1) := Nat.lt_mul_div_succ (n-1) pos
  have step : n ≤ p*(m+1) := by omega
  have endpt := step.trans (Nat.mul_le_mul_left p (show m+1 ≤ 2*m by omega))
  have fit : 1 + p*m ≤ n := by omega
  refine ⟨g,fit,(one_le_div pp).mpr ?_, (div_le_iff₀ pp).mpr ?_⟩
  · exact_mod_cast (show p ≤ n by omega)
  · rw [mul_comm]
    exact_mod_cast endpt

/-- In connected bipartite graphs one can require the packing to consist of
globally longest cycles, and achieve logarithmic girth on the scale n/p. -/
theorem logarithmic (ε : ℝ) (pos : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n p : ℕ, 0 < p → N*p ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (j h : ℕ),
        Realizes G p j h ∧ c * Real.log ((n:ℝ)/p) ≤ j ∧
        (1-ε)*Real.logb 2 ((n:ℝ)/p) ≤ h := by
  let δ := min (ε/2) (1/2)
  have d : 0 < δ := lt_min (by positivity) (by norm_num)
  have da : δ ≤ 1/2 := min_le_right _ _
  have db : δ ≤ ε/2 := min_le_left _ _
  have lg : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨c,cp,lo⟩ := Lower.fixed_r (r := 2) (C₀ := 10^12) le_rfl (by decide) δ d
  have logs : ∀ᶠ m : ℕ in atTop, max (log 2 / δ) (8 * log 2) ≤ log m :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and (logs.and lo))
  refine ⟨c/2,by positivity,M+1,?_⟩
  intro n p pp size
  let m := (n-1)/p
  let x : ℝ := (n:ℝ)/p
  obtain ⟨hm,space,one,hi⟩ := size_of_copy pp size (hM M le_rfl).1
  obtain ⟨h1,bound,k,_,g,_,count,_,gr,_,ex⟩ := hM m hm
  have mp : (0:ℝ) < m := by exact_mod_cast h1
  have low := (div_le_iff₀ d).mp (max_le_iff.mp bound).1
  have huge := (max_le_iff.mp bound).2
  have cmp : log x ≤ log m + log 2 := by
    have h := log_le_log (zero_lt_one.trans_le one) hi
    rw [log_mul (by norm_num) mp.ne',add_comm] at h
    exact h
  have gd : (1-δ)*(log m / log 2) ≤ g := by
    norm_num [Real.logb] at gr
    exact gr
  have gap : 4 ≤ g := by
    have q : 8 ≤ log m / log 2 := (le_div_iff₀ lg).mpr huge
    have half : (1:ℝ)/2 ≤ 1-δ := by linarith
    have v : (4:ℝ) ≤ g := by nlinarith
    exact_mod_cast v
  obtain ⟨_,base⟩ := ex.achieves (by decide)
  obtain ⟨G,r⟩ := amplify pp base gap space
  refine ⟨G,k+1,g,r,?_,?_⟩
  · have u : log x ≤ 2*log m := by linarith
    have e := mul_le_mul_of_nonneg_left u cp.le
    push_cast
    change c/2*log x ≤ _
    linarith
  · have hl : (1-ε)*log x ≤ (1-δ)*log m := by
      calc
        _ ≤ (1-2*δ)*log x := mul_le_mul_of_nonneg_right (by linarith) (log_nonneg one)
        _ ≤ (1-2*δ)*(log m+log 2) := mul_le_mul_of_nonneg_left cmp (by linarith)
        _ ≤ _ := by nlinarith
    have z := div_le_div_of_nonneg_right hl lg.le
    rw [mul_div_assoc,mul_div_assoc] at z
    exact z.trans gd

end LargeTransversals.Upper.Packing

end
