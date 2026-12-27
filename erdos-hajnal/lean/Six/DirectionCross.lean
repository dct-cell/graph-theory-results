module

public import Six.GraphReplace
public import Six.PrismTreeExtras
public import Six.MarkerBridge

/-! The two forbidden patterns of opposite sides, for the actual tree graph. -/

@[expose] public section

open Finset
namespace Six.GraphData

variable {Ω α : Type} [DecidableEq Ω] [Fintype Ω]
variable {d R D E r k kM : ℕ}
variable {G : GraphData Ω α d R D E r k kM}
  {P Q S L L' U U' : Pattern Ω} {x y z w : Ω → α}

private theorem fine_cell (T : Tree Ω d R) {i j : ℕ} {v : Node Ω} {a : Ω}
    (hv : v ∈ T.layer i) (ha : a ∈ v) (hij : i ≤ j) (hj : j ≤ R) :
    ∃ u ∈ T.layer j, u ⊆ v ∧ a ∈ u := by
  induction hij with
  | refl => exact ⟨v,hv,Subset.rfl,ha⟩
  | @step j _ ih =>
    obtain ⟨u,hu,hsub,hau⟩ := ih (by omega)
    rw [← (T.splits j hj).part u hu] at hau
    obtain ⟨c,hc,hac⟩ := mem_biUnion.mp hau
    obtain ⟨hc',hcu⟩ := mem_filter.mp hc
    exact ⟨c,hc',hcu.trans hsub,hac⟩

private theorem active_below (e : G.Edge P L x y) {i : ℕ} {v : Node Ω}
    (hv : v ∈ G.tree.layer i) (hle : i ≤ heightOf G.h P) (hn : ¬v ⊆ cover L) :
    ∃ j ∈ G.active P L, j ⊆ v := by
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  obtain ⟨j,hj,hjv,haj⟩ := fine_cell G.tree hv ha hle e.valid.legal.2.2.1
  exact ⟨j,mem_sdiff.mpr ⟨hj,fun he => ha' (subset_cover_of_mem he haj)⟩,hjv⟩

private theorem covered_iff (e : G.Edge P L x y) {i : ℕ} {v : Node Ω}
    (hv : v ∈ G.tree.layer i) (hle : i ≤ heightOf G.h P) :
    v ⊆ cover L ↔ ∀ a ∈ v, x a = y a := by
  refine ⟨fun h a ha => e.agrees a (h ha),?_⟩
  intro he
  by_contra hn
  obtain ⟨j,hj,hjv⟩ := active_below e hv hle hn
  exact e.val_ne hj (G.locality _ _ _ _ (fun a ha => he _ (hjv ha)))

private theorem whole_row (e : G.Edge P L x y) {v : Node Ω} (hv : v ∈ P) :
    v ⊆ cover L := by
  rw [← e.valid.rows] at hv
  exact (mem_filter.mp hv).2

private theorem active_row (e : G.Edge P L x y) {v : Node Ω}
    (hv : v ∈ G.tree.layer 0) (hn : v ∉ P) :
    ∃ j ∈ G.active P L, j ⊆ v := by
  apply active_below e hv (Nat.zero_le _)
  intro hs
  apply hn
  rw [← e.valid.rows]
  exact mem_filter.mpr ⟨hv,hs⟩

private theorem same_key (e : G.Edge P L x y) (e' : G.Edge P L' w z) {v : Node Ω}
    (hv : v ∈ G.active P L) (hx : ∀ a ∈ v, x a = w a) (hy : ∀ a ∈ v, y a = z a) :
    ∃ dir, G.dir.ok P dir L (G.payload L x) (G.out P L x) (G.out P L y) ∧
      G.dir.ok P dir L' (G.payload L' w) (G.out P L' w) (G.out P L' z) := by
  have hx' := G.locality P v x w hx
  have hy' := G.locality P v y z hy
  have hv' : v ∈ G.active P L' := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1,?_⟩
    intro h
    apply e.val_ne hv
    rw [hx',hy']
    exact G.locality _ _ _ _ (fun a ha => e'.agrees _ (subset_cover_of_mem h ha))
  obtain ⟨u,_,ha,hu⟩ := e.direction
  obtain ⟨u',_,ha',hu'⟩ := e'.direction
  have h₁ : Geo.scaled (G.index P v) (G.f P v y) - Geo.scaled (G.index P v) (G.f P v x) = u :=
    ha.scaled_sub ⟨v,hv⟩
  have h₂ : Geo.scaled (G.index P v) (G.f P v z) - Geo.scaled (G.index P v) (G.f P v w) = u' :=
    ha'.scaled_sub ⟨v,hv'⟩
  rw [hx',hy'] at h₁
  exact ⟨u,hu, h₂.symm.trans h₁ ▸ hu'⟩

private theorem meets (e : G.Edge P L x y) {v : Node Ω}
    (hv : v ∈ G.active P L) (hu : v ⊆ cover U) (hu' : v ⊆ cover U') :
    DirectionMeet (G.payload U x) (G.payload U' y) (G.out P L x) (G.out P L y) := by
  refine ⟨(P,v),v,?_,?_,?_⟩
  · simp [payload,out,hu,hv]
  · simp [payload,out,hu',hv]
  · simpa only [out,ite_eq_left hv] using e.val_ne hv

/-- One changed slot on each side is wholly covered by both crossing edges. -/
theorem Edge.crossed (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge Q U' y z) (hne : P ≠ Q)
    {i j : Node Ω} (hi : i ∈ G.active P L) (hi₁ : i ⊆ cover U) (hi₂ : i ⊆ cover U')
    (hj : j ∈ G.active Q U) (hj₁ : j ⊆ cover L) (hj₂ : j ⊆ cover L') : False := by
  obtain ⟨_,hxy,hwz⟩ := same_key xy wz hi
    (fun _ h => xw.agrees _ (hi₁ h)) (fun _ h => yz.agrees _ (hi₂ h))
  obtain ⟨_,hxw,hyz⟩ := same_key xw yz hj
    (fun _ h => xy.agrees _ (hj₁ h)) (fun _ h => wz.agrees _ (hj₂ h))
  exact G.dir.cross hne hxy hwz hxw hyz (meets xw hj hj₁ hj₂) (meets xy hi hi₁ hi₂)


/-- Alternating, incomparable outer labels force a direction conflict on two
whole rows. Neither pair of micro-patterns is assumed equal. -/
theorem Edge.noAlt (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge Q U' y z)
    (hpq : ¬P ⊆ Q) (hqp : ¬Q ⊆ P) : False := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hqp
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hpq
  obtain ⟨a,ha,hai⟩ := active_row xy (xw.valid.legal.1 hi) hi'
  obtain ⟨b,hb,hbj⟩ := active_row xw (xy.valid.legal.1 hj) hj'
  exact xy.crossed wz xw yz (fun h => hpq (le_of_eq h)) ha
    (hai.trans (whole_row xw hi)) (hai.trans (whole_row yz hi)) hb
    (hbj.trans (whole_row xy hj)) (hbj.trans (whole_row wz hj))

/-- A shared changed block, coarser than both stopping depths, reads the same
label at its children. -/
private theorem read_shared (xw : G.Edge Q U x w) (yz : G.Edge S U' y z)
    {v : Node Ω} {i : ℕ} (hv : v ∈ G.tree.layer i)
    (hq : i < heightOf G.h Q) (hs : i < heightOf G.h S)
    (hx : ∀ a ∈ v, x a = y a) (hw : ∀ a ∈ v, w a = z a)
    (hne : ¬v ⊆ cover U) : Q = S := by
  have hn' : ¬v ⊆ cover U' := by
    intro h
    apply hne
    apply (covered_iff xw hv hq.le).mpr
    exact fun a ha => (hx a ha).trans ((yz.agrees a (h ha)).trans (hw a ha).symm)
  refine (xw.valid.reads i hq v hv hne).symm.trans (Eq.trans ?_ (yz.valid.reads i hs v hv hn'))
  apply congrArg (G.dec i v)
  ext c
  simp only [kids,mem_filter]
  apply and_congr_right
  rintro ⟨hc,hcv⟩
  rw [covered_iff xw hc hq,covered_iff yz hc hs]
  constructor
  · exact fun h a ha => (hx a (hcv ha)).symm.trans ((h a ha).trans (hw a (hcv ha)))
  · exact fun h a ha => (hx a (hcv ha)).trans ((h a ha).trans (hw a (hcv ha)).symm)

/-- The two low sides have the same cover. If a higher side changes a block
of that cover, both high labels are forced equal at the very next level. -/
theorem Edge.parallel (xy : G.Edge P L x y) (wz : G.Edge P L' w z)
    (xw : G.Edge Q U x w) (yz : G.Edge S U' y z)
    (hl : cover L = cover L') (hpq : P ⊂ Q) (hps : P ⊂ S) :
    cover L ⊆ cover U := by
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  obtain ⟨v,hv,hav⟩ := mem_biUnion.mp ha
  have hvl : v ⊆ cover L := subset_cover_of_mem hv
  have hvl' : v ⊆ cover L' := hvl.trans (le_of_eq hl)
  have hvu : ¬v ⊆ cover U := fun h => ha' (h hav)
  have hq := xy.valid.legal.strict_height xw.valid.legal hpq
  have hs := xy.valid.legal.strict_height yz.valid.legal hps
  have he := read_shared xw yz (xy.valid.nodes hv) hq hs
    (fun a h => xy.agrees a (hvl h)) (fun a h => wz.agrees a (hvl' h)) hvu
  subst S
  obtain ⟨j,hj,hjv⟩ := active_below xw (xy.valid.nodes hv) hq.le hvu
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hpq.2
  obtain ⟨i,hi,hib⟩ := active_row xy (xw.valid.legal.1 hb) hb'
  exact xy.crossed wz xw yz (fun h => hpq.2 (le_of_eq h.symm)) hi
    (hib.trans (whole_row xw hb)) (hib.trans (whole_row yz hb))
    hj (hjv.trans hvl) (hjv.trans hvl')

end Six.GraphData
