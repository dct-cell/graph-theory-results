module

public import LPTLCT.Upper.Search.PatternCheckpoint
public import LPTLCT.Upper.Search.GrowParents

@[expose] public section

section

/-!
# Geometry of the first circuit

A panel lists only the cuts at the new gates. All earlier cuts are
contained in the old protected bands. It suffices to know one endpoint
of each new gap for the count of filtered orders.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Restore Splice Pattern.Direct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P H D : Finset V}
  {σ : ℕ} {t : Track G P σ} {A B : Window} {M : Mask V}
  {T g mark cap : ℕ} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
  {walls : ℕ → Prop} {L : List Gap} {fixed : Finset ℕ}

def Window.avoids (A : Window) (L : List Gap) : Prop :=
  ∀ e ∈ L, A.hi ≤ e.1 ∨ e.2 ≤ A.lo

/-- Earlier cuts are contained in the positions called walls. The new
cuts may be checked using their literal intervals. -/
structure Panel (t : Track G P σ) (D H : Finset V) (walls : ℕ → Prop)
    (fixed : Finset ℕ) (L : List Gap) (cap : ℕ)
    {u : V ⊕ ℕ} (p : (Over G).Walk u u) : Prop where
  cycle : p.IsCycle
  long : 24*cap ≤ p.length
  ends : s(.inl t.x,.inr 0) ∈ p.edges ∧ s(.inl t.y,.inr 0) ∈ p.edges
  outside : ∀ x, x ∉ P → .inl x ∈ p.support → x ∈ D ∨ x ∈ H
  sound : ∀ i ≤ t.p.length, i ∉ fixed → Restore.Sound (rail t) p i
  tracks : ∀ i < t.p.length, ¬ walls i →
    (∀ e ∈ L, i < e.1 ∨ e.2 ≤ i) → Restore.edge (rail t) i ∈ p.edges

/-- The endpoints of the fixed bands are among a given set of positions. -/
def Delimited (walls : ℕ → Prop) (n : ℕ) (bounds : Finset ℕ) : Prop :=
  ∀ x y, x < y → y ≤ n → (∀ j ∈ bounds, j < x ∨ y < j) →
    ¬ walls x → ∀ i, x ≤ i → i ≤ y → ¬ walls i

namespace Panel

variable (h : Panel t D H walls fixed L cap p)

include h in
theorem intact (first : A.hi ≤ t.p.length) (avoid : A.avoids L)
    (free : ∀ i, A.contains i → ¬ walls i) :
    Restore.Intact (rail t) p A.lo A.hi := by
  intro i l r
  apply h.tracks i (r.trans_le first) (free _ ⟨l,r.le⟩)
  intro e he
  exact (avoid e he).imp (fun f => r.trans_le f) (fun f => f.trans l)

include h in
theorem load {α β : ℕ} {R : Finset V} {block : ℕ → ℕ}
    (valid : M.Valid t.p A B) (allow : Allowed t.p D R fixed block 3 M)
    (guard : Guard t H walls A B M)
    (time : T + g + 10 ≤ cap)
    (ha : A.endAt α) (hb : B.endAt β) (aw : A.width ≤ cap) (bw : B.width ≤ cap)
    (ag : A.avoids L) (bg : B.avoids L)
    (a : s(.inl (t.p.getVert α),.inr mark) ∈ p.edges)
    (b : s(.inl (t.p.getVert β),.inr mark) ∈ p.edges) :
    Loaded t A B M T g α β mark p := by
  refine ⟨h.cycle,?_,ha,hb,a,b,?_,?_,?_,?_⟩
  · have := h.long
    omega
  · exact h.intact valid.first.2 ag fun i hi =>
      guard.free i (Mask.mem_track.mpr (Or.inl hi))
  · exact h.intact valid.second.2 bg fun i hi =>
      guard.free i (Mask.mem_track.mpr (Or.inr (Or.inl hi)))
  · exact fun i hi => h.sound _ (valid.regular _ hi).1 (disjoint_left.mp allow.clear hi)
  · intro x hx hx'
    have off : x ∉ P := fun e => valid.external _ hx (List.mem_toFinset.mp (t.verts.ge e))
    exact (h.outside x off hx').elim
      (disjoint_left.mp allow.miss (mem_union_left _ hx))
      (disjoint_left.mp guard.clean (mem_union_left _ hx))

omit h in
theorem contains_mem {a : ℕ} (port : A.endAt a) (present : (rail t).getVert a ∈ p.support)
    (intact : Restore.Intact (rail t) p A.lo A.hi) {x : ℕ} (hx : A.contains x) :
    (rail t).getVert x ∈ p.support := by
  rcases lt_trichotomy A.lo x with l | l | l
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
    exact p.snd_mem_support_of_mem_edges (intact i (by omega) hx.2)
  · rcases hx.2.eq_or_lt with e | e
    · have eq : a = x := by rcases port with h | h <;> omega
      rwa [← eq]
    exact p.fst_mem_support_of_mem_edges (intact x hx.1 e)
  exact (l.not_ge hx.1).elim

include h in
theorem visible {b α β : ℕ} {bounds : Finset ℕ}
    (valid : M.Valid t.p A B) (guard : Guard t H walls A B M)
    (loaded : Loaded t A B M T g α β mark p)
    (delim : Delimited walls t.p.length bounds)
    (issued : A.avoids L ∧ B.avoids L)
    (free : ∀ i ∈ M.body, ∀ e ∈ L, i < e.1 ∨ e.2 ≤ i)
    (starts : ∀ e ∈ L, e.1 ∈ bounds ∨ e.1 = b)
    (moving : b ∉ M.track A B) :
    Visible (rail t) (M.track A B) bounds b p := by
  have right : (rail t).getVert t.p.length ∈ p.support := by
    rw [rail_get,Walk.getVert_length]
    exact p.fst_mem_support_of_mem_edges h.ends.2
  have gap (x : ℕ) (hx : x ∈ M.track A B) (e : Gap) (he : e ∈ L) :
      x ≤ e.1 ∨ e.2 ≤ x := by
    rcases Mask.mem_track.mp hx with ha | hb | hc
    · exact (issued.1 e he).imp (fun u => ha.2.trans u) (fun u => u.trans ha.1)
    · exact (issued.2 e he).imp (fun u => hb.2.trans u) (fun u => u.trans hb.1)
    exact (free x hc e he).imp_left Nat.le_of_lt
  constructor
  · intro x hx
    rcases Mask.mem_track.mp hx with ha | hb | hc
    · exact contains_mem (t:=t) loaded.west (by rw [rail_get]; exact p.fst_mem_support_of_mem_edges loaded.left) loaded.first ha
    · exact contains_mem (t:=t) loaded.east (by rw [rail_get]; exact p.fst_mem_support_of_mem_edges loaded.right) loaded.second hb
    · rcases (valid.track_le hx).eq_or_lt with eq | lt
      · rwa [eq]
      exact p.fst_mem_support_of_mem_edges (h.tracks x lt (guard.free _ hx) (free x hc))
  · intro x hx y hy xy side clear i il iu
    have end_le := valid.track_le hy
    refine h.tracks i (iu.trans_le end_le)
      (delim x y xy end_le clear (guard.free x hx) i il iu.le) ?_
    intro e he
    rcases gap x hx e he with xe | ex
    · rcases starts e he with mem | eb
      · have := clear _ mem
        omega
      have diff : x ≠ b := by rintro rfl;exact moving hx
      have : y < b := side.mp (by omega)
      omega
    · exact Or.inr (ex.trans il)

end Panel
end LargeTransversals.Upper.Search.Forbid

end

section

noncomputable section

/-! # Changing between parent and gate coordinates -/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ}

/-- All geometric data at the start of a new generation. The coordinate
functions on the supply use the original track, all other functions the
current track. -/
structure Arena (t : Track G P σ) (D : Finset V) where
  cap : ℕ
  prev : Frame t
  S : Supply t prev D cap
  rev : Bool
  gatesFirst : Bool
  R : Finset V
  good : Finset ℕ
  fixed : Finset ℕ
  sector : ℕ → ℕ
  win : ℕ → ℕ → Window
  block : ℕ → ℕ
  J : ℕ
  land : Land (oriented t rev) R good fixed win block cap J
  sec : Sector S rev gatesFirst R good fixed sector

namespace Arena

variable (c : Arena t D) {x y j p i : ℕ}

abbrev line := oriented t c.rev
abbrev pos (x : ℕ) := flip c.rev t.p.length x
abbrev choices (x : ℕ) := c.S.parents (c.pos x)
abbrev parentGap (p : ℕ) : Direct.Gap := (c.pos (c.S.band p).port, c.pos p)
abbrev gateGap (j y : ℕ) : Direct.Gap := (y,(c.win j y).lo)
abbrev faceGap (j y : ℕ) : Direct.Gap := ((c.win (j-1) y).hi,(c.win j y).lo)
abbrev cert (T g : ℕ) := certificates c.line c.win D c.R c.fixed c.block T g

@[simp] theorem length : c.line.p.length = t.p.length := oriented_length _ _

theorem opposite (x : ℕ) : c.line.p.getVert x = t.p.getVert (c.pos x) :=
  oriented_get _ _ _

theorem pos_pos (hx : x ≤ t.p.length) : c.pos (c.pos x) = x := flip_flip _ hx
theorem pos_le (hx : x ≤ t.p.length) : c.pos x ≤ t.p.length := flip_le _ hx

theorem convex : Clear.Convex c.block t.p.length := by
  rw [← c.length]
  exact c.land.convex

theorem station (hx : x ∈ c.fixed) (le : x ≤ t.p.length) :
    Station c.block t.p.length x := by
  rw [← c.length] at le ⊢
  exact c.land.station x hx le

theorem band_le (hp : p ∈ c.S.pool) :
    (c.S.band p).root ≤ t.p.length ∧ (c.S.band p).last ≤ t.p.length :=
  max_le_iff.mp (c.S.length p hp)

theorem source_le (hp : p ∈ c.S.pool) : p ≤ t.p.length := c.prev.valid _ (c.S.sampled hp)

theorem port_range (hp : p ∈ c.S.pool) :
    (c.S.band p).lo ≤ (c.S.band p).port ∧ (c.S.band p).port ≤ (c.S.band p).hi := by
  obtain ⟨fw,h⟩ := c.S.aligned p hp
  unfold Band.lo Band.hi
  cases fw <;> simp [Band.Directed] at h <;> omega

theorem port_le (hp : p ∈ c.S.pool) : (c.S.band p).port ≤ t.p.length :=
  (c.port_range hp).2.trans (c.S.length _ hp)

theorem parent_valid (hp : p ∈ c.S.pool) : Direct.Valid t.p.length (c.parentGap p) :=
  ⟨c.sec.forward p hp,c.pos_le (c.source_le hp)⟩

theorem parent_width (hp : p ∈ c.S.pool) :
    (c.parentGap p).2 - (c.parentGap p).1 ≤ c.cap := by
  have n := c.sec.short p hp
  have le := c.S.length p hp
  have lo := c.port_range hp
  have root := c.S.root p hp
  unfold Band.lo Band.hi at *
  simp only [pos,Pattern.flip]
  split <;> omega

theorem parent_region (hp : p ∈ c.S.pool) (l : (c.parentGap p).1 ≤ i)
    (h : i ≤ (c.parentGap p).2) : c.line.p.getVert i ∈ c.S.area p := by
  have port := c.port_range hp
  have root := c.S.root p hp
  have len := c.S.length p hp
  rw [opposite]
  apply c.S.held _ hp
  apply t.mem_span.mpr
  refine ⟨c.pos i,?_,?_,rfl⟩ <;> unfold Band.lo Band.hi at * <;>
    cases revEq : c.rev <;> simp [pos,Pattern.flip,revEq] at l h ⊢ <;> omega

theorem parent_old (hp : p ∈ c.S.pool) (l : (c.parentGap p).1 ≤ i)
    (h : i ≤ (c.parentGap p).2) : c.line.p.getVert i ∈ c.R :=
  c.sec.held _ hp (c.parent_region hp l h)

theorem parent_fixed (hp : p ∈ c.S.pool) :
    (c.parentGap p).1 ∈ c.fixed ∧ (c.parentGap p).2 ∈ c.fixed := by
  refine ⟨c.sec.pins _ hp _ (by simp [Band.cuts]), c.sec.pins _ hp p ?_⟩
  simp [Band.cuts,c.S.root _ hp]

theorem limits (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    x < (c.win j x).lo ∧ (c.win j x).lo ≤ (c.win j x).hi ∧
    (c.win j x).hi ≤ t.p.length ∧ (c.win j x).hi - x ≤ c.cap := by
  rw [← c.length]
  exact c.land.limits x hx j hj ub

theorem base_le (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) : x ≤ t.p.length := by
  obtain ⟨lt,h,le,_⟩ := c.limits hx hj ub
  exact lt.le.trans (h.trans le)

theorem gate_valid (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    Direct.Valid t.p.length (c.gateGap j x) :=
  ⟨(c.limits hx hj ub).1,(c.limits hx hj ub).2.1.trans (c.limits hx hj ub).2.2.1⟩

theorem window_width (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    (c.win j x).width ≤ c.cap := by
  have := c.limits hx hj ub
  unfold Window.width
  omega

theorem gate_width (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    (c.gateGap j x).2 - (c.gateGap j x).1 ≤ c.cap := by
  have := c.limits hx hj ub
  change (c.win j x).lo - x ≤ c.cap
  omega

theorem free (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) (inW : (c.win j x).contains i) :
    c.line.p.getVert i ∉ c.R :=
  c.land.off x hx j hj ub i ((c.limits hx hj ub).1.le.trans inW.1) inW.2

theorem gate_free (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    c.line.p.getVert (c.gateGap j x).1 ∉ c.R ∧
    c.line.p.getVert (c.gateGap j x).2 ∉ c.R := by
  obtain ⟨xlo,lohi,_⟩ := c.limits hx hj ub
  exact ⟨c.land.off x hx j hj ub _ le_rfl (xlo.le.trans lohi),
    c.land.off x hx j hj ub _ xlo.le lohi⟩

theorem gate_fixed (hx : x ∈ c.good) (hj : 1 ≤ j) (ub : j ≤ c.J) :
    (c.gateGap j x).1 ∈ c.fixed ∧ (c.gateGap j x).2 ∈ c.fixed :=
  ⟨c.land.root x hx,(c.land.pins _ hx _ hj ub).1⟩

theorem face_valid (hx : x ∈ c.good) (hj : 2 ≤ j) (ub : j ≤ c.J) :
    Direct.Valid t.p.length (c.faceGap j x) := by
  have bound := (c.gate_valid hx (by omega : 1 ≤ j) ub).2
  have adj := c.land.adjacent _ hx _ hj ub
  exact ⟨show (c.win (j-1) x).hi < (c.win j x).lo by omega,bound⟩

theorem face_width (hx : x ∈ c.good) (hj : 2 ≤ j) (ub : j ≤ c.J) :
    (c.faceGap j x).2 - (c.faceGap j x).1 ≤ c.cap := by
  have := c.limits hx (by omega : 1 ≤ j) ub
  have := c.limits hx (by omega : 1 ≤ j-1) (by omega)
  change (c.win j x).lo - (c.win (j-1) x).hi ≤ c.cap
  omega

theorem face_free (hx : x ∈ c.good) (hj : 2 ≤ j) (ub : j ≤ c.J) :
    c.line.p.getVert (c.faceGap j x).1 ∉ c.R ∧
    c.line.p.getVert (c.faceGap j x).2 ∉ c.R :=
  ⟨c.free hx (by omega : 1 ≤ j-1) (by omega)
    ⟨(c.limits hx (by omega : 1 ≤ j-1) (by omega)).2.1,le_rfl⟩,
    (c.gate_free hx (by omega) ub).2⟩

theorem face_fixed (hx : x ∈ c.good) (hj : 2 ≤ j) (ub : j ≤ c.J) :
    (c.faceGap j x).1 ∈ c.fixed ∧ (c.faceGap j x).2 ∈ c.fixed :=
  ⟨(c.land.pins _ hx _ (by omega : 1 ≤ j-1) (by omega)).2,
    (c.land.pins _ hx _ (by omega : 1 ≤ j) ub).1⟩

end Arena
end LargeTransversals.Upper.Search.Forbid

end

end

section

noncomputable section

/-!
# Issuing bands, old owners and the stationary blocks

The two comparisons below are different. To protect an entire issuing
band it suffices to protect its actual contact points and to pin both
endpoints. To count different initial orders one only needs the two
endpoint coordinates of each such band.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern Restore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D H : Finset V}
  {σ : ℕ} {t : Track G P σ}

namespace Arena
variable (c : Arena t D) {W : Finset Band} {b : Band} {i j x y : ℕ}

def walls (W : Finset Band) (i : ℕ) := ∃ b ∈ W, c.pos i ∈ b.points

structure Buffer (W : Finset Band) (H : Finset V) : Prop where
  sub : H ⊆ c.R
  held : ∀ b ∈ W, b.span t ⊆ H
  bounds : ∀ b ∈ W, b.hi ≤ t.p.length
  fixed : ∀ b ∈ W, ∀ x ∈ b.cuts, c.pos x ∈ c.fixed

theorem endpoints (b : Band) : b.lo ∈ b.cuts ∧ b.hi ∈ b.cuts := by
  unfold Band.lo Band.hi
  rcases le_total b.root b.last with h | h
  · simp [Band.cuts,min_eq_left h,max_eq_right h]
  simp [Band.cuts,min_eq_right h,max_eq_left h]

theorem between_iff (hb : b.hi ≤ t.p.length) (hi : i ≤ t.p.length) :
    c.pos i ∈ b.points ↔ Between (c.pos b.lo) (c.pos b.hi) i := by
  have ord : b.lo ≤ b.hi := (min_le_left _ _).trans (le_max_left _ _)
  have h : Between (c.pos b.lo) (c.pos b.hi) (c.pos (c.pos i)) ↔
      Between b.lo b.hi (c.pos i) := flip_between c.rev (ord.trans hb) hb (c.pos_le hi)
  rw [c.pos_pos hi] at h
  rw [h,Band.points,mem_Icc]
  simp only [Between,min_eq_left ord,max_eq_right ord]

theorem walls_edge {k : ℕ} (hb : b ∈ W) (hk : k < t.p.length)
    (lo : b.lo ≤ flipEdge c.rev t.p.length k)
    (hi : flipEdge c.rev t.p.length k < b.hi) : c.walls W k := by
  refine ⟨b,hb,mem_Icc.mpr ?_⟩
  cases he : c.rev <;> simp [pos,Pattern.flip,flipEdge,he] at lo hi ⊢ <;> omega

namespace Buffer

variable {c : Arena t D} (h : c.Buffer W H)

include h

theorem on_wall (mem : c.walls W i) : c.line.p.getVert i ∈ H := by
  obtain ⟨b,hb,hi⟩ := mem
  rw [c.opposite]
  exact h.held _ hb (t.mem_span.mpr ⟨_,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,rfl⟩)

theorem shared (hi : i ≤ t.p.length) (hj : j ≤ t.p.length)
    (same : c.block i = c.block j) (mem : c.walls W i) : c.walls W j := by
  obtain ⟨b,hb,bi⟩ := mem
  have upper := h.bounds b hb
  have points := endpoints b
  have blo : b.lo ≤ b.hi := (min_le_left _ _).trans (le_max_left _ _)
  have l := c.station (h.fixed b hb _ points.1) (c.pos_le (blo.trans upper))
  have u := c.station (h.fixed b hb _ points.2) (c.pos_le upper)
  have ll := l.side c.convex hi hj same
  have uu := u.side c.convex hi hj same
  have left (eq : i = c.pos b.lo) : j = c.pos b.lo := by
    exact l j hj (same.symm.trans (congrArg c.block eq))
  have right (eq : i = c.pos b.hi) : j = c.pos b.hi := by
    exact u j hj (same.symm.trans (congrArg c.block eq))
  refine ⟨b,hb,(c.between_iff upper hj).mpr ?_⟩
  have val := (c.between_iff upper hi).mp bi
  unfold Between at val ⊢
  omega

theorem delimited {bounds : Finset ℕ}
    (marked : ∀ b ∈ W, ∀ z ∈ b.cuts, c.pos z ∈ bounds) :
    Delimited (c.walls W) c.line.p.length bounds := by
  rw [c.length]
  intro x y xy yn clear away i il iu
  rintro ⟨b,hb,bi⟩
  have upper := h.bounds _ hb
  have points := endpoints b
  have left := clear _ (marked _ hb _ points.1)
  have right := clear _ (marked _ hb _ points.2)
  have val := (c.between_iff upper (iu.trans yn)).mp bi
  refine away ⟨b,hb,(c.between_iff upper (xy.le.trans yn)).mpr ?_⟩
  unfold Between at val ⊢
  omega

theorem guard {A B : Window} {M : Mask V}
    (valid : M.Valid c.line.p A B)
    (allow : Allowed c.line.p D c.R c.fixed c.block 3 M)
    (clean : Disjoint (M.critical c.line.p) H)
    (a : ∀ i, A.contains i → c.line.p.getVert i ∉ c.R)
    (b : ∀ i, B.contains i → c.line.p.getVert i ∉ c.R) :
    Guard c.line H (c.walls W) A B M := by
  refine ⟨fun i hi hv => a _ hi (h.sub hv),fun i hi hv => b _ hi (h.sub hv),clean,?_⟩
  intro i hi mem
  rcases Mask.mem_track.mp hi with ha | hb | hm
  · exact a _ ha (h.sub (h.on_wall mem))
  · exact b _ hb (h.sub (h.on_wall mem))
  obtain ⟨j,hj,eq⟩ := allow.witness _ hm
  have bi := (valid.regular i hm).1.trans c.length.le
  have bj := (valid.regular j (valid.inside hj)).1.trans c.length.le
  exact disjoint_left.mp clean (mem_union_right _ (mem_image_of_mem _ hj))
    (h.on_wall (h.shared bi bj eq.symm mem))

end Buffer

/-- The selected issuing intervals of all levels, including the two
immediate parents. -/
def bands (selected : Finset Band) (uses : List Gate) :=
  selected ∪ uses.toFinset.image (fun g => c.S.band g.parent)

theorem buffer {E : Finset V} {selected : Finset Band} {coords : Finset ℕ}
    {pos : Fin 2 → ℕ} {cs : List Splice.Cut} {uses : List Gate}
    (sites : Selected t c.prev E coords selected) (gates : GateList c.S pos cs uses) :
    c.Buffer (c.bands selected uses) (shield c.S E uses) := by
  constructor
  · intro x hx
    rcases mem_union.mp hx with hm | hm
    · exact c.sec.previous (mem_sdiff.mp hm).1
    obtain ⟨g,hg,m⟩ := mem_biUnion.mp hm
    exact c.sec.held _ (gates.each g (List.mem_toFinset.mp hg)).pool m
  · intro b hb
    rcases mem_union.mp hb with h | h
    · exact (sites.clean b h).trans subset_union_left
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact fun _ mem => mem_union_right _ (mem_biUnion.mpr
      ⟨_,hg,c.S.held _ (gates.each g (List.mem_toFinset.mp hg)).pool mem⟩)
  · intro b hb
    rcases mem_union.mp hb with h | h
    · exact sites.bound b h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact c.S.length _ (gates.each g (List.mem_toFinset.mp hg)).pool
  · intro b hb
    rcases mem_union.mp hb with h | h
    · exact c.sec.oldPins _ (sites.sub h)
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact c.sec.pins _ (gates.each g (List.mem_toFinset.mp hg)).pool

end Arena
end LargeTransversals.Upper.Search.Forbid

end

end

section

noncomputable section

/-!
# Reading a provisional circuit in the current coordinates

The cuts at the two immediate parents are put back into the same list
of protected bands as the earlier cuts. The young gates alone require
a separate list of literal cuts.
-/

namespace LargeTransversals.Upper.Search.Forbid
open SimpleGraph Finset Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ}

namespace Arena

variable (c : Arena t D) {p i : ℕ}

theorem inside_parent (hp : p ∈ c.S.pool) (l : (c.parentGap p).1 ≤ i)
    (h : i ≤ (c.parentGap p).2) : c.pos i ∈ (c.S.band p).points := by
  have pp := c.port_range hp
  have root := c.S.root p hp
  have len := c.S.length p hp
  rw [Band.points,mem_Icc]
  unfold Band.lo Band.hi at *
  cases revEq : c.rev <;> simp [pos,Pattern.flip,revEq] at l h ⊢ <;> omega

/-- Data for either of the two physical tests. The sorted pair of old
root positions refers to the original track. The literal cuts refer to
the local track. -/
structure Packet (d : ℕ) (L : List Direct.Gap) (cs : List Splice.Cut) (uses : List Gate)
    (pos : Fin 2 → ℕ) (E : Finset V) : Prop where
  layout : Splice.Layout t.p.length cs
  test : Inherit.Test t d c.prev pos (flipSites c.rev t.p.length cs) E
  jobs : GateList c.S pos (flipSites c.rev t.p.length cs) uses
  count : uses.length = 2
  source : ∀ i, ∃ u ∈ uses, pos i = u.parent
  pins : ∀ x ∈ cs, x.lo ∈ c.fixed ∧ x.hi ∈ c.fixed
  part : ∀ e ∈ cs, (e.lo,e.hi) ∈ L ∨ ∃ u ∈ uses, (e.lo,e.hi) = c.parentGap u.parent
  cost : loss cs ≤ 5*c.cap

variable {c : Arena t D} {d : ℕ} {L : List Direct.Gap} {cs : List Splice.Cut}
  {uses : List Gate} {pos : Fin 2 → ℕ} {E coords : Finset ℕ} {selected : Finset Band}

theorem bands_old {b : Band} (hb : b ∈ selected) (c : Arena t D) (uses : List Gate) :
    b ∈ c.bands selected uses := mem_union_left _ hb

theorem bands_parent {a : Gate} (ha : a ∈ uses) (c : Arena t D) (selected : Finset Band) :
    c.S.band a.parent ∈ c.bands selected uses :=
  mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr ha))

theorem Packet.untouched {E : Finset V} (pack : c.Packet d L cs uses pos E)
    (away : ¬ c.walls (c.bands selected uses) i)
    (young : ∀ e ∈ L, i < e.1 ∨ e.2 ≤ i) : Splice.keep cs i := by
  intro e he
  rcases pack.part _ he with left | ⟨a,ha,eq⟩
  · exact young _ left
  obtain ⟨elo,ehi⟩ := Prod.mk.inj eq
  rw [elo,ehi]
  by_contra! no
  exact away ⟨_,bands_parent ha _ _,c.inside_parent (pack.jobs.each a ha).pool no.1 no.2.le⟩

theorem ancestor_clear {E : Finset V}
    (old : Selected t c.prev E coords selected) (il : i < t.p.length)
    (away : ¬ c.walls (c.bands selected uses) i) :
    ∀ b ∈ selected, ¬ Cross b.root b.port (flipEdge c.rev t.p.length i) := by
  intro b hb crossed
  have lohi := mem_Icc.mp (old.port hb)
  have low : b.lo ≤ b.root := min_le_left _ _
  have high : b.root ≤ b.hi := le_max_left _ _
  exact away (c.walls_edge (bands_old hb c uses) il
    ((le_min low lohi.1).trans crossed.1)
    (crossed.2.trans_le (max_le high lohi.2)))

theorem original_free {E : Finset V}
    (old : Selected t c.prev E coords selected) {x : ℕ} (hx : x ≤ t.p.length)
    (stable : x ∉ c.fixed) :
    ∀ b ∈ selected, c.pos x ≠ b.root ∧ c.pos x ≠ b.port := by
  intro b hb
  have avoid (z : ℕ) (hz : z ∈ b.cuts) (eq : c.pos x = z) : False := by
    have h : c.pos z ∈ c.fixed := c.sec.oldPins _ (old.sub hb) _ hz
    rw [← eq,c.pos_pos hx] at h
    exact stable h
  exact ⟨avoid b.root (by simp [Band.cuts]),avoid b.port (by simp [Band.cuts])⟩

section Trial

variable [Fintype V] {F : Set (Finset V)} {X : Finset V} {a : ArmParams}
  {z : Arms G F X 0 a} {C : Arena z.t z.d.support.toFinset}
  {E : Finset V} {M T g Z B : ℕ} {u : V ⊕ ℕ} {p : (Over G).Walk u u}
  (pack : C.Packet z.d.length L cs uses pos E)
  (run : Trial z M C.cap C.prev pos (flipSites C.rev z.t.p.length cs)
    E coords selected p)

include pack run in
theorem Packet.panel
    (budget : Budget M C.cap T g Z B z.d.length (z.hi-z.lo) C.S.pool.card) :
    Panel C.line z.d.support.toFinset (shield C.S E uses)
      (C.walls (C.bands selected uses)) C.fixed L C.cap p := by
  refine ⟨run.cycle,?_,run.oriented_ends,?_,?_,?_⟩
  · have gain := run.oriented_gain pack.layout
    have long := budget.long
    have cost := pack.cost
    rw [Nat.add_mul] at long
    simp only [Nat.mul_assoc] at long
    simp only [Nat.mul_assoc] at gain
    omega
  · intro x hx hv
    rcases run.outside _ hx hv with h | ⟨i,h⟩ | h
    · exact Or.inl (List.mem_toFinset.mpr h)
    · obtain ⟨v,hv,e⟩ := pack.source i
      rw [e] at h
      exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr hv,
        C.S.links _ (pack.jobs.each v hv).pool h⟩))
    · exact Or.inr (mem_union_left _ h)
  · intro i hi free
    rw [C.length] at hi
    exact run.oriented_sound pack.layout hi (fun e he =>
      ⟨fun eq => free (eq.symm ▸ (pack.pins e he).1),
       fun eq => free (eq.symm ▸ (pack.pins e he).2)⟩)
      (original_free run.sites hi free)
  · intro i hi free young
    rw [C.length] at hi
    rw [edge_eq_railEdge]
    exact run.oriented_rails hi (pack.untouched free young) (ancestor_clear run.sites hi free)

include pack run in
theorem Packet.exclude
    (budget : Budget M C.cap T g Z B z.d.length (z.hi-z.lo) C.S.pool.card)
    {v : V ⊕ ℕ} {q : (Over G).Walk v v} {spent : ℕ}
    (save : Saved C.line (shield C.S E uses) (C.walls (C.bands selected uses)) p q spent)
    (bill : spent ≤ 12*C.cap)
    (removed : ∀ i < 6, ∀ x, Splice.port cs i x → .inr (i+1) ∉ q.support) : False := by
  apply run.oriented_exclude_gates pack.layout pack.jobs (spent := spent) (q := q)
  · refine Checkpoint.ofOriented C.rev run.sites pack.jobs save.cycle ?_ ?_
      (fun j hj => save.fixed j (Or.inr hj)) ?_ ?_ ?_ save.clear save.cost
    · exact ⟨save.fixed 0 (Or.inl rfl) _ run.oriented_ends.1 (Sym2.mem_iff.mpr (Or.inr rfl)),
        save.fixed 0 (Or.inl rfl) _ run.oriented_ends.2 (Sym2.mem_iff.mpr (Or.inr rfl))⟩
    · intro m hm
      by_cases zero : m = 0
      · exact Or.inl zero
      have old := save.markers m hm
      refine Or.inr ⟨?_,old⟩
      by_contra! small
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
      obtain ⟨x,hx⟩ := run.oriented_markers (show i < 12 by omega) old
      exact removed i (by omega) x hx hm
    · intro i hi
      exact save.sound i (hi.trans C.length.ge)
    · intro b hb i hi low high
      exact save.intact i (hi.trans_le C.length.ge)
        (C.walls_edge (bands_old hb _ _) hi low high)
    · intro a ha i hi low high
      exact save.intact i (hi.trans_le C.length.ge)
        (C.walls_edge (bands_parent ha _ _) hi low high)
  · have cost := pack.cost
    have long := budget.long
    rw [pack.count]
    rw [Nat.add_mul] at long
    omega

end Trial
end Arena
end LargeTransversals.Upper.Search.Forbid

end

end

section

noncomputable section

/-!
# Conditions at a current or an earlier conflict

The obstacle queried at a successful bin concerns only real vertices.
At most three of them can be owned by earlier generations. We exclude
their owners after the two histories are known.
-/

namespace LargeTransversals.Upper.Search.Forbid

open SimpleGraph Finset Inherit Pattern Restore Splice

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P D : Finset V}
  {σ : ℕ} {t : Track G P σ}

namespace Arena
variable (c : Arena t D)

structure Contact (j a y : ℕ) (M : Mask V) (T g : ℕ) : Prop where
  left : a ∈ c.good
  right : y ∈ c.good
  level : 1 ≤ j
  limit : j ≤ c.J
  test : Forbid.Test c.line.p (c.win j a) (c.win j y) M T g
  allowed : Allowed c.line.p D c.R c.fixed c.block 3 M

def fence (M : Mask V) := M.critical c.line.p ∩ c.R

abbrev twoNew (j y a : ℕ) := [c.gateGap j y,c.gateGap j a]
abbrev threeNew (j y a b : ℕ) := [c.faceGap j y,c.gateGap j a,c.gateGap (j-1) b]

namespace Contact

variable {c : Arena t D} {j a y T g : ℕ} {M : Mask V}
  (test : c.Contact j a y M T g)

include test

theorem few : (c.fence M).card ≤ 3 := test.allowed.old

theorem widths : (c.win j a).width ≤ c.cap ∧ (c.win j y).width ≤ c.cap :=
  ⟨c.window_width test.left test.level test.limit,
    c.window_width test.right test.level test.limit⟩

omit test in
theorem clear {E F : Finset V} {uses : List Gate} {u v : ℕ}
    (part : c.fence M ⊆ F) (sub : F ⊆ E)
    (pair : ∀ w ∈ uses, w.parent = u ∨ w.parent = v)
    (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool)
    (first : Disjoint (c.S.area u) F) (second : Disjoint (c.S.area v) F) :
    Disjoint (M.critical c.line.p) (shield c.S E uses) := by
  apply Finset.disjoint_left.mpr
  intro x hx mem
  have focus (old : x ∈ c.R) := part (mem_inter.mpr ⟨hx,old⟩)
  rcases mem_union.mp mem with was | parent
  · have z := mem_sdiff.mp was
    exact z.2 (sub (focus (c.sec.previous z.1)))
  obtain ⟨g,hg,here⟩ := mem_biUnion.mp parent
  rcases pair _ (List.mem_toFinset.mp hg) with eq | eq
  · rw [eq] at here
    exact Finset.disjoint_left.mp first here (focus (c.sec.held _ hu here))
  · rw [eq] at here
    exact Finset.disjoint_left.mp second here (focus (c.sec.held _ hv here))

theorem guard {E F : Finset V} {uses : List Gate} {u v : ℕ}
    {d : ℕ} {L : List Direct.Gap} {cs : List Splice.Cut} {pos : Fin 2 → ℕ}
    {coords : Finset ℕ} {selected : Finset Band}
    (pack : c.Packet d L cs uses pos E) (sites : Selected t c.prev E coords selected)
    (part : c.fence M ⊆ F) (sub : F ⊆ E)
    (pair : ∀ w ∈ uses, w.parent = u ∨ w.parent = v)
    (hu : u ∈ c.S.pool) (hv : v ∈ c.S.pool)
    (first : Disjoint (c.S.area u) F) (second : Disjoint (c.S.area v) F) :
    Guard c.line (shield c.S E uses) (c.walls (c.bands selected uses))
      (c.win j a) (c.win j y) M :=
  (c.buffer sites pack.jobs).guard test.test.valid test.allowed
    (clear part sub pair hu hv first second)
    (fun _ h => c.free test.left test.level test.limit h)
    (fun _ h => c.free test.right test.level test.limit h)

theorem direct (ya : y < a) :
    (c.win j a).avoids (c.twoNew j y a) ∧ (c.win j y).avoids (c.twoNew j y a) := by
  have sep := c.land.separate y test.right a test.left ya j test.level test.limit
  have bound := c.limits test.right test.level test.limit
  have bound' := c.limits test.left test.level test.limit
  constructor <;> intro e he <;> simp only [twoNew,List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl | rfl <;> dsimp only [gateGap] <;> omega

end Contact

end Arena
end LargeTransversals.Upper.Search.Forbid

end

end
