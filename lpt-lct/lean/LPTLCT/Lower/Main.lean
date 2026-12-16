module

public import LPTLCT.Lower.AuxiliaryGraphs
public import LPTLCT.Lower.Terminals
public import LPTLCT.Lower.Connectivity

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Proof of the finite graph construction

The same argument on the actual edges of either implementation gives the
comparison for every competing path or cycle. The candidate paths use
only the prescribed contacts and the chosen Hamilton paths of the tiles.
-/

open Comparison Size

namespace Board
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {s : Scale} {n d h : ℕ}

theorem data (z : Board s I V n) (m : Fintype.card I = s.m)
    (ordinary : Aux.Good z.P s.len) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) : BlockData s (w.graph z.bottom) z.labelling := by
  refine ⟨m,z.candidates w m ordinary,?_,?_⟩
  · intro Q path top
    obtain ⟨beyond,big,_⟩ := s.big_competitor top
    obtain ⟨a,kind,sz,cov,tight,_⟩ :=
      (z.score good w (Play.cycle path) ordinary m beyond big).report
    exact ⟨a,kind,sz,cov,tight rfl⟩
  · intro Q path top
    obtain ⟨beyond,big,enough⟩ := s.big_path top
    obtain ⟨x,y,p⟩ := Play.path path
    obtain ⟨a,kind,sz,cov,_,full⟩ := (z.score good w p ordinary m beyond big).report
    refine ⟨a,kind,sz,cov,?_⟩
    intro small two filled
    obtain ⟨i,all⟩ := full small two filled
    exact w.closed_path (z.base good) p path big enough i all

/-- Package the actual n-vertex graph and its real route comparison.
We can use equality for the spanning-subgraph transfer. -/
noncomputable def layout (z : Board s (Fin s.m) (Fin n) n)
    (ordinary : Aux.Good z.P s.len) (good : Plus.Good z.P z.L s.len)
    (w : z.Works d h) (degree : s.r ≤ d) : Layout s n d h where
  denseGraph := w.graph z.bottom
  graph := w.graph z.bottom
  subset := le_rfl
  labelling := z.labelling
  data := z.data (Fintype.card_fin _) ordinary good w
  keep := z.candidates w (Fintype.card_fin _) ordinary
  seams := w.seams z.bottom
  regions := z.blockStructure good ordinary w degree
  color := z.paint
  proper := w.bip (z.base good)
  pieces := w.pieces (z.base good)
  degrees := w.degree z.bottom

end Board

variable {C₀ r k n d h : ℕ}

/-- The vertex coordinates and all auxiliary edges can be chosen together. -/
theorem board_exists (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (capacity : 8*(auxOrder C₀ r k)^3 ≤ n) :
    let s := parameters C₀ r k n big hr hk capacity
    ∃ z : Board s (Fin s.m) (Fin n) n,
      Aux.Good z.P s.len ∧ Plus.Good z.P z.L s.len := by
  let s := parameters C₀ r k n big hr hk capacity
  obtain ⟨dv⟩ := Piece.Division.exists_division C₀ r k n big hr hk capacity
  obtain ⟨P,a⟩ := Aux.exists_good_parameters big hr hk
  obtain ⟨L,g⟩ := Plus.parameters_good big hr hk capacity a
  have card : Fintype.card (Site.Points (Fin s.m) dv) = Fintype.card (Fin n) :=
    (Site.points_size dv (Fintype.card_fin _)).trans (Fintype.card_fin _).symm
  let z : Board s (Fin s.m) (Fin n) n := ⟨dv,Fintype.equivOfCardEq card,P,L⟩
  exact ⟨z,a,g⟩

theorem build_dense (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (capacity : 8*(auxOrder C₀ r k)^3 ≤ n)
    (room : r ≤ width n (auxOrder C₀ r k)/2) :
    Nonempty (Layout (parameters C₀ r k n big hr hk capacity)
      n (width n (auxOrder C₀ r k)/2) 0) := by
  obtain ⟨z,a,g⟩ := board_exists big hr hk capacity
  have even : width n (auxOrder C₀ r k)%2 = 0 := by unfold width; omega
  obtain ⟨w⟩ := z.dense even room
  exact ⟨z.layout a g w room⟩

theorem build_sparse (big : 10^12 ≤ C₀) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (capacity : 8*(auxOrder C₀ r k)^3 ≤ n)
    (hd : max 3 r ≤ d) (hh : 4 ≤ h) (ev : h%2 = 0)
    (room : 10^6*r^2*(d-1)^(h-3) ≤ width n (auxOrder C₀ r k)) :
    Nonempty (Layout (parameters C₀ r k n big hr hk capacity) n d h) := by
  obtain ⟨z,a,g⟩ := board_exists big hr hk capacity
  have even : width n (auxOrder C₀ r k)%2 = 0 := by unfold width; omega
  obtain ⟨w⟩ := z.sparse even hd hh ev room
  exact ⟨z.layout a g w (by change r ≤ d; omega)⟩

end LargeTransversals

end

section

namespace LargeTransversals.Lower
open Finset SimpleGraph
open scoped Sym2

open Size Comparison

/-! ## The quantitative statements, for every sufficiently large absolute constant -/
variable {C₀ : ℕ}

theorem dense_bound (big : 10^12 ≤ C₀)
    (r k n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (large : base (24*C₀+43) r k ≤ n) :
    ∃ d, n ≤ base (24*C₀+43) r k*d ∧ Example C₀ n r k d 0 := by
  have size : Size.base (24*C₀+43) r k * (3-1)^(3-3) ≤ n := by simpa using large
  obtain ⟨cap,wide⟩ := sparse_width (d:=3) (h:=3) hr hk (by decide) size
  have room : r ≤ width n (auxOrder C₀ r k)/2 := by
    norm_num at wide
    have : r ≤ r^2 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨w⟩ := build_dense big hr hk cap room
  exact ⟨_,dense_degree hr hk large, w.result (C₀:=C₀) rfl rfl⟩

theorem girth_bound (big : 10^12 ≤ C₀)
    (r k n d h : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hd : max 3 r ≤ d) (hh : 4 ≤ h) (ev : h%2 = 0)
    (large : base (24*C₀+43) r k * (d-1)^(h-3) ≤ n) :
    Example C₀ n r k d h := by
  obtain ⟨order,cover⟩ := sparse_width hr hk (by omega) large
  obtain ⟨w⟩ := build_sparse big hr hk order hd hh ev cover
  exact w.result (C₀:=C₀) ev rfl

/-- The order threshold of the original manuscript. -/
theorem original_threshold_bound (big : 10^12 ≤ C₀)
    (r k g n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (large : (r+1)^((24*C₀+43)*(r^2*k+g)) ≤ n) :
    Example C₀ n r k (max 3 r) g := by
  obtain ⟨hf,ge,ev,_⟩ := round_girth hg
  have ok := original_threshold (C:=24*C₀+43) (by omega) hr hg large
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg,girth,trans⟩ :=
    girth_bound big r k n _ _ hr hk le_rfl hf ev ok
  exact ⟨G,s,kval,rval,ord,bc,conn,deg, fun _ w hw => ge.trans (girth _ w hw),trans⟩

end LargeTransversals.Lower

/-! ## 15  The all-orders and logarithmic conclusions -/

namespace LargeTransversals.Lower
open Size Comparison

variable {C₀ : ℕ}

/-- The improved girth threshold for every positive g, even for g = 1, 2.
The constant is the same as in both main bounds. -/
theorem forEveryGirth (big : 10^12 ≤ C₀)
    (r k g n : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hg : 1 ≤ g)
    (size : (r+1)^((24*C₀+43)*r^2*k+g) ≤ n) :
    Example C₀ n r k (max 3 r) g := by
  obtain ⟨hh,ge,ev,cost⟩ := round_girth hg
  have enough : base (24*C₀+43) r k * (max 3 r-1)^(evenGirth g-3) ≤ n := by
    rw [pow_add] at size
    apply le_trans _ size
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show max 3 r-1 ≤ r+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) cost))
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg,girth,trans⟩ :=
    girth_bound big r k n _ _ hr hk le_rfl hh ev enough
  exact ⟨G,s,kval,rval,ord,bc,conn,deg, fun _ w hw => ge.trans (girth _ w hw),trans⟩

/-- A finite logarithmic lower bound at every order past the threshold.
For fixed r and C₀ the denominator does not depend on n. The integer
k is a common lower bound on girth and on the number of objects avoided. -/
theorem logarithmic (big : 10^12 ≤ C₀) (r n : ℕ) (hr : 1 ≤ r)
    (large : (r+1)^((24*C₀+43)*r^2+1) ≤ n) :
    let k := Nat.log (r+1) n / ((24*C₀+43)*r^2+1)
    1 ≤ k ∧ Example C₀ n r k (max 3 r) k := by
  let c := (24*C₀+43)*r^2
  let k := Nat.log (r+1) n / (c+1)
  have loglarge : c+1 ≤ Nat.log (r+1) n :=
    Nat.le_log_of_pow_le (by omega) large
  have pos : 1 ≤ k := Nat.div_pos loglarge (by omega)
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) large).ne'
  refine ⟨pos,forEveryGirth big r k k n hr pos pos ?_⟩
  apply Nat.pow_le_of_le_log hn
  change c*k+k ≤ _
  rw [← Nat.succ_mul]
  exact Nat.mul_div_le _ _

/-- Simultaneous choice of the growing parameter r=k. The finite budget
also permits one to choose g=k in the sparse example. -/
theorem growing (big : 10^12 ≤ C₀) (k n : ℕ) (hk : 1 ≤ k)
    (large : (k+1)^((24*C₀+44)*k^3) ≤ n) :
    (∃ d, n ≤ base (24*C₀+43) k k*d ∧ Example C₀ n k k d 0) ∧
      Example C₀ n k k (max 3 k) k := by
  have h : (24*C₀+43)*k^2*k+k ≤ (24*C₀+44)*k^3 := by
    have hk3 : k ≤ k^3 := Nat.le_self_pow (by decide) _
    linarith only [hk3]
  have fit := (Nat.pow_le_pow_right (by omega : 0 < k+1) h).trans large
  exact ⟨dense_bound big k k n hk hk
    ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans fit),
    forEveryGirth big k k k n hk hk hk fit⟩

end LargeTransversals.Lower

/-! ## 15a  Exact integer bounds for both statements of the abstract -/

namespace LargeTransversals.Lower
open Size
variable {C₀ : ℕ}

/-- Exact integer form of the two estimates in the abstract, with ε = 1/B.
For every larger ε take B large enough. The dense and sparse witnesses
are not required to be the same graph. -/
theorem abstract_bounds (big : 10^12 ≤ C₀) (r B n : ℕ)
    (hr : 1 ≤ r) (hb : 2 ≤ B)
    (large : (r+1)^((24*C₀+43)*r^2*B) ≤ n) :
    let k := Nat.log (r+1) n / ((24*C₀+43)*r^2*B)
    let d := max 3 r
    1 ≤ k ∧
    (∃ d₀, n^(B-1) ≤ d₀^B ∧ Example C₀ n r k d₀ 0) ∧
      ∃ g, n^(B-1) < (d-1)^(g*B) ∧ Example C₀ n r k d g := by
  let C := 24*C₀+43
  let k := Nat.log (r+1) n / (C*r^2*B)
  let N := base C r k
  let d := max 3 r
  let q := d-1
  have hq : 2 ≤ q := by unfold q d; omega
  have logSize : C*r^2*B ≤ Nat.log (r+1) n := Nat.le_log_of_pow_le (by omega) large
  have hk : 1 ≤ k := Nat.div_pos logSize (by unfold C; positivity)
  have hn : 0 < n := lt_of_lt_of_le (by positivity) large
  have pos : 0 < N := by unfold N base; positivity
  have power : N^B ≤ n := by
    unfold N base
    rw [← pow_mul,show C*r^2*k*B=C*r^2*B*k by ring]
    exact Nat.pow_le_of_le_log hn.ne' (Nat.mul_div_le _ _)
  have dN : q ≤ N := by
    have low : 1 ≤ C*r^2*k := by change 0 < C*r^2*k; unfold C; positivity
    exact le_trans (by unfold q d; omega : q ≤ r+1)
      (by simpa only [pow_one,N,base] using Nat.pow_le_pow_right (by omega : 0 < r+1) low)
  have room : N*q ≤ n := by
    calc
      _ ≤ N*N := Nat.mul_le_mul_left N dN
      _ = N^2 := (sq N).symm
      _ ≤ N^B := Nat.pow_le_pow_right pos hb
      _ ≤ _ := power
  have hd : N ≤ n := le_trans (Nat.le_self_pow (by omega : B ≠ 0) N) power
  have exp : B-1+1=B := by omega
  obtain ⟨d₀,deg,dense⟩ := dense_bound big r k n hr hk hd
  refine ⟨hk,⟨d₀,?_,dense⟩,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hn
    calc
      n*n^(B-1) = n^B := by rw [← pow_succ',exp]
      _ ≤ (N*d₀)^B := Nat.pow_le_pow_left deg _
      _ = N^B*d₀^B := mul_pow _ _ _
      _ ≤ n*d₀^B := Nat.mul_le_mul_right _ power
  let g := Nat.log q (n/N) + 1
  have logPos : 1 ≤ Nat.log q (n/N) := by
    apply Nat.le_log_of_pow_le hq
    rw [pow_one,Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact room
  have budget : N*q^(evenGirth g-3) ≤ n := by
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le pos).mp
    apply Nat.pow_le_of_le_log (Nat.div_pos hd pos).ne'
    unfold evenGirth g
    omega
  obtain ⟨hf,ge,ev,_⟩ := round_girth (show 1 ≤ g by unfold g; omega)
  obtain ⟨G,s,kval,rval,ord,bc,conn,deg',girth,trans⟩ :=
    girth_bound big r k n d (evenGirth g) hr hk le_rfl hf ev budget
  refine ⟨g,?_,G,s,kval,rval,ord,bc,conn,deg',fun _ w hw => ge.trans (girth _ w hw),trans⟩
  have hi : n < N*q^g := by
    rw [Nat.mul_comm,← Nat.div_lt_iff_lt_mul pos]
    exact Nat.lt_pow_succ_log_self hq _
  change n^(B-1) < q^(g*B)
  apply Nat.lt_of_mul_lt_mul_left
  calc
    n*n^(B-1) = n^B := by rw [← pow_succ',exp]
    _ < (N*q^g)^B := Nat.pow_lt_pow_left hi (by omega)
    _ = N^B*q^(g*B) := by rw [mul_pow,pow_mul]
    _ ≤ n*q^(g*B) := Nat.mul_le_mul_right _ power

end LargeTransversals.Lower

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
## The question at connectivity four

The absence of a Gallai vertex is stated directly, in terms of actual longest
paths. The same graph has no vertex common to all longest cycles.
-/

open Route Pairs
variable {V : Type} [DecidableEq V]

lemma omit_vertex {S : Finset V} {F : Route V → Prop}
    (m : Minimum 1 2 (family Route.verts F) S) (x : V) :
    ∃ p, Best F p ∧ x ∉ p.verts := by
  by_contra! no
  have singleton : Hits 1 (family Route.verts F) {x} := by
    rintro _ ⟨p,hp,rfl⟩
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_singleton_self _,no p hp⟩⟩
  have := m.2.2 _ singleton
  simp at this

def NoCommonVertices (G : SimpleGraph V) : Prop :=
  (∀ x, (∃ p, Best (Route.Path G) p ∧ x ∉ p.verts) ∧
         ∃ c, Best (Cycle G) c ∧ x ∉ c.verts) ∧
  ∃ S, Minimum 1 2 (family Route.verts (Route.Path G)) S ∧
       Minimum 1 2 (family Route.verts (Cycle G)) S ∧
       Minimum 1 2 (family Route.verts (Route.Path G) ∪ family Route.verts (Cycle G)) S

theorem Example.no_common {C₀ n r d g : ℕ} (ex : Example C₀ n r 1 d g) :
    ∃ G : SimpleGraph (Fin n), (∃ c, Girth.TwoColors G c) ∧
      Connectivity.Exactly G r ∧ HasDegree G d ∧ Girth.AtLeast G g ∧ NoCommonVertices G := by
  obtain ⟨G,s,kval,_,_,bip,conn,deg,girth,hit,_⟩ := ex
  obtain ⟨S,paths,cycles,both⟩ := hit.1.common
  rw [kval] at paths cycles both
  exact ⟨G,bip,conn,deg,girth,(fun x => ⟨omit_vertex paths x,omit_vertex cycles x⟩),
    S,paths,cycles,both⟩

/-- The first case above connectivity three already has a negative
answer for common vertices, on every sufficiently large order. -/
theorem four_connected :
    ∃ N, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      (∃ c, Girth.TwoColors G c) ∧ Connectivity.Exactly G 4 ∧ NoCommonVertices G := by
  refine ⟨Size.base (24*10^12+43) 4 1, ?_⟩
  intro n large
  obtain ⟨_,_,ex⟩ := Lower.dense_bound (C₀:=10^12) le_rfl 4 1 n (by decide) (by decide) large
  obtain ⟨G,bip,conn,_,_,no⟩ := ex.no_common
  exact ⟨G,bip,conn,no⟩

end LargeTransversals

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-!
# Lower bounds for longest path and cycle transversals

For a family on a ground set of objects, Minimum j t family S asserts
that S meets every member at least j times, has t objects, and is as
small as possible.

The theorems below use genuine paths and cycles in an n-vertex simple
graph. They have no input about a graph, a random choice or a certificate.
See Lower.dense_bound and Lower.girth_bound for the stronger structural
and fractional conclusions.
-/

open Route Pairs

def CommonMinimum {V : Type} [DecidableEq V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ S, Minimum 1 t (family Route.verts (Route.Path G)) S ∧
       Minimum 1 t (family Route.verts (Cycle G)) S ∧
       Minimum 1 t (family Route.verts (Route.Path G) ∪ family Route.verts (Cycle G)) S

def HasExample (n r k d h : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), (∃ c, Girth.TwoColors G c) ∧
    Connectivity.Exactly G r ∧ HasDegree G d ∧ Girth.AtLeast G h ∧ CommonMinimum G (k+1)

lemma Example.forget {C₀ n r k d h : ℕ} (a : Example C₀ n r k d h) : HasExample n r k d h := by
  obtain ⟨G,s,ek,_,_,bip,conn,deg,girth,both,_⟩ := a
  refine ⟨G,bip,conn,deg,girth,?_⟩
  rw [← ek]
  exact both.1.common

/-- The two families have the same *minimum set*, in both the dense
and the prescribed girth constructions. The degree inequality in the
first conclusion is cross-multiplied to avoid integer rounding. -/
theorem lower_bounds :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ r k n : ℕ, 1 ≤ r → 1 ≤ k →
      let N := (r+1)^(C*r^2*k)
      (N ≤ n → ∃ d, n ≤ N*d ∧ HasExample n r k d 0) ∧
      (∀ d h, max 3 r ≤ d → 4 ≤ h → h % 2 = 0 →
        N*(d-1)^(h-3) ≤ n → HasExample n r k d h) ∧
      (∀ g, 1 ≤ g → (r+1)^(C*r^2*k+g) ≤ n → HasExample n r k (max 3 r) g) := by
  refine ⟨24*10^12+43,by decide,?_⟩
  intro r k n hr hk
  refine ⟨?_,?_,?_⟩
  · intro large
    obtain ⟨d,q,a⟩ := Lower.dense_bound (C₀:=10^12) le_rfl r k n hr hk large
    exact ⟨d,q,a.forget⟩
  · intro d h hd hh ev room
    exact (Lower.girth_bound (C₀:=10^12) le_rfl r k n d h hr hk hd hh ev room).forget
  intro g hg room
  exact (Lower.forEveryGirth (C₀:=10^12) le_rfl r k g n hr hk hg room).forget

/-- An explicit finite logarithmic denominator for every positive r. -/
theorem logarithmic_lower (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n ≥ (r+1)^c,
      let k := Nat.log (r+1) n / c
      1 ≤ k ∧ HasExample n r k (max 3 r) k := by
  refine ⟨(24*10^12+43)*r^2+1,by omega,?_⟩
  intro n hn
  obtain ⟨pos,graph⟩ := Lower.logarithmic (C₀:=10^12) le_rfl r n hr hn
  exact ⟨pos,graph.forget⟩

end LargeTransversals

end
