module

public import LPTLCT.Upper.Search.Interface
public import LPTLCT.Upper.SeedCut
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

section

/-! # Exponents for cycle and block lengths, uniform over the input graph -/

namespace LargeTransversals.Upper

open SimpleGraph Finset Filter

namespace ArmNumbers

/-- The exponent of d relative to k, truncated to the allowable range. -/
noncomputable def exponent (k d : ℕ) (b : ℝ) : ℝ :=
  min b (max 0 (Real.logb (k:ℝ) d - 1))

theorem clip {k d : ℕ} {b e : ℝ} (hk : 1 < (k:ℝ)) (hb : 0 ≤ b) (he : 0 ≤ e)
    (lo : (k:ℝ)^(1-e) ≤ d) (hi : (d:ℝ) ≤ (k:ℝ)^(1+b+e)) :
    0 ≤ exponent k d b ∧ exponent k d b ≤ b ∧
    (k:ℝ)^(1+exponent k d b-e) ≤ d ∧ (d:ℝ) ≤ (k:ℝ)^(1+exponent k d b+e) := by
  have hd := (Real.rpow_pos_of_pos (zero_lt_one.trans hk) (1-e)).trans_le lo
  have hlo := (Real.le_logb_iff_rpow_le hk hd).mpr lo
  have hhi := (Real.logb_le_iff_le_rpow hk hd).mpr hi
  unfold exponent
  refine ⟨le_min hb (le_max_left _ _), min_le_left _ _,?_,?_⟩
  · apply (Real.le_logb_iff_rpow_le hk hd).mp
    have key : max 0 (Real.logb k d - 1) ≤ Real.logb k d - 1 + e :=
      max_le (by linarith) (by linarith)
    linarith only [key,min_le_right b (max 0 (Real.logb k d - 1))]
  · apply (Real.logb_le_iff_le_rpow hk hd).mp
    have key : Real.logb k d - 1 - e ≤ min b (max 0 (Real.logb k d - 1)) :=
      le_min (by linarith) ((sub_le_self _ he).trans (le_max_right _ _))
    linarith only [key]

/-- A bounded multiplicative discrepancy at either end of the admissible
range is absorbed by one fixed positive power of k. -/
theorem measure {k n d : ℕ} {b e : ℝ} (hk : 1 < (k:ℝ)) (hb : 0 ≤ b)
    (he : 0 ≤ e) (huge : (10:ℝ)^7 ≤ (k:ℝ)^e)
    (hn : (n:ℝ) ≤ (k:ℝ)^(2+b))
    (lo : k ≤ 10^7*d) (hi : k*d ≤ 10^7*n) :
    0 ≤ exponent k d b ∧ exponent k d b ≤ b ∧
    (k:ℝ)^(1+exponent k d b-e) ≤ d ∧ (d:ℝ) ≤ (k:ℝ)^(1+exponent k d b+e) := by
  have kpos := zero_lt_one.trans hk
  apply clip hk hb he
  · rw [Real.rpow_sub kpos,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos kpos e)]
    exact (show (k:ℝ) ≤ (d:ℝ)*10^7 by rw [mul_comm]; exact_mod_cast lo).trans
      (mul_le_mul_of_nonneg_left huge (Nat.cast_nonneg _))
  · apply le_of_mul_le_mul_left _ kpos
    calc
      (k:ℝ)*d ≤ 10^7*(n:ℝ) := by exact_mod_cast hi
      _ ≤ (k:ℝ)^e * (k:ℝ)^(2+b) := by gcongr
      _ = (k:ℝ) * (k:ℝ)^(1+b+e) := by
        rw [← Real.rpow_add kpos,show e+(2+b) = 1+(1+b+e) by ring,
          Real.rpow_add kpos 1,Real.rpow_one]

end ArmNumbers

namespace Search

/-- The search may fix the exponent of the initial cycle after seeing
its actual length. The threshold is independent of the graph. -/
theorem global_of_arms {ξ : ℝ} (pos : 0 < ξ) (small : ξ ≤ 1/1000) :
    ∀ᶠ k : ℕ in atTop, ∀ {V : Type*} [DecidableEq V] [Fintype V]
      {G : SimpleGraph V} {F : Set (Finset V)} {X : Finset V}
      {scale : ℕ} {b : ArmParams}, τ F = k →
      (Fintype.card V:ℝ) ≤ (k:ℝ)^(2+a ξ) → Intersecting F →
      (∀ A ∈ F, Deficit G A 0) → Pairs.Minimum 1 k F X → Standard k scale b →
      ∀ z : Arms G F X 0 b, k*z.d.length ≤ 10^7*Fintype.card V →
        ∃ x, Global G F z.d.support.toFinset X ξ x k := by
  have hp : 0 < η ξ / 5000 := by unfold η; positivity
  have enough : ∀ᶠ k : ℕ in atTop, (10:ℝ)^7 ≤ (k:ℝ)^(η ξ/5000) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hp).eventually (eventually_ge_atTop _))
  filter_upwards [enough,eventually_ge_atTop (10000:ℕ)] with k huge big
  intro V _ _ G F X scale b hk ord int defi minX standard z len
  have base : 1 < (k:ℝ) := by exact_mod_cast show 1 < k by omega
  have bound : 0 ≤ a ξ := by unfold a; linarith
  have dlow : k/5000 ≤ z.d.length := standard.r.ge.trans z.toAnchored.length
  have dlo : k ≤ 10^7*z.d.length := by omega
  obtain ⟨lo,hi,low,high⟩ := ArmNumbers.measure base bound hp.le huge ord dlo len
  refine ⟨_,pos,small,lo,hi,by omega,ord,int,defi,hk,minX,⟨_,_,z.cycle,rfl⟩,?_,?_,?_,?_⟩
  · rw [← standard.r]
    exact z.toAnchored.marked
  · exact z.cheap.trans_eq hk
  · rwa [cycle_card z.cycle]
  · rwa [cycle_card z.cycle]

end Search
end LargeTransversals.Upper

end

section

/-!
# The two alternatives after linking the outer intervals

A link of small residual cost closes through the middle interval.
Otherwise cut each expensive link into a prefix and a tail, joined by
a single edge. Different pieces keep the disjointness of their links.
-/

namespace LargeTransversals.Upper

open Finset SimpleGraph Pairs

variable {V : Type*}

variable [DecidableEq V] [Fintype V] {G : SimpleGraph V} {F : Set (Finset V)}
  {m : ℕ} {I : Finset V}

/-- A cycle with substantial but bounded cost. -/
def HasSeed (G : SimpleGraph V) (F : Set (Finset V)) (m : ℕ) : Prop :=
  ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧
    m ≤ h F ∅ c.support.toFinset ∧ h F ∅ c.support.toFinset ≤ 7*m

theorem HasSeed.missed (seed : HasSeed G F m) (small : 7*m < τ F) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ m ≤ h F ∅ c.support.toFinset ∧
      h F ∅ c.support.toFinset ≤ 7*m ∧ ∃ A ∈ F, Disjoint A c.support.toFinset := by
  obtain ⟨x,c,hc,low,high⟩ := seed
  exact ⟨x,c,hc,low,high,exists_missed_of_h_lt (high.trans_lt small)⟩

/-- Closing a cheap link through the middle path. -/
theorem SeedFrame.close_link (d : SeedFrame G F m) (l : Link G d.I d.J)
    (ds : Disjoint l.verts d.M) (cheap : h F d.Y l.verts ≤ 4*m) : HasSeed G F m := by
  obtain ⟨p,hp,lo,hi,len⟩ := d.through l.hx l.hy
  have hc : (p.append l.p.reverse).IsCycle := by
    apply join_cycle hp l.isPath len
    intro v hv hv'
    have hy := hi (List.mem_toFinset.mpr hv)
    rcases mem_union.mp hy with hm | h
    · exact (disjoint_left.mp ds (Link.mem_verts.mpr hv') hm).elim
    rcases mem_union.mp h with h | h
    · exact Or.inl (l.left v h hv')
    · exact Or.inr (l.right v h hv')
  refine ⟨_,_,hc,?_,?_⟩
  · rw [vertices_append,vertices_reverse]
    exact d.costM.ge.trans (h_mono _ _ (lo.trans subset_union_left))
  · rw [vertices_append,vertices_reverse]
    have s : p.support.toFinset ∪ l.p.support.toFinset ⊆ d.Y ∪ l.verts :=
      union_subset (hi.trans subset_union_left) subset_union_right
    refine (h_mono F ∅ s).trans ?_
    have bound := h_split F ∅ d.Y l.verts
    rw [empty_union] at bound
    have := d.costY
    omega

/-- The prefix of an expensive link, the next vertex and a connected
tail containing that vertex. -/
structure SeedArm (G : SimpleGraph V) (F : Set (Finset V)) (I : Finset V) (m : ℕ) where
  x : V
  u : V
  v : V
  p : G.Walk x u
  hp : p.IsPath
  e : G.Adj u v
  tail : Finset V
  tail_conn : ConnectedOn G tail
  next_mem : v ∈ tail
  x_mem : x ∈ I
  first : ∀ z ∈ p.support, z ∈ I → z = x
  away : Disjoint tail I
  dis : Disjoint p.support.toFinset tail
  cost : h F I p.support.toFinset = m
  high : 3*m < h F I tail

namespace SeedArm

variable (a : SeedArm G F I m)

def T : Finset V := a.p.support.toFinset

def S : Finset V := I ∪ a.T

def full : Finset V := a.T ∪ a.tail

theorem costT : h F I a.T = m := a.cost

theorem costS (hi : h F ∅ I ≤ 2*m) : h F ∅ a.S ≤ 3*m := by
  have split := h_split F ∅ I a.T
  rw [empty_union,a.costT] at split
  unfold S
  omega

theorem tail_S : Disjoint a.tail a.S := disjoint_union_right.mpr ⟨a.away,a.dis.symm⟩

theorem v_notMem : a.v ∉ a.S := disjoint_left.mp a.tail_S a.next_mem

theorem Tsub : a.T ⊆ a.full := subset_union_left

theorem tail_sub : a.tail ⊆ a.full := subset_union_right

theorem conn : ConnectedOn G a.T := walk_connectedOn a.p

theorem x_T : a.x ∈ a.T := List.mem_toFinset.mpr a.p.start_mem_support

theorem u_T : a.u ∈ a.T := List.mem_toFinset.mpr a.p.end_mem_support

theorem path : (a.p.concat a.e).IsPath := a.hp.concat
  (fun h => disjoint_left.mp a.dis (List.mem_toFinset.mpr h) a.next_mem) _

theorem path_length : m ≤ (a.p.concat a.e).length := by
  have hm := h_le_card F I a.p.support.toFinset
  rw [a.cost,path_card a.hp] at hm
  rwa [Walk.length_concat]

theorem path_verts : (a.p.concat a.e).support.toFinset = a.T ∪ {a.v} := by
  rw [Walk.concat_eq_append,split_vertices]
  simp only [T,Walk.support_nil,List.toFinset_cons,List.toFinset_nil,insert_empty_eq]

end SeedArm

/-- Construct one arm, retaining its entire link as its full support. -/
theorem SeedFrame.cut_link (d : SeedFrame G F m) (l : Link G d.I d.J)
    (hm : 1 ≤ m) (expensive : 4*m < h F d.Y l.verts) :
    ∃ a : SeedArm G F d.I m, a.full = l.verts := by
  have sub : d.I ⊆ d.Y := subset_union_left.trans subset_union_right
  have large : 4*m < h F d.I l.p.support.toFinset :=
    expensive.trans_le (h_anti F l.verts sub)
  obtain ⟨u,v,p,q,e,eq,hp⟩ := cost_prefix (F := F) (S := d.I) l.p hm (by omega)
  have path : (p.append (.cons e q)).IsPath := eq ▸ l.isPath
  have verts : l.verts = p.support.toFinset ∪ q.support.toFinset := by
    rw [Link.verts,eq,split_vertices]
  have dis := split_disjoint path
  have first : ∀ z ∈ p.support, z ∈ d.I → z = l.x := by
    intro z hz hx
    exact l.left z hx (Link.mem_verts.mp (verts.symm ▸ mem_union_left _ (List.mem_toFinset.mpr hz)))
  have away : Disjoint q.support.toFinset d.I := by
    apply Finset.disjoint_left.mpr
    intro z hz hi
    have mem : z ∈ l.verts := by rw [verts]; exact mem_union_right _ hz
    have eqz := l.left z hi (Link.mem_verts.mp mem)
    exact disjoint_left.mp dis (List.mem_toFinset.mpr p.start_mem_support) (eqz ▸ hz)
  have high : 3*m < h F d.I q.support.toFinset := by
    rw [eq,split_vertices] at large
    have add := h_union_le F d.I p.support.toFinset q.support.toFinset
    omega
  exact ⟨⟨l.x,u,v,p,path.of_append_left,e,q.support.toFinset,walk_connectedOn q,
    List.mem_toFinset.mpr q.start_mem_support,l.hx,first,away,dis,hp,high⟩,verts.symm⟩

/-- A common base and a family of disjoint expensive links cut into arms. -/
structure SeedFan (G : SimpleGraph V) (F : Set (Finset V)) (m : ℕ) where
  I : Finset V
  conn : ConnectedOn G I
  cost : h F ∅ I ≤ 2*m
  arm : Fin m → SeedArm G F I m
  apart : Pairwise fun i j => Disjoint (arm i).full (arm j).full

theorem SeedFrame.linked (d : SeedFrame G F m) (hm : 1 ≤ m)
    (L : Linkage G d.I d.J m) (avoid : ∀ i, Disjoint (L.link i).verts d.M) :
    HasSeed G F m ∨ Nonempty (SeedFan G F m) := by
  by_cases cheap : ∃ i, h F d.Y (L.link i).verts ≤ 4*m
  · obtain ⟨i,hi⟩ := cheap
    exact Or.inl (d.close_link _ (avoid i) hi)
  push Not at cheap
  choose a ha using fun i => d.cut_link (L.link i) hm (cheap i)
  refine Or.inr ⟨⟨d.I,d.left,d.costI,a,?_⟩⟩
  intro i j ne
  rw [ha i,ha j]
  exact L.disjoint ne

end LargeTransversals.Upper

end

section

/-!
# Integer parameter estimates for the initial intervals

Only the last volume comparison and the lower bound on the logarithm will
use asymptotics. Here all variables, including the logarithm L, are integers.
-/

namespace LargeTransversals.Upper.ArmNumbers

variable {k n L scale : ℕ}

/-- The search uses this many rows after the initial selection. -/
def params (k L scale : ℕ) : ArmParams where
  r := k/5000
  p := k/L^14
  f := k/L^12
  q := k/L^28
  s := k/L^8
  w := k/L^3
  bad := k/L^30
  scale := scale
  loss := k/L^3
  rounds := L^2

/-- A single comparison absorbs all cubic volume errors. -/
structure Enough (k n L scale : ℕ) : Prop where
  many : 1000000 ≤ L
  depth : 8 ≤ scale
  base : 40*scale ≤ L
  room : L^60 ≤ k
  upper : k < 2^L
  order : n*L^60 < k^3

theorem rounded {d : ℕ} (hd : 0 < d) (le : d ≤ k) :
    k ≤ 2*d*(k/d) := by
  have q : 1 ≤ k/d := Nat.div_pos le hd
  have lim := Nat.mul_le_mul_left d q
  have eq := Nat.div_add_mod k d
  have rem := Nat.mod_lt k hd
  rw [Nat.mul_assoc]
  omega

theorem compare_div {x y c : ℕ} (hx : 0 < x) (size : c*x ≤ y) :
    c*(k/y) ≤ k/x := by
  rw [Nat.le_div_iff_mul_le hx]
  calc
    _ = (c*x)*(k/y) := by ac_rfl
    _ ≤ y*(k/y) := Nat.mul_le_mul_right _ size
    _ ≤ _ := Nat.mul_div_le _ _

theorem choose_floor {y : ℕ} (hy : 2 ≤ y) : y^2 ≤ 4 * y.choose 2 := by
  have low := Nat.mul_le_mul_left y (show y ≤ 2*(y-1) by omega)
  have even : 2 * (y*(y-1)/2) = y*(y-1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self y).two_dvd
  rw [Nat.choose_two_right]
  nlinarith only [low,even]

/-- An integer Bernoulli estimate. -/
theorem double_block {b : ℕ} (hb : 0 < b) : 2*b^b ≤ (b+1)^b := by
  have step (j : ℕ) : (b+j)*b^j ≤ b*(b+1)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = ((b+j+1)*b)*b^j := by rw [pow_succ]; ring
        _ ≤ ((b+j)*(b+1))*b^j := Nat.mul_le_mul_right _ (by nlinarith)
        _ = ((b+j)*b^j)*(b+1) := by ac_rfl
        _ ≤ b*(b+1)^j*(b+1) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ]; ring
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [← Nat.mul_assoc,show b*2 = b+b by omega]
  exact step b

theorem many_doublings {b r j : ℕ} (hb : 0 < b) (hr : b*j ≤ r) :
    b^r * 2^j ≤ (b+1)^r := by
  have h := Nat.pow_le_pow_left (double_block hb) j
  rw [Nat.mul_pow,← pow_mul,← pow_mul] at h
  have q := Nat.mul_le_mul h (Nat.pow_le_pow_left (show b ≤ b+1 by omega) (r-b*j))
  rw [Nat.mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le hr,Nat.mul_comm] at q
  exact q

namespace Enough

variable (e : Enough k n L scale)

include e

theorem pos : 0 < L := lt_of_lt_of_le (by decide) e.many

theorem lp {m : ℕ} (hm : m ≤ 60) : L^m ≤ k :=
  (Nat.pow_le_pow_right e.pos hm).trans e.room

theorem factor {m : ℕ} (hm : m ≤ 60) : k ≤ L^(m+1)*(k/L^m) := by
  have hi := e.many
  rw [pow_succ']
  exact (rounded (Nat.pow_pos e.pos) (e.lp hm)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

theorem supply {m : ℕ} (hm : m ≤ 60) : 1 ≤ k/L^m :=
  Nat.div_pos (e.lp hm) (Nat.pow_pos e.pos)

theorem largek : 1000000*L ≤ k := by
  have h := Nat.mul_le_mul_right L e.many
  rw [← sq] at h
  exact h.trans (e.lp (by decide))

theorem kL : L ≤ k := by
  have := e.largek
  omega

theorem rbig : 40*scale ≤ k/5000 := by
  have := e.largek
  have := e.base
  omega

theorem k_r : k ≤ 6000*(k/5000) := by
  have := e.rbig
  have := e.depth
  omega

theorem rlow : 2 ≤ k/5000 := by
  have := e.rbig
  have := e.depth
  omega

theorem growth :
    (3*scale)^(L^2)*n < (3*scale+1)^(L^2)*(2*(k/5000)) := by
  have hscale := e.depth
  have bpos : 0 < 3*scale := by omega
  have order : n < k^3 := (Nat.le_mul_of_pos_right n (Nat.pow_pos e.pos)).trans_lt e.order
  have big : n < 2^(3*L) := by
    rw [Nat.mul_comm 3 L,pow_mul]
    exact order.trans (Nat.pow_lt_pow_left e.upper (by decide))
  have lim : 3*scale*(3*L) ≤ L^2 := by
    have base := e.base
    have := Nat.mul_le_mul_right L (show 9*scale ≤ L by omega)
    nlinarith only [this]
  exact (Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos bpos)).trans_le
    ((many_doublings bpos lim).trans (Nat.le_mul_of_pos_right _ (by
      have := e.rlow
      omega)))

theorem product_volume {u v i j : ℕ} (size : i+2*j+1 ≤ 60)
    (up : k ≤ L^i*u) (vp : k ≤ L^j*v) (many : 2 ≤ v) :
    n < u*v.choose 2 := by
  have bound : k^3 ≤ L^60*(u*v.choose 2) := by
    calc
      k^3 = k*k^2 := by ring
      _ ≤ (L^i*u) * (L^j*v)^2 := Nat.mul_le_mul up (Nat.pow_le_pow_left vp 2)
      _ = L^(i+2*j)*(u*v^2) := by rw [pow_add,Nat.mul_comm 2 j,pow_mul]; ring
      _ ≤ L^(i+2*j)*(u*(L*v.choose 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((choose_floor many).trans
          (Nat.mul_le_mul_right _ (le_trans (by decide) e.many))))
      _ = L^(i+2*j+1)*(u*v.choose 2) := by rw [pow_succ]; ac_rfl
      _ ≤ L^60*(u*v.choose 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right e.pos size)
  apply Nat.lt_of_mul_lt_mul_right (a := L^60)
  rw [Nat.mul_comm (u*_)]
  exact e.order.trans_le bound

theorem seed_volume : n < 2*(k/5000) * (3*(k/5000)).choose 2 := by
  have r := e.rlow
  have ck := e.k_r.trans (Nat.mul_le_mul_right _ (le_trans (by decide : 6000 ≤ 1000000) e.many))
  exact e.product_volume (i := 1) (j := 1) (by decide)
    (by rw [pow_one]; exact ck.trans (Nat.mul_le_mul_left _ (by omega)))
    (by rw [pow_one]; exact ck.trans (Nat.mul_le_mul_left _ (by omega))) (by omega)

theorem ball_volume : n < (k/L^30) * (k/L^3).choose 2 := by
  have big : 2 ≤ k/L^3 := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos e.pos)]
    have h := e.lp (m := 4) (by decide)
    rw [show 4 = 3+1 by decide,pow_succ'] at h
    exact (Nat.mul_le_mul_right _ (le_trans (by decide) e.many)).trans h
  exact e.product_volume (by decide) (e.factor (m := 30) (by decide))
    (e.factor (m := 3) (by decide)) big

theorem p_volume : n < (k/L^14)^3 := by
  have bound := Nat.pow_le_pow_left (e.factor (m := 14) (by decide)) 3
  rw [Nat.mul_pow,← pow_mul] at bound
  have le := Nat.pow_le_pow_right e.pos (show (14+1)*3 ≤ 60 by decide)
  apply Nat.lt_of_mul_lt_mul_right (a := L^60)
  rw [Nat.mul_comm ((k/L^14)^3) (L^60)]
  exact e.order.trans_le (bound.trans (Nat.mul_le_mul_right _ le))

theorem small_volume : 10^9*n < k^3 := by
  have h : 10^9 ≤ L^2 := (show 10^9 ≤ 1000000^2 by decide).trans
    (Nat.pow_le_pow_left e.many _)
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_right e.pos (by decide)))).trans_lt e.order

end Enough
end LargeTransversals.Upper.ArmNumbers

end

section

/-! # Simultaneous integer constraints for the first search -/

namespace LargeTransversals.Upper.ArmNumbers

variable {k n L scale : ℕ}

namespace Enough

variable (e : Enough k n L scale)
include e

theorem charging : 5000 * (L^2*(k/L^3)) ≤ k := by
  have hi := e.many
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 5000*L^2 ≤ L^3 from
    (Nat.mul_le_mul_right _ (show 5000 ≤ L by omega)).trans_eq (pow_succ' L 2).symm)).trans
      (Nat.mul_div_le _ _)

theorem cheap : k/L^12 + k/L^8 < k/L^3 := by
  have up : k/L^12 ≤ k/L^8 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right e.pos (by decide)) (Nat.pow_pos e.pos)
  have lim : 3*L^3 ≤ L^8 := by
    have hl := e.many
    exact (Nat.mul_le_mul_right _ (show 3 ≤ L by omega)).trans
      ((pow_succ' L 3).symm.le.trans (Nat.pow_le_pow_right e.pos (by decide)))
  have three := compare_div (k := k) (Nat.pow_pos e.pos) lim
  have positive := e.supply (m := 8) (by decide)
  omega

theorem mark_classes : 2*(k/5000)/(k/L^3)+1 ≤ L^5 := by
  have upper : 2*(k/5000) ≤ L^4*(k/L^3) :=
    (show 2*(k/5000) ≤ k by omega).trans (e.factor (m := 3) (by decide))
  have le := Nat.div_le_of_le_mul (show 2*(k/5000) ≤ (k/L^3)*L^4 by
    rwa [Nat.mul_comm (k/L^3)])
  have l := e.many
  have lt := Nat.pow_pos (n := 4) e.pos
  have twice : 2*L^4 ≤ L^5 :=
    (Nat.mul_le_mul_right _ (show 2 ≤ L by omega)).trans_eq (pow_succ' L 4).symm
  omega

theorem count :
    (20*scale+1)*(2*(k/5000)/(k/L^3)+1)*(k/L^28+k/L^30+2) ≤ k/L^14 := by
  have ls := e.base
  have ld := e.depth
  have hl := e.many
  have small : k/L^30 ≤ k/L^28 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right e.pos (by decide)) (Nat.pow_pos e.pos)
  have pos := e.supply (m := 28) (by decide)
  have total : k/L^28+k/L^30+2 ≤ 4*(k/L^28) := by omega
  have classes := Nat.mul_le_mul (show 20*scale+1 ≤ L by omega) e.mark_classes
  have up := Nat.mul_le_mul classes total
  have num : 4*L^20 ≤ L^28 :=
    (Nat.mul_le_mul_right _ (show 4 ≤ L by omega)).trans
      ((pow_succ' L 20).symm.le.trans (Nat.pow_le_pow_right e.pos (by decide)))
  apply up.trans
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos e.pos)]
  calc
    _ = (4*L^20)*(k/L^28) := by ring
    _ ≤ L^28*(k/L^28) := Nat.mul_le_mul_right _ num
    _ ≤ k := Nat.mul_div_le _ _

theorem fits : (params k L scale).Fits k n 0 := by
  refine ⟨e.rlow,e.depth,e.rbig,Nat.zero_le _,e.supply (m := 3) (by decide),?_,?_,
    e.seed_volume,e.growth,e.count,e.supply (m := 8) (by decide),e.cheap,e.ball_volume⟩
  · change L^2*(k/L^3) ≤ k/5000
    have := e.charging
    omega
  · change 5*(14*(k/5000)+L^2*(4*(k/L^3))) ≤ k
    rw [show L^2*(4*(k/L^3)) = 4*(L^2*(k/L^3)) by ring]
    have := e.charging
    omega

theorem narrow : 1000*(k/L^15) ≤ k/L^14 := by
  apply compare_div (Nat.pow_pos e.pos)
  exact (Nat.mul_le_mul_right _ (le_trans (by decide) e.many)).trans_eq (pow_succ' L 14).symm

theorem half : 2*(k/L^14) ≤ (k/5000+1)/2 := by
  have h : 4*(k/L^14) ≤ k/5000 := by
    apply compare_div (by decide)
    have big := (show 4*5000 ≤ 1000000 by decide).trans e.many
    exact big.trans (Nat.le_self_pow (by decide) _)
  omega

theorem budget : 512*(k/L^14) ≤ k/L^12 := by
  apply compare_div (Nat.pow_pos e.pos)
  exact (Nat.mul_le_mul_right _ (le_trans (by decide) e.many)).trans
    ((pow_succ' L 12).symm.le.trans (Nat.pow_le_pow_right e.pos (by decide)))

end Enough

end LargeTransversals.Upper.ArmNumbers

end

section

/-!
# Logarithmic factors and the gain on an ordered path

At the initial stage one fixed exponent 1/8 in the detour estimate is
sufficient. The order hypothesis leaves room for sixty logarithmic factors.
-/

namespace LargeTransversals.Upper.ArmNumbers

open Filter

variable {k n L scale : ℕ} {ξ c : ℝ}

theorem eventually_logK_ge (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, d ≤ Search.logK k := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^d)] with k hk
  exact (Nat.le_log_of_pow_le (by decide) hk).trans (Nat.le_succ _)

theorem eventually_logK_pow (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, (Search.logK k)^m ≤ k := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt m (show (1:ℝ) < 2 by norm_num)
  obtain ⟨d,hd⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  filter_upwards [eventually_logK_ge d,eventually_gt_atTop (0 : ℕ)] with k h hk
  have small : (Search.logK k:ℝ)^m / 2^(Search.logK k) < 1/2 := hd _ h
  have room : (2:ℝ)^Search.logK k ≤ (k:ℝ)*2 := by
    rw [Search.logK,pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_self 2 hk.ne') (by norm_num)
  have bound : (Search.logK k:ℝ)^m < k := by
    have q := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^(Search.logK k))).mp small
    linarith only [q,room]
  exact_mod_cast bound.le

theorem eventually_coefficient (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ (Search.logK k:ℝ)*c := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/c)
  filter_upwards [eventually_logK_ge N] with k hk
  exact (div_le_iff₀ hc).mp (hN.le.trans (by exact_mod_cast hk))

def Room (k n L : ℕ) : Prop :=
  (n:ℝ)*(L:ℝ)^60*(k:ℝ)^(1/8:ℝ) < (k:ℝ)^3

theorem room (pos : 0 < ξ) (hk : 1 < k) (hl : L^240 ≤ k)
    (hn : (n:ℝ) ≤ (k:ℝ)^(2+Search.a ξ)) : Room k n L := by
  have kbig : (1:ℝ) < k := by exact_mod_cast hk
  have kpos := zero_lt_one.trans kbig
  have log : (L:ℝ)^60 ≤ (k:ℝ)^(1/4:ℝ) := by
    calc
      _ = ((L:ℝ)^240)^(1/4:ℝ) := by
        rw [← Real.rpow_natCast_mul (by positivity),
          show (↑(240:ℕ):ℝ)*(1/4:ℝ) = ↑(60:ℕ) by norm_num,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (by norm_num)
  unfold Room
  calc
    _ ≤ (k:ℝ)^(2+Search.a ξ)*(k:ℝ)^(1/4:ℝ)*(k:ℝ)^(1/8:ℝ) := by gcongr
    _ = (k:ℝ)^(2+Search.a ξ+1/4+1/8) := by rw [← Real.rpow_add kpos,← Real.rpow_add kpos]
    _ < (k:ℝ)^(3:ℝ) := Real.rpow_lt_rpow_of_exponent_lt kbig (by unfold Search.a; linarith)
    _ = _ := by norm_num

theorem Room.order (r : Room k n L) (hk : 1 ≤ k) : n*L^60 < k^3 := by
  have coeff := Real.one_le_rpow (show (1:ℝ) ≤ k by exact_mod_cast hk)
    (show (0:ℝ) ≤ 1/8 by norm_num)
  have q : (n:ℝ)*(L:ℝ)^60 < (k:ℝ)^3 :=
    (le_mul_of_one_le_right (by positivity) coeff).trans_lt r
  exact_mod_cast q

theorem eventually_enough (pos : 0 < ξ) (depth : 8 ≤ scale) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ (k:ℝ)^(2+Search.a ξ) →
      Enough k n (Search.logK k) scale ∧ Room k n (Search.logK k) ∧
      1 ≤ (Search.logK k:ℝ)*c := by
  filter_upwards [eventually_gt_atTop (1:ℕ),eventually_logK_ge 1000000,
    eventually_logK_ge (40*scale),eventually_logK_pow 240,eventually_logK_pow 60,
    eventually_coefficient hc] with k hk many base hp hsmall hcoef n order
  have margin := room pos hk hp order
  exact ⟨⟨many,depth,base,hsmall,Nat.lt_pow_succ_log_self (by decide) k,
    margin.order hk.le⟩,margin,hcoef⟩

/-- The detour guaranteed by the ordered-path estimate exceeds the marked
circumference cap. Only this comparison uses a real-valued power of t. -/
theorem Enough.long (e : Enough k n L scale) (r : Room k n L)
    (coef : 1 ≤ (L:ℝ)*c) (kn : k ≤ n)
    (l : ℕ) (gain : c * ((k/L^14:ℕ):ℝ) * (k/L^15:ℕ) ≤ ((k/L^15:ℕ):ℝ)^(1/8:ℝ) * l) :
    2 ≤ l ∧ 8*0 ≤ l ∧ 4*n < k*l := by
  have large : 4*n < k*l := by
    by_contra! le
    let p := k/L^14
    let t := k/L^15
    have kp : (k:ℝ) ≤ (L:ℝ)^15*(p:ℝ) := by
      exact_mod_cast e.factor (m := 14) (by decide)
    have kt : (k:ℝ) ≤ (L:ℝ)^16*(t:ℝ) := by
      exact_mod_cast e.factor (m := 15) (by decide)
    have size : (k:ℝ)*l ≤ 4*(n:ℝ) := by exact_mod_cast le
    have th : (t:ℝ)^(1/8:ℝ) ≤ (k:ℝ)^(1/8:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self k (L^15)) (by norm_num)
    have ln : 4*L^32 ≤ L^60 :=
      (Nat.mul_le_mul_right _ (le_trans (by decide) e.many)).trans
        ((pow_succ' L 32).symm.le.trans (Nat.pow_le_pow_right e.pos (by decide)))
    have log : 4*(L:ℝ)^32 ≤ (L:ℝ)^60 := by exact_mod_cast ln
    change c*(p:ℝ)*t ≤ (t:ℝ)^(1/8:ℝ)*l at gain
    apply (show (n:ℝ)*(L:ℝ)^60*(k:ℝ)^(1/8:ℝ) < (k:ℝ)^3 from r).not_ge
    calc
      (k:ℝ)^3 = (k:ℝ)*((k:ℝ)*(k:ℝ))*1 := by ring
      _ ≤ (k:ℝ)*((L^15*(p:ℝ))*(L^16*(t:ℝ)))*((L:ℝ)*c) := by gcongr
      _ = (k:ℝ)*(L:ℝ)^32*(c*(p:ℝ)*t) := by ring
      _ ≤ (k:ℝ)*(L:ℝ)^32*((t:ℝ)^(1/8:ℝ)*l) := by gcongr
      _ = (k*l:ℝ)*(L:ℝ)^32*(t:ℝ)^(1/8:ℝ) := by ring
      _ ≤ 4*(n:ℝ)*(L:ℝ)^32*(k:ℝ)^(1/8:ℝ) := by gcongr
      _ = (n:ℝ)*(4*(L:ℝ)^32)*(k:ℝ)^(1/8:ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_,Nat.zero_le _,large⟩
  by_contra! small
  have := Nat.mul_le_mul_left k (show l ≤ 1 by omega)
  omega

end LargeTransversals.Upper.ArmNumbers

end
