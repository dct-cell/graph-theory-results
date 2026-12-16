module

public import LPTLCT.Lower.LinkAccounting

@[expose] public section

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-! ## Pairwise disjoint supports of the surviving layers and arms -/

def armIndex (s : Scale) : Fin s.r ≃ Option (Fin (s.r-1)) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
    have := s.rpos
    omega)

variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

variable [DecidableEq V] {d h : ℕ}

def poles (l : Link I s.r s.k) : Finset V := {z.left l,z.right l}

lemma left_pole (l : Link I s.r s.k) : z.left l ∈ z.poles l := mem_insert_self _ _

lemma right_pole (l : Link I s.r s.k) : z.right l ∈ z.poles l := by simp [poles]

theorem poles_apart {l m : Link I s.r s.k} (ne : l ≠ m) : Disjoint (z.poles l) (z.poles m) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [poles,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with eq|eq
  · exact ne (z.left_inj eq)
  · exact z.apart _ _ eq
  · exact z.apart _ _ eq.symm
  · exact ne (z.right_inj eq)

def arm (t : Term s.k) (j : Fin s.r) : Finset V :=
  z.poles (.inr (t,armIndex s j))

theorem arm_independent (t : Term s.k) :
    (Set.univ : Set (Fin s.r)).PairwiseDisjoint (z.arm t) := by
  intro i _ j _ ne
  refine z.poles_apart ?_
  intro eq
  exact ne ((armIndex s).injective (Prod.mk.inj (Sum.inr.inj eq)).2)

theorem arm_lift (w : z.Works d h) (t : Term s.k) (j : Fin s.r) :
    ∃ x ∈ z.arm t j, ∃ y ∈ z.arm t j,
      (w.graph z.bottom).Adj x y ∧ z.owner x = .inr t ∧
        ∃ e, z.owner y = .inl e := by
  let l : Link I s.r s.k := .inr (t,armIndex s j)
  exact ⟨_,z.left_pole l,_,z.right_pole l,z.external_edge w l,z.leftOwner l,
    z.L.target t (armIndex s j),z.rightOwner l⟩

def boundary (t : Term s.k) : Finset V :=
  univ.image (fun j : Option (Fin (s.r-1)) => z.right (.inr (t,j)))

lemma boundary_card (t : Term s.k) : (z.boundary t).card = s.r := by
  have inj : Function.Injective (fun j : Option (Fin (s.r-1)) => z.right (.inr (t,j))) := by
    intro i j eq
    exact (Prod.mk.inj (Sum.inr.inj (z.right_inj eq))).2
  rw [boundary,card_image_of_injective _ inj,card_univ,Fintype.card_option,Fintype.card_fin]
  have := s.rpos
  omega

theorem boundary_cut (w : z.Works d h) (t : Term s.k) (x y : V)
    (hx : z.owner x = .inr t) (hy : z.owner y ≠ .inr t)
    (adj : (w.graph z.bottom).Adj x y) : y ∈ z.boundary t := by
  obtain ⟨l,eq⟩ := z.external_only w x y (fun h => hy (h.symm.trans hx)) adj
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [z.leftOwner] at hx
    rcases l with a|⟨u,j⟩
    · change Sum.inl a.2.2.1.val = (Sum.inr t : Block I s.k) at hx
      contradiction
    · have same : u = t := Sum.inr.inj hx
      subst u
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  · rw [z.rightOwner] at hx
    obtain ⟨e,he⟩ := Census.right_ordinary z.P z.L l
    rw [he] at hx
    contradiction

theorem living (v : Block I s.k) (S : Finset V) (small : S.card ≤ s.r) :
    ∃ x : {x // x ∉ S}, z.owner x.val = v := by
  have many : S.card < (z.pegs v).card := by
    rw [z.peg_size]
    have := s.rpos
    omega
  obtain ⟨x,hx,free⟩ := exists_mem_notMem_of_card_lt_card many
  exact ⟨⟨x,free⟩,z.peg_owner hx⟩

variable [Fintype I]

def layerPorts (i : Fin s.r) : Finset V :=
  ((univ : Finset (Aux.Edge I s.r)).filter fun a => a.2.1 = some i).biUnion
    fun a => z.poles (.inl a)

theorem layer_independent :
    (Set.univ : Set (Fin s.r)).PairwiseDisjoint z.layerPorts := by
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp hx
  obtain ⟨b,hb,hbx⟩ := mem_biUnion.mp hy
  have diff : (Sum.inl a : Link I s.r s.k) ≠ Sum.inl b := by
    intro eq
    have same := Sum.inl.inj eq
    subst b
    exact ne (Option.some.inj ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  exact Finset.disjoint_left.mp (z.poles_apart diff) hax hbx

theorem layer_lift (w : z.Works d h) (i : Fin s.r) (e f : Aux.V I)
    (adj : (Aux.layer z.P i).Adj e f) :
    ∃ x ∈ z.layerPorts i, ∃ y ∈ z.layerPorts i,
      (w.graph z.bottom).Adj x y ∧ z.owner x = .inl e ∧ z.owner y = .inl f := by
  obtain ⟨a,row,step⟩ := adj.2
  have sub : z.poles (.inl a) ⊆ z.layerPorts i :=
    fun _ h => mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,row⟩,h⟩
  have edge := z.external_edge w (.inl a)
  have left := z.leftOwner (.inl a)
  have right := z.rightOwner (.inl a)
  rcases step with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨_,sub (z.left_pole _),_,sub (z.right_pole _),edge,
      left.trans (congrArg Sum.inl ha),right.trans (congrArg Sum.inl hb)⟩
  exact ⟨_,sub (z.right_pole _),_,sub (z.left_pole _),edge.symm,
    right.trans (congrArg Sum.inl ha),left.trans (congrArg Sum.inl hb)⟩

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Connectivity
open Finset SimpleGraph

variable {B T C D V : Type} [DecidableEq V] {r : ℕ} {G : SimpleGraph V}

/-- Renumber the two sorts of blocks while preserving the actual graph,
all vertex sets, and the layer and terminal connectivity certificates. -/
def Structure.rename (data : Structure G r B T) (f : B ≃ C) (g : T ≃ D) :
    Structure G r C D where
  owner x := (Equiv.sumCongr f g) (data.owner x)
  large a S size := by
    obtain ⟨x,mem⟩ := data.large ((Equiv.sumCongr f g).symm a) S size
    exact ⟨x,by rw [mem,Equiv.apply_symm_apply]⟩
  block S small x y eq := data.block S small x y ((Equiv.sumCongr f g).injective eq)
  layers i := (data.layers i).comap f.symm
  connected i :=
    (data.connected i).map (SimpleGraph.Iso.comap f.symm (data.layers i)).symm.toHom
      (SimpleGraph.Iso.comap f.symm (data.layers i)).symm.surjective
  ports := data.ports
  independent := data.independent
  lift i a b adj := by
    obtain ⟨x,hx,y,hy,e,ha,hb⟩ := data.lift i (f.symm a) (f.symm b) adj
    refine ⟨x,hx,y,hy,e,?_,?_⟩
    · rw [ha]
      exact (Equiv.sumCongr f g).apply_symm_apply (.inl a)
    · rw [hb]
      exact (Equiv.sumCongr f g).apply_symm_apply (.inl b)
  attachment t := data.attachment (g.symm t)
  separate t := data.separate (g.symm t)
  leave t i := by
    obtain ⟨x,hx,y,hy,e,xt,b,yb⟩ := data.leave (g.symm t) i
    refine ⟨x,hx,y,hy,e,?_,f b,?_⟩
    · rw [xt]
      exact (Equiv.sumCongr f g).apply_symm_apply (.inr t)
    · rw [yb]; rfl
  boundary t := by
    obtain ⟨S,sz,sep⟩ := data.boundary (g.symm t)
    refine ⟨S,sz,fun x y xt yt h => sep x y ?_ ?_ h⟩
    · exact (Equiv.sumCongr f g).eq_symm_apply.mpr xt
    · intro eq
      apply yt
      rw [eq]
      exact (Equiv.sumCongr f g).apply_symm_apply (.inr t)

end LargeTransversals.Connectivity

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph Comparison Gadget Switching Plus Site

noncomputable section

/-!
# Connectivity of the assembled graph

Survival inside each block is given by the piece construction. The
disjoint spanning layers and the disjoint terminal arms supply the
remaining requirements. The explicit outside ends of each terminal
form a cut of the required size.
-/

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]
    {n d h : ℕ}

def structureData (z : Board s I V n) (good : Plus.Good z.P z.L s.len)
    (ordinary : Aux.Good z.P s.len) (w : z.Works d h) (hd : s.r ≤ d) :
    Connectivity.Structure (w.graph z.bottom) s.r (Aux.V I) (Term s.k) where
  owner := (z.bus good w).owner
  large := z.living
  block := w.connected z.bottom hd
  layers := Aux.layer z.P
  connected := ordinary.connected
  ports := z.layerPorts
  independent := z.layer_independent
  lift := z.layer_lift w
  attachment := z.arm
  separate := z.arm_independent
  leave := z.arm_lift w
  boundary t := ⟨z.boundary t,z.boundary_card t,z.boundary_cut w t⟩

theorem blockStructure_of_card (z : Board s I (Fin n) n) (m : Fintype.card I = s.m)
    (good : Plus.Good z.P z.L s.len) (ordinary : Aux.Good z.P s.len)
    (w : z.Works d h) (hd : s.r ≤ d) : BlockStructure (w.graph z.bottom) s := by
  let f : Aux.V I ≃ Fin (s.m.choose 2) :=
    Fintype.equivOfCardEq (by rw [Aux.card_V,m,Fintype.card_fin])
  let g : Term s.k ≃ Fin (2*(s.k+1)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin,mul_comm])
  exact ⟨(z.structureData good ordinary w hd).rename f g⟩

theorem blockStructure (z : Board s (Fin s.m) (Fin n) n)
    (good : Plus.Good z.P z.L s.len) (ordinary : Aux.Good z.P s.len)
    (w : z.Works d h) (hd : s.r ≤ d) : BlockStructure (w.graph z.bottom) s :=
  z.blockStructure_of_card (Fintype.card_fin _) good ordinary w hd

theorem exactly (z : Board s (Fin s.m) (Fin n) n)
    (good : Plus.Good z.P z.L s.len) (ordinary : Aux.Good z.P s.len)
    (w : z.Works d h) (hd : s.r ≤ d) :
    Connectivity.Exactly (w.graph z.bottom) s.r :=
  connected_exactly (z.blockStructure good ordinary w hd)

end
end LargeTransversals.Board

end
