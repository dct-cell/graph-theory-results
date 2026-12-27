module

public import Six.TraceTriangles

/-! On a shattered set, a vertex cannot be an endpoint of a triangle base
both in the graph and in its complement. -/

@[expose] public section
namespace Six.Intervals
open SimpleGraph Finset

variable {Ω Ω' V : Type}

/-- The vertex b is an endpoint of the base of a triangle with the other
two vertices in X. Membership of b in X is imposed separately. -/
def BasePoint (G : SimpleGraph V) (D : PrismLabels Ω V) (X : Finset V) (b : V) : Prop :=
  ∃ a ∈ X, ∃ c ∈ X, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ D.apex a b c

variable [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    {D₁ : PrismLabels Ω V} {D₂ : PrismLabels Ω' V} {X : Finset V} {b : V}

/-- The traces {b,d} and {c,d,f} force their two witnesses to be
nonadjacent in both complementary orientations. -/
theorem no_double_base (r₁ : CornerRules F D₁) (r₂ : CornerRules Fᶜ D₂)
    (hs : (neighbourhoods F).Shatters X) (hb : b ∈ X)
    (p : BasePoint F D₁ X b) (q : BasePoint Fᶜ D₂ X b) : False := by
  obtain ⟨a,ha,c,hc,ab,ac,bc,ap⟩ := p
  obtain ⟨d,hd,f,hf,db,df,bf,dp⟩ := q
  have ad : a ≠ d := fun e => db.2 (e ▸ ab)
  have af : a ≠ f := fun e => bf.2 (e ▸ ab.symm)
  have cd : c ≠ d := fun e => db.2 (e ▸ bc.symm)
  have sx : ({b,d} : Finset V) ⊆ X := insert_subset hb (singleton_subset_iff.mpr hd)
  have sy : ({c,d,f} : Finset V) ⊆ X :=
    insert_subset hc (insert_subset hd (singleton_subset_iff.mpr hf))
  obtain ⟨x,hx⟩ := get_trace hs sx
  obtain ⟨y,hy⟩ := get_trace hs sy
  have bx := (hx b hb).mpr (by simp)
  have dx := (hx d hd).mpr (by simp)
  have cy := (hy c hc).mpr (by simp)
  have dy := (hy d hd).mpr (by simp)
  have fy := (hy f hf).mpr (by simp)
  have ax : ¬ F.Adj a x := by rw [hx a ha]; simp [ab.ne,ad]
  have ay : ¬ F.Adj a y := by rw [hy a ha]; simp [ac.ne,ad,af]
  have by' : ¬ F.Adj b y := by rw [hy b hb]; simp [bc.ne,db.ne.symm,bf.ne]
  have cx : ¬ F.Adj c x := by rw [hx c hc]; simp [bc.ne.symm,cd]
  have byc : Fᶜ.Adj b y := ⟨fun e => db.2 (e.symm ▸ dy),by'⟩
  have fxc : Fᶜ.Adj f x := by
    refine ⟨fun e => df.2 (e.symm ▸ dx),?_⟩
    rw [hx f hf]
    simp [bf.ne.symm,df.ne.symm]
  have hxy := separated r₁ ap ab ac bc ax ay bx cy by' cx
  have hyx := separated r₂ dp db df bf (x := y) (y := x)
    (fun h => h.2 dy) (fun h => h.2 dx) byc fxc (fun h => h.2 bx) (fun h => h.2 fy)
  exact hyx ⟨fun e => by' (e.symm ▸ bx),fun h => hxy h.symm⟩

end Six.Intervals
