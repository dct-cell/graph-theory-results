module

public import Six.MarkerDefs
public import Six.Tree

/-! Short closed walks in the marker graph give the local prism constraints. -/

public section
namespace Six
open SimpleGraph

namespace Marker

variable {C Q : Type} {k : ℕ} (m : Marker C Q k)

/-- Pull the marker back to any alphabet that embeds in its vertex type. -/
noncomputable def pull {A : Type} (e : A ↪ Q) : Marker C A k where
  rel x y c := m.rel (e x) (e y) c
  symm := m.symm
  loopless := m.loopless
  unique := m.unique
  triangle := m.triangle
  square h₁ h₂ h₃ h₄ := (m.square h₁ h₂ h₃ h₄).imp (fun h => e.injective h) (fun h => e.injective h)
  rich S T c hs ht := by
    classical
    obtain ⟨x,hx,y,hy,h⟩ := m.rich (S.image e) (T.image e) c
      (by rwa [Finset.card_image_of_injective _ e.injective])
      (by rwa [Finset.card_image_of_injective _ e.injective])
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨u,hu,v,hv,h⟩

theorem ne {x y : Q} {a : C} (h : m.rel x y a) : x ≠ y := by
  rintro rfl
  exact m.loopless h

/-- An active edge colour in a closed walk of length four occurs again,
even if some other steps are stationary. -/
theorem repeat_four {x y z w : Q} {a b c d : C} (h : m.rel x y a)
    (e : y = z ∨ m.rel y z b) (f : z = w ∨ m.rel z w c)
    (g : w = x ∨ m.rel w x d) :
    (y ≠ z ∧ a = b) ∨ (z ≠ w ∧ a = c) ∨ (w ≠ x ∧ a = d) := by
  rcases e with rfl | e
  · rcases f with rfl | f
    · rcases g with rfl | g
      · exact (m.loopless h).elim
      · exact .inr (.inr ⟨m.ne g,m.unique h (m.symm g)⟩)
    · rcases g with rfl | g
      · exact .inr (.inl ⟨m.ne f,m.unique h (m.symm f)⟩)
      · exact (m.triangle h f g).elim
  · rcases f with rfl | f
    · rcases g with rfl | g
      · exact .inl ⟨m.ne e, m.unique h (m.symm e)⟩
      · exact (m.triangle h e g).elim
    · rcases g with rfl | g
      · exact (m.triangle h e f).elim
      · rcases m.square h e f g with rfl | rfl
        · exact .inl ⟨m.ne e, m.unique h (m.symm e)⟩
        · exact .inr (.inr ⟨m.ne g, m.unique h (m.symm g)⟩)

end Marker

variable {Ω Q V : Type} {k : ℕ} {G : SimpleGraph V}

/-- The marker graph only needs to be read at the actual label of an edge.
At every strict sublabel the two marker values are equal. -/
theorem marker_marks (D : PrismLabels Ω V) (m : Marker (Pattern Ω) Q k)
    (E : Pattern Ω → V → Q)
    (edge : ∀ {x y}, G.Adj x y → m.rel (E (D.P x y) x) (E (D.P x y) y) (D.T x y))
    (fixed : ∀ {x y}, G.Adj x y → ∀ {P}, P ⊂ D.P x y → E P x = E P y)
    (teq : ∀ {x y z w}, G.Adj x y → G.Adj z w → D.P x y = D.P z w →
      (D.T x y = D.T z w ↔ D.fullMicro x y = D.fullMicro z w)) :
    PrismMarks G D := by
  have strict {P T : Pattern Ω} (h : P ⊆ T) (ne : P ≠ T) : P ⊂ T :=
    ⟨h,fun t => ne (Finset.Subset.antisymm h t)⟩
  have tag {x y z w} (a : G.Adj x y) (b : G.Adj z w)
      (h : D.P x y = D.P z w) (ht : D.T x y = D.T z w) :
      D.tag x y = D.tag z w := Prod.ext h ((teq a b h).mp ht)
  have rel {P x y} (a : G.Adj x y) (h : P = D.P x y) :
      m.rel (E P x) (E P y) (D.T x y) := by rw [h]; exact edge a
  have walk {P x y} (a : G.Adj x y) (h : P ⊆ D.P x y) :
      E P x = E P y ∨ m.rel (E P x) (E P y) (D.T x y) := by
    by_cases q : P = D.P x y
    · exact .inr (rel a q)
    · exact .inl (fixed a (strict h q))
  have nonstat {P x y} (a : G.Adj x y) (h : P ⊆ D.P x y) (hne : E P x ≠ E P y) :
      P = D.P x y := by
    by_contra h'
    exact hne (fixed a (strict h h'))
  constructor
  · intro x y z exy exz eyz hp hs
    have hyz : D.P x y ⊂ D.P y z := by
      apply strict hs
      intro q
      exact m.triangle (edge exy) (rel eyz q) (m.symm (rel exz hp))
    have ef := rel exz hp
    rw [← fixed eyz hyz] at ef
    exact ⟨tag exy exz hp (m.unique (edge exy) ef),hyz⟩
  · intro x y z w sq hyz hzw hwx
    rcases m.repeat_four (edge sq.xy) (walk sq.yz hyz) (walk sq.zw hzw) (walk sq.wx hwx)
      with ⟨ne,h⟩ | ⟨ne,h⟩ | ⟨ne,h⟩
    · exact .inl (tag sq.xy sq.yz (nonstat sq.yz hyz ne) h)
    · exact .inr (.inl (tag sq.xy sq.zw (nonstat sq.zw hzw ne) h))
    · exact .inr (.inr (tag sq.xy sq.wx (nonstat sq.wx hwx ne) h))
  · intro x y z w sq hp hz hw
    have pz : D.P x y = D.P z w := congrArg Prod.fst hz
    have pw : D.P y z = D.P w x := congrArg Prod.fst hw
    have hyz := rel sq.yz hp
    have hwx := rel sq.wx (hp.trans pw)
    apply tag sq.xy sq.yz hp
    rcases m.square (edge sq.xy) hyz (rel sq.zw pz) hwx with h | h
    · rw [← h] at hyz
      exact m.unique (edge sq.xy) (m.symm hyz)
    · rw [← h] at hwx
      exact (m.unique (edge sq.xy) (m.symm hwx)).trans
        ((teq sq.yz sq.wx pw).mpr (congrArg Prod.snd hw)).symm

namespace Tree

open Finset
variable [DecidableEq Ω] [Fintype Ω] {d R : ℕ} (T : Tree Ω d R)
  {α : Type} [DecidableEq α]

/-- Equal covered sets of leaves determine equal agreement patterns at any
one level. No assumptions on the level function are needed here. -/
theorem micro_iff_cover (h : ℕ) (x y z w : Ω → α) (hp : T.rows x y = T.rows z w) :
    T.micro h x y = T.micro h z w ↔ cover (T.micro h x y) = cover (T.micro h z w) := by
  refine ⟨congrArg cover, ?_⟩
  unfold micro
  rw [hp]
  set j := heightOf h (T.rows z w)
  have sub (a b c d : Ω → α)
      (eq : cover (T.agreeAt j a b) = cover (T.agreeAt j c d)) :
      T.agreeAt j a b ⊆ T.agreeAt j c d := by
    intro u hu
    refine mem_filter.mpr ⟨(mem_filter.mp hu).1,?_⟩
    intro r hr
    have hm : r ∈ cover (T.agreeAt j a b) := mem_biUnion.mpr ⟨u,hu,hr⟩
    rw [eq] at hm
    obtain ⟨v,hv,hrv⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hv).2 r hrv
  intro eq
  exact Finset.Subset.antisymm (sub _ _ _ _ eq) (sub _ _ _ _ eq.symm)

/-- Specialization to the actual tree labels. -/
theorem marker_marks (h : ℕ) (word : V → Ω → α)
    (m : Marker (Pattern Ω) Q k) (E : Pattern Ω → V → Q)
    (edge : ∀ {x y}, G.Adj x y →
      m.rel (E (T.rows (word x) (word y)) x) (E (T.rows (word x) (word y)) y)
        (T.micro h (word x) (word y)))
    (fixed : ∀ {x y}, G.Adj x y → ∀ {P}, P ⊂ T.rows (word x) (word y) → E P x = E P y) :
    PrismMarks G (T.tags h word) :=
  Six.marker_marks _ m E edge fixed fun {_ _ _ _} _ _ hP => T.micro_iff_cover h _ _ _ _ hP

end Tree
end Six
