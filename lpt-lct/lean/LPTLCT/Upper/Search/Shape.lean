module

public import LPTLCT.Upper.Search.SplitMirror
public import LPTLCT.Upper.Search.GridTerrain
public import LPTLCT.Upper.Search.CountWork

@[expose] public section

section

/-!
# Returning cuts to the physical order

The coordinate used to order a cut can be anywhere in its interval.
Thus the opening of the comparison word is allowed to pass through a
cut. We split the word at the change in representative coordinates,
without cutting any interval itself.
-/

namespace LargeTransversals.Upper.Search.Form

variable {α : Type*} {N q : ℕ} {f : α → ℕ} {xs : List α}

private theorem split_turn (hn : ∀ x ∈ xs, f x ≤ N)
    (ho : xs.Pairwise (fun x y => turn N q (f x) < turn N q (f y))) :
    ∃ a b, xs = a ++ b ∧ (∀ x ∈ a, q ≤ f x) ∧ (∀ x ∈ b, f x < q) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp ho
    by_cases h : f x < q
    · refine ⟨[], x :: xs, rfl, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      by_contra h'
      have hp := hn y (List.mem_cons_of_mem _ hy)
      have hl := hx y hy
      simp only [turn, ite_eq_left h, ite_eq_right h'] at hl
      omega
    · obtain ⟨a,b,he,ha,hb⟩ := ih (fun y hy => hn y (List.mem_cons_of_mem _ hy)) ht
      refine ⟨x :: a, b, by rw [he, List.cons_append], ?_, hb⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_of_not_lt h
      · exact ha _ hy

/-- Split a rotated strictly increasing list into two pieces whose
concatenation in the opposite order is increasing before rotation. -/
theorem unturn_order (hn : ∀ x ∈ xs, f x ≤ N)
    (ho : xs.Pairwise (fun x y => turn N q (f x) < turn N q (f y))) :
    ∃ a b, xs = a ++ b ∧ (b ++ a).Pairwise (fun x y => f x < f y) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := split_turn hn ho
  obtain ⟨h₁,h₂,_⟩ := List.pairwise_append.mp ho
  refine ⟨a,b,rfl,List.pairwise_append.mpr ⟨?_,?_,?_⟩⟩
  · refine h₂.imp_of_mem ?_
    intro x y hx hy h
    simpa only [turn, ite_eq_left (hb x hx), ite_eq_left (hb y hy),
      Nat.add_lt_add_iff_left] using h
  · refine h₁.imp_of_mem ?_
    intro x y hx hy h
    simpa only [turn, ite_eq_right (not_lt_of_ge (ha x hx)),
      ite_eq_right (not_lt_of_ge (ha y hy))] using h
  · exact fun x hx y hy => (hb x hx).trans_le (ha y hy)

end LargeTransversals.Upper.Search.Form

namespace LargeTransversals.Upper.Search.Splice

variable {α : Type*} {N q n : ℕ} {f : α → ℕ} {cs : List α} {site : α → Cut}

/-- The abstract representative order suffices for a physical layout.
The output also specifies the cyclic permutation for port bookkeeping. -/
theorem layout_of_turned (hn : n ≤ N) (hne : cs ≠ [])
    (hvalid : ∀ c ∈ cs, (site c).lo < (site c).hi ∧ (site c).hi ≤ n)
    (hp : ∀ c ∈ cs, (site c).lo ≤ f c ∧ f c ≤ (site c).hi)
    (hs : ∀ c ∈ cs, ∀ e ∈ cs, c ≠ e →
      (site c).hi < (site e).lo ∨ (site e).hi < (site c).lo)
    (ho : cs.Pairwise (fun c e => Form.turn N q (f c) < Form.turn N q (f e)))
    (hc : Circuit (cutWord (cs.map site))) :
    ∃ us vs, cs.map site = us ++ vs ∧ Layout n (vs ++ us) := by
  obtain ⟨a,b,rfl,horder⟩ := Form.unturn_order
    (fun c h => (hp c h).2.trans ((hvalid c h).2.trans hn)) ho
  have hmem {c} (h : c ∈ b ++ a) : c ∈ a ++ b :=
    List.mem_append.mpr (List.mem_append.mp h).symm
  refine ⟨a.map site, b.map site, List.map_append, ?_⟩
  rw [← List.map_append]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have h' := List.map_eq_nil_iff.mp h
    exact hne (by simpa [List.append_eq_nil_iff, and_comm] using h')
  · intro c h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact hvalid x (hmem hx)
  · apply List.pairwise_map.mpr
    refine horder.imp_of_mem ?_
    intro x y hx hy hxy
    have hx' := hmem hx
    have hy' := hmem hy
    have hne' : x ≠ y := fun he => hxy.ne (congrArg f he)
    rcases hs x hx' y hy' hne' with h | h
    · exact h
    · exact False.elim (hxy.not_ge (((hp y hy').2.trans h.le).trans (hp x hx').1))
  · simp only [cutWord, List.map_append] at hc ⊢
    exact hc.turn

end LargeTransversals.Upper.Search.Splice

end

section

/-!
# Physical layout of a first-arrival test

The abstract plan was chosen after rotating coordinates. The receiver
comparison and hence the two ordered ends of each receiver cut can be
read on the original track. The only permutation of the cuts required
to read the layout there is one cyclic shift.
-/

namespace LargeTransversals.Upper.Search.Pattern

open Form

variable {z : Plan} {l : Layout} {y p d t α β : Matrix} {N q n : ℕ}

theorem Cut.start_rotate (c : Cut) (N q : ℕ) (y p t : Matrix) :
    c.start (rotate N q y) (rotate N q p) (rotate N q t) = turn N q (c.start y p t) := by
  cases c <;> rfl

theorem Plan.Good.start_le_finish (h : z.Good l y p d t) {c : Cut} (hc : c ∈ z.cuts l) :
    c.start y p t ≤ c.finish y p t := by
  cases c with
  | root | gate | parent => exact le_rfl
  | receiver a b =>
    exact (h.contactOrder (a,b) ((h.toValid.mem_iff l _).mp hc)).le

theorem Plan.Good.start_order (h : z.Good l y p d t) :
    (z.cuts l).Pairwise (fun c e => c.start y p t < e.start y p t) := by
  apply h.ordered.imp_of_mem
  intro c e hc _ hce
  exact (h.start_le_finish hc).trans_lt hce

theorem Plan.Good.layout_turn
    (h : z.Good l (rotate N q y) (rotate N q p) d (rotate N q t))
    (b : z.Bounds l n y p t α β) (hn : n ≤ N) :
    ∃ us vs, z.sites l y p t α β = us ++ vs ∧ Splice.Layout n (vs ++ us) := by
  refine Splice.layout_of_turned (f := Cut.start y p t) (site := z.site y p t α β)
    (q := q) hn (h.toValid.nonempty l) b.valid ?_ b.separate ?_ ?_
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := b.pivot hc
    exact ⟨h₁,h₂.trans h₃⟩
  · simpa only [Cut.start_rotate] using h.start_order
  · change Splice.Circuit (Splice.cutWord (z.sites l y p t α β))
    rw [Plan.site_word]
    exact h.circuit

theorem Plan.Good.layout_exposed
    (h : z.Good l (rotate N q y) (rotate N q p) d (rotate N q t))
    (b : z.Bounds l n y p t α β) (hn : n ≤ N) :
    ∃ cs, cs.Perm (z.sites l y p t α β) ∧ Splice.Layout n cs ∧
      Splice.Exposed cs (z.pos l y p) 12 := by
  obtain ⟨a,c,he,hl⟩ := h.layout_turn b hn
  have hex := h.toValid.exposed b
  rw [he] at hex
  exact ⟨c ++ a, by rw [he]; exact List.perm_append_comm, hl, hex.turn⟩

end LargeTransversals.Upper.Search.Pattern

namespace LargeTransversals.Upper.Search.Form

open Pattern

variable {scene : Scene} {M : Edges} {initial : Bool} {N : ℕ}

/-- The finite table is applied only after the chosen turn. -/
def Witness.Good (w : Witness scene M initial N) (z : Plan) : Prop :=
  z.Good w.l (rotate N w.q w.y) (rotate N w.q w.p)
    (fun i a => scene.detour (w.p i a)) (rotate N w.q w.t)

theorem Witness.good_of_table (w : Witness scene M initial N) (table : Table) :
    ∃ z, w.Good z := by
  obtain ⟨_,_,_,fits⟩ := w.shapes
  exact table fits

theorem Witness.Good.contact {w : Witness scene M initial N} {z : Plan} (h : w.Good z)
    (r : Entry × Entry) (hr : r ∈ z.receivers) :
    atEntry w.t r.1 < atEntry w.t r.2 :=
  (w.contactTurn _ _ _ _).mp (Plan.Good.contactOrder h r hr)

theorem Witness.Good.rank {w : Witness scene M initial N} {z : Plan} (h : w.Good z) :
    StrictMono (fun i => scene.detour (z.pos w.l w.y w.p i)) := by
  apply Plan.Good.rank_mono h
  intro i
  unfold Plan.pos
  split
  · rename_i hl
    rw [w.base (w.kind.mp hl)]
    rfl
  · rfl

end LargeTransversals.Upper.Search.Form

end

section

/-! # Output in the coordinates of the current search -/

namespace LargeTransversals.Upper.Search.Shape

open Pattern Form

variable {scene : Scene} {M : Edges} {initial : Bool} {N : ℕ}

/-- All cuts, put back into the physical order. The order of slots in
`z.detours` is retained when the cut list is rotated. -/
structure Cuts (w : Witness scene M initial N) (z : Plan) (n d : ℕ) (α β : Matrix) where
  cs : List Splice.Cut
  good : w.Good z
  bounds : z.Bounds w.l n w.y w.p w.t α β
  perm : cs.Perm (z.sites w.l w.y w.p w.t α β)
  arity : z.detours.length = 2 ∨ z.detours.length = 4 ∨ z.detours.length = 6
  roots : ∀ i, z.pos w.l w.y w.p i ∈ Split.coords w.p
  order : StrictMono (fun i => scene.detour (z.pos w.l w.y w.p i))
  layout : Splice.Layout n cs
  exposed : Splice.Exposed cs (z.pos w.l w.y w.p) 12
  small : cs.length ≤ 15
  narrow : ∀ c ∈ cs, 50 * (c.hi - c.lo) ≤ d

variable {w : Witness scene M initial N} {z : Plan} {n d : ℕ} {α β : Matrix}

theorem pos_eq (w : Witness scene M initial N) (z : Plan) (i : Fin z.detours.length) :
    z.pos w.l w.y w.p i = atEntry w.p (z.detours.get i) := by
  unfold Plan.pos
  split
  · rename_i hl
    rw [w.base (w.kind.mp hl)]
  · rfl

theorem Cuts.mem_iff (u : Cuts w z n d α β) {c : Splice.Cut} :
    c ∈ u.cs ↔ ∃ a ∈ z.cuts w.l, z.site w.y w.p w.t α β a = c :=
  u.perm.mem_iff.trans List.mem_map

theorem Cuts.port_iff (s : Cuts w z n d α β) {a u : ℕ} :
    Splice.port s.cs a u ↔
    ∃ e ∈ z.chosen,
      (a = e.1.val ∧ (u = atEntry α e ∨ u = atEntry w.t e)) ∨
      (w.l ≠ .initial ∧ a = 6 + e.1.val ∧ (u = atEntry w.y e ∨ u = atEntry β e)) ∨
      (a = z.detour e ∧ u = atEntry w.p e) := by
  have h : Splice.port s.cs a u ↔ Splice.port (z.sites w.l w.y w.p w.t α β) a u := by
    simp only [Splice.port, s.perm.mem_iff]
  have hpos : (if w.l = .initial then w.y else w.p) = w.p := by
    split
    · rename_i hl
      exact (w.base (w.kind.mp hl)).symm
    · rfl
  rw [h, (Plan.Good.toValid s.good).port_iff, hpos]

theorem cuts_of_bounds (h : w.Good z) (b : z.Bounds w.l n w.y w.p w.t α β) (hn : n ≤ N)
    (small : ∀ a ∈ z.cuts w.l, 50 * (a.hi w.y w.t α β - a.lo w.y w.p w.t α) ≤ d) :
    Nonempty (Cuts w z n d α β) := by
  obtain ⟨cs, perm, layout, exposed⟩ := Plan.Good.layout_exposed h b hn
  have v := Plan.Good.toValid h
  refine ⟨⟨cs,h,b,perm,v.detour_count,?_,h.rank,layout,exposed,?_,?_⟩⟩
  · intro i
    rw [pos_eq]
    exact Split.entry w.p _ _
  · rw [perm.length_eq]
    exact v.sites_size _ _ _ _ _ _
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hc)
    exact small a ha

end LargeTransversals.Upper.Search.Shape

end

section

/-!
# Coordinate hypotheses for a first-arrival test

Every band is specified in the orientation of the current test. Parent
bands point to the right. The beginning of each band is a fixed point of
the block map. Hence a receiver in one block cannot cross a band with
both contacts outside it, even if some earlier reservation lies strictly
between the contacts.
-/

namespace LargeTransversals.Upper.Search.Shape

open Finset Inherit Pattern Form

/-- A family of distinct, short starting intervals with their root and first free point. -/
structure Bands (X : Finset ℕ) (B : ℕ → Band) (forward : Bool) (n d : ℕ) : Prop where
  root : ∀ x ∈ X, (B x).root = x
  directed : ∀ x ∈ X, (B x).Directed forward
  within : ∀ x ∈ X, (B x).hi ≤ n
  narrow : ∀ x ∈ X, 50 * ((B x).hi - (B x).lo) ≤ d
  disjoint : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (B x).points (B y).points

/-- The only exclusions needed here concern the endpoints of actual
first arrivals. We do not ask an entire old support to avoid the gap. -/
structure Geometry (scene : Scene) (X : Finset ℕ) (M : Edges) (initial : Bool)
    (n d : ℕ) (current older : ℕ → Band) : Prop where
  contacts : ∀ e ∈ M, e.2 ≤ n
  short : ∀ e ∈ M, ∀ f ∈ M, scene.block e.2 = scene.block f.2 →
    50 * (f.2 - e.2) ≤ d
  active : Bands X current initial n d
  record : ∀ e ∈ M, ∀ x ∈ X, e.2 ∈ (current x).points →
    x ∈ scene.starts (scene.block e.2)
  past : initial = false → Bands (X.biUnion scene.parents) older true n d
  apart : initial = false → ∀ x ∈ X, ∀ p ∈ X.biUnion scene.parents,
    Disjoint (current x).points (older p).points
  prior : initial = false → ∀ e ∈ M, ∀ p ∈ X.biUnion scene.parents,
    e.2 ∈ (older p).points → p ∈ scene.prior e.2

/-- Free ends in the current direction. -/
def ports (B : ℕ → Band) (x : Matrix) : Matrix := fun i a => (B (x i a)).port

variable {X : Finset ℕ} {B : ℕ → Band} {forward : Bool} {n d x : ℕ}

/-- The actual cut joins a root to a port, regardless of how far the
rest of its band extends. -/
theorem Bands.span (s : Bands X B forward n d) (hx : x ∈ X) :
    (B x).lo ≤ x ∧ x ≤ (B x).hi ∧ (B x).lo ≤ (B x).port ∧ (B x).port ≤ (B x).hi ∧
    (forward = true → x < (B x).port) ∧ (forward = false → (B x).port < x) := by
  have h := s.directed x hx
  have hroot := s.root x hx
  unfold Band.lo Band.hi
  cases forward <;> simp only [Band.Directed, Bool.false_eq_true, ite_true, ite_false] at h <;>
    simp <;> omega

theorem Bands.gap (s : Bands X B forward n d) (hx : x ∈ X) :
    let u := min x (B x).port
    let v := max x (B x).port
    u < v ∧ v ≤ n ∧ 50 * (v-u) ≤ d ∧ Icc u v ⊆ (B x).points := by
  have hs := s.span hx
  have hm := s.narrow x hx
  have hn := s.within x hx
  dsimp only
  refine ⟨?_, by omega, by omega, ?_⟩
  · cases forward <;> simp at hs <;> omega
  · intro i hi
    simp only [Band.points, mem_Icc] at hi ⊢
    omega

/-- A fixed block coordinate inside an interval prevents a same-block
gap with both endpoints outside from crossing the interval. -/
theorem avoid_band {a b x : ℕ} {block : ℕ → ℕ} {J : Band}
    (hm : Monotone block) (hl : block a ≤ a)
    (he : block a = block b) (hfix : block x = x)
    (hx : x ∈ J.points) (ha : a ∉ J.points) (hb : b ∉ J.points) :
    Disjoint (Icc a b) J.points := by
  apply disjoint_left.mpr
  intro i h₁ h₂
  simp only [Band.points, mem_Icc] at hx ha hb h₁ h₂
  have hxb : x ≤ b := by omega
  have hx' := hm hxb
  omega

end LargeTransversals.Upper.Search.Shape

end

section

/-!
# Coordinates used by a first-arrival test

The search itself indexes positions in the direction of its starting
windows. The first-arrival tests read the preceding generation forwards.
Only the initial generation has no preceding generation.
-/

namespace LargeTransversals.Upper.Search.Shape

open Finset Inherit

def view (ini : Bool) (n x : ℕ) := Pattern.flip (!ini) n x

/-- Use the least coordinate of a receiver in the viewing direction.
Beyond the track we extend by the identity. -/
def grid (ini : Bool) (n : ℕ) (block : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ≤ n then Grid.first (block ∘ view ini n) x else x

def keys (ini : Bool) (n : ℕ) (X : Finset ℕ) := X.image (view ini n)

def entries (ini : Bool) (n : ℕ) (M : Form.Edges) : Form.Edges :=
  M.image fun e => (view ini n e.1,view ini n e.2)

def windows (ini : Bool) (n : ℕ) (W : ℕ → Forbid.Window) (x : ℕ) : Band :=
  ⟨x,view ini n (W (view ini n x)).lo,view ini n (W (view ini n x)).hi⟩

variable {n x y : ℕ}

theorem view_le (ini : Bool) (hx : x ≤ n) : view ini n x ≤ n :=
  Pattern.flip_le _ hx

theorem view_view (ini : Bool) (hx : x ≤ n) : view ini n (view ini n x) = x :=
  Pattern.flip_flip _ hx

theorem view_inj (ini : Bool) (hx : x ≤ n) (hy : y ≤ n) :
    view ini n x = view ini n y ↔ x = y :=
  ⟨fun h => (view_view ini hx).symm.trans
    ((congrArg (view ini n) h).trans (view_view ini hy)), congrArg _⟩

theorem grid_le (ini : Bool) (n : ℕ) (block : ℕ → ℕ) (x : ℕ) :
    grid ini n block x ≤ x := by
  unfold grid
  split
  · exact Grid.first_le _ _
  · exact le_rfl

theorem grid_eq (ini : Bool) {block : ℕ → ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    grid ini n block (view ini n x) = grid ini n block (view ini n y) ↔ block x = block y := by
  simp only [grid, ite_eq_left (view_le ini hx), ite_eq_left (view_le ini hy),
    Grid.first_eq_iff, Function.comp_apply, view_view ini hx, view_view ini hy]

end LargeTransversals.Upper.Search.Shape

end

section

/-! # Counting labels and contacts after reversing the track -/

namespace LargeTransversals.Upper.Search.Shape

open Finset

variable {n x y : ℕ} {block : ℕ → ℕ} {X : Finset ℕ} {M : Form.Edges}

theorem grid_spec (ini : Bool) (hx : x ≤ n) :
    block (view ini n (grid ini n block x)) = block (view ini n x) := by
  rw [grid,ite_eq_left hx]
  exact Grid.first_spec (block ∘ view ini n) x

theorem grid_iff (ini : Bool) (hx : x ≤ n) (hy : y ≤ n) :
    grid ini n block x = grid ini n block y ↔ block (view ini n x) = block (view ini n y) := by
  rw [grid,grid,ite_eq_left hx,ite_eq_left hy]
  exact Grid.first_eq_iff

theorem grid_fixed (ini : Bool) (hx : x ≤ n)
    (h : ∀ y ≤ n, block y = block x → y = x) :
    grid ini n block (view ini n x) = view ini n x := by
  have hi := view_le ini hx
  have ha := (grid_le ini n block _).trans hi
  have he := h _ (view_le ini ha) ((grid_spec ini hi).trans (congrArg block (view_view ini hx)))
  exact (view_view ini ha).symm.trans (congrArg (view ini n) he)

private theorem view_convex (ini : Bool) (h : Clear.Convex block n) :
    Clear.Convex (block ∘ view ini n) n := by
  intro x y z hxy hyz hz he
  cases ini
  · change block (n - x) = block (n - z) at he
    change block (n - x) = block (n - y)
    exact he.trans (h _ _ _ (Nat.sub_le_sub_left hyz n)
      (Nat.sub_le_sub_left hxy n) (Nat.sub_le _ _) he.symm)
  · exact h x y z hxy hyz hz he

theorem grid_mono (ini : Bool) (h : Clear.Convex block n) : Monotone (grid ini n block) := by
  intro x y hxy
  by_cases hy : y ≤ n
  · rw [grid, grid, ite_eq_left (hxy.trans hy), ite_eq_left hy]
    let f := block ∘ view ini n
    by_contra! hlt
    have hle : Grid.first f y ≤ x := hlt.le.trans (Grid.first_le _ _)
    have he : f (Grid.first f y) = f x :=
      view_convex ini h _ _ _ hle hxy hy (Grid.first_spec f y)
    exact hlt.not_ge (Nat.find_min' _ he)
  · have hx := (grid_le ini n block x).trans hxy
    simpa only [grid,ite_eq_right hy] using hx

theorem keys_card (ini : Bool) (h : ∀ x ∈ X, x ≤ n) :
    X.card = (keys ini n X).card := by
  symm
  apply card_image_of_injOn
  intro x hx y hy
  exact (view_inj ini (h x hx) (h y hy)).mp

theorem entries_card (ini : Bool) (h : ∀ e ∈ M, e.1 ≤ n ∧ e.2 ≤ n) :
    M.card = (entries ini n M).card := by
  symm
  apply card_image_of_injOn
  intro e he f hf hEq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hEq
  exact Prod.ext ((view_inj ini (h e he).1 (h f hf).1).mp h₁)
    ((view_inj ini (h e he).2 (h f hf).2).mp h₂)

theorem entries_independent (ini : Bool) (h : ∀ e ∈ M, e.1 ≤ n ∧ e.2 ≤ n)
    (hi : Count.Independent block M) : Count.Independent (grid ini n block) (entries ini n M) := by
  constructor
  · intro e he f hf hEq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    have heq := hi.1 hu hv ((view_inj ini (h u hu).2 (h v hv).2).mp hEq)
    rw [heq]
  · intro e he f hf hEq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hEq
    have heq := hi.2 hu hv (Prod.ext ((view_inj ini (h u hu).1 (h v hv).1).mp h₁)
      ((grid_eq ini (block := block) (h u hu).2 (h v hv).2).mp h₂))
    rw [heq]

private theorem image_card_of_classes {α : Type*} (S : Finset α) (f g : α → ℕ)
    (same : ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ g x = g y) :
    (S.image f).card = (S.image g).card := by
  have hit : ∀ a ∈ S.image f, ∃ x ∈ S, f x = a := fun _ ha => mem_image.mp ha
  choose x hx he using hit
  apply card_bij (fun a ha => g (x a ha))
  · exact fun _ ha => mem_image_of_mem _ (hx _ ha)
  · intro a ha b hb h
    exact (he a ha).symm.trans (((same _ (hx _ ha) _ (hx _ hb)).mpr h).trans (he b hb))
  · intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    have ha := mem_image_of_mem f hu
    exact ⟨f u,ha,(same _ (hx _ ha) _ hu).mp (he _ ha)⟩

theorem receivers_card (ini : Bool) (h : ∀ e ∈ M, e.2 ≤ n) (block : ℕ → ℕ) :
    (M.image fun e => block e.2).card =
      ((entries ini n M).image fun e => grid ini n block e.2).card := by
  rw [entries, image_image]
  apply image_card_of_classes
  intro x hx y hy
  exact (grid_eq ini (block := block) (h x hx) (h y hy)).symm

end LargeTransversals.Upper.Search.Shape

end

section

/-! # Starting windows in the coordinates of a first-arrival test -/

namespace LargeTransversals.Upper.Search.Shape

open Finset Forbid Inherit SimpleGraph

variable {i j n x d g : ℕ} {W : ℕ → Window}

theorem windows_view (ini : Bool) (W : ℕ → Window) (hi : i ≤ n) :
    windows ini n W (view ini n i) =
      ⟨view ini n i,view ini n (W i).lo,view ini n (W i).hi⟩ := by
  simp only [windows,view_view ini hi]

theorem windows_mem (ini : Bool) (hi : i ≤ n) (hz : (W i).hi ≤ n) (hw : i ≤ (W i).hi)
    (hx : x ≤ n) :
    view ini n x ∈ (windows ini n W (view ini n i)).points ↔ i ≤ x ∧ x ≤ (W i).hi := by
  rw [windows_view ini W hi]
  cases ini <;> simp [Band.points,Band.lo,Band.hi,view,Pattern.flip] <;> omega

private theorem windows_bound (ini : Bool) (hi : i ≤ n) (hz : (W i).hi ≤ n) :
    (windows ini n W (view ini n i)).hi ≤ n := by
  rw [windows_view ini W hi]
  exact max_le (view_le ini hi) (view_le ini hz)

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {P : Finset V} {σ : ℕ}
  {t : Track G P σ} {C : Grow.Config t} {B : Count.Barriers}

theorem windows_bands (ini : Bool) (h : Count.Core C B W g)
    (hn : ∀ i ∈ C.labels, 50 * ((W i).hi - i) ≤ d) :
    Bands (keys ini t.p.length C.labels) (windows ini t.p.length W) ini t.p.length d := by
  constructor
  · exact fun _ _ => rfl
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hf := h.forward i hi
    obtain ⟨hb,hz⟩ := h.bounds _ hi
    rw [windows_view ini W (h.root_le hi)]
    cases ini <;> simp [Band.Directed,view,Pattern.flip] <;> omega
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact windows_bound ini (h.root_le hi) (h.bounds _ hi).2
  · intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hf := h.forward i hi
    obtain ⟨hb,hz⟩ := h.bounds _ hi
    have hsmall := hn i hi
    rw [windows_view ini W (h.root_le hi)]
    cases ini <;> simp [Band.hi,Band.lo,view,Pattern.flip] <;> omega
  · intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    refine disjoint_left.mpr ?_
    intro x hx hy
    have hI := h.root_le hi
    have hJ := h.root_le hj
    have h₁ := h.bounds _ hi
    have h₂ := h.bounds _ hj
    have xle := (mem_Icc.mp hx).2.trans (windows_bound ini hI h₁.2)
    have xpos := view_le ini xle
    have ix := (windows_mem ini hI h₁.2 ((h.forward _ hi).le.trans h₁.1) xpos).mp
      (by rw [view_view ini xle]; exact hx)
    have jx := (windows_mem ini hJ h₂.2 ((h.forward _ hj).le.trans h₂.1) xpos).mp
      (by rw [view_view ini xle]; exact hy)
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact (h.separation i hi j hj lt).not_ge (jx.1.trans ix.2)
    · exact ne rfl
    · exact (h.separation j hj i hi lt).not_ge (ix.1.trans jx.2)

end LargeTransversals.Upper.Search.Shape

end

section

/-! # The contacts selected by a single first-arrival test -/

namespace LargeTransversals.Upper.Search.Shape

open Finset Inherit Pattern Form

variable {scene : Scene} {M : Edges} {initial : Bool} {r : ℕ}

/-- The selected plan, the word inputs, and the geometric data before
taking a cyclic change of origin. -/
structure Selection (w : Witness scene M initial (2^r)) (z : Plan)
    (X : Finset ℕ) (n d μ : ℕ) (current older : ℕ → Band) : Prop where
  geo : Geometry scene X M initial n d current older
  distinct : Distinct scene X M r μ
  ready : Ready scene X r μ initial
  good : w.Good z

namespace Selection

variable {w : Witness scene M initial (2^r)} {z : Plan}
  {X : Finset ℕ} {n d μ : ℕ} {current older : ℕ → Band}
  (u : Selection w z X n d μ current older)

include u

theorem valid : z.Valid := Plan.Good.toValid u.good

theorem gate (a : Entry) : atEntry w.y a ∈ X :=
  u.distinct.send _ (w.hit a.1 a.2)

theorem parent (h : initial = false) (a : Entry) : atEntry w.p a ∈ X.biUnion scene.parents :=
  mem_biUnion.mpr ⟨_, u.gate a, w.eligible h a.1 a.2⟩

theorem fixed_parent (h : initial = false) (a : Entry) :
    scene.block (atEntry w.p a) = atEntry w.p a := by
  have hr := u.ready
  simp only [Ready,h,Bool.false_eq_true,ite_false] at hr
  exact (hr.2.2.1 _ (u.parent h a)).2

theorem gate_inj {a b : Entry} (ha : a ∈ z.chosen) (hb : b ∈ z.chosen)
    (he : atEntry w.y a = atEntry w.y b) : a = b := by
  apply u.valid.row_inj ha hb
  rcases lt_trichotomy a.1 b.1 with h | e | h
  · exact False.elim ((w.rows _ _ h a.2 b.2).ne he)
  · exact e
  · exact False.elim ((w.rows _ _ h b.2 a.2).ne he.symm)

/-- Both ends, and consequently every position of the gap, are in
the same receiver. -/
theorem block {a b : Entry} (h : (a,b) ∈ z.receivers) :
    scene.block (atEntry w.t a) = scene.block (atEntry w.t b) := by
  have hcol : a.2 = b.2 := u.valid.sameBlock (a,b) h
  unfold atEntry
  rw [hcol]
  exact w.blocks _ _ _

theorem hit_block {a b : Entry} (h : (a,b) ∈ z.receivers)
    {i : ℕ} (hi : i ∈ Icc (atEntry w.t a) (atEntry w.t b)) :
    scene.block (atEntry w.t a) = scene.block i := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  exact le_antisymm (u.distinct.ordered ha) ((u.distinct.ordered hb).trans_eq (u.block h).symm)

theorem receiver_inj {a b c e : Entry} (h : (a,b) ∈ z.receivers)
    (h' : (c,e) ∈ z.receivers)
    (he : scene.block (atEntry w.t a) = scene.block (atEntry w.t c)) : (a,b) = (c,e) := by
  have hcol : a.2 = c.2 := by
    rcases lt_trichotomy a.2 c.2 with h | heq | h
    · exact False.elim ((w.order _ _ h a.1 c.1).ne he)
    · exact heq
    · exact False.elim ((w.order _ _ h c.1 a.1).ne he.symm)
  have hinj : ∀ f ∈ z.receivers, ∀ g ∈ z.receivers, f.1.2 = g.1.2 → f = g := by
    intro f hf g hg e
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim ((u.valid.blocks.rel_get_of_lt h).ne e)
    · rfl
    · exact False.elim ((u.valid.blocks.rel_get_of_lt h).ne e.symm)
  exact hinj _ h _ h' hcol

theorem avoid_gate {a b : Entry} (h : (a,b) ∈ z.receivers) (e : Entry) :
    Disjoint (Icc (atEntry w.t a) (atEntry w.t b)) (current (atEntry w.y e)).points := by
  have root := u.distinct.fixed _ (u.gate e)
  refine avoid_band u.distinct.ordered (u.distinct.left _ (w.hit a.1 a.2))
    (u.block h) root ?_ ?_ ?_
  · exact mem_Icc.mpr ⟨(u.geo.active.span (u.gate e)).1, (u.geo.active.span (u.gate e)).2.1⟩
  · exact fun h => w.away a.1 e.1 a.2 e.2
      (u.geo.record _ (w.hit a.1 a.2) _ (u.gate e) h)
  · exact fun h => w.away b.1 e.1 b.2 e.2
      (u.geo.record _ (w.hit b.1 b.2) _ (u.gate e) h)

theorem avoid_parent (hs : initial = false) {a b : Entry} (h : (a,b) ∈ z.receivers)
    (e : Entry) :
    Disjoint (Icc (atEntry w.t a) (atEntry w.t b)) (older (atEntry w.p e)).points := by
  have hp := u.parent hs e
  have hspan := (u.geo.past hs).span hp
  refine avoid_band u.distinct.ordered (u.distinct.left _ (w.hit a.1 a.2))
    (u.block h) (u.fixed_parent hs e) ?_ ?_ ?_
  · exact mem_Icc.mpr ⟨hspan.1,hspan.2.1⟩
  · exact fun h => w.free hs e.1 e.2 a.1 a.2
      (u.geo.prior hs _ (w.hit a.1 a.2) _ hp h)
  · exact fun h => w.free hs e.1 e.2 b.1 b.2
      (u.geo.prior hs _ (w.hit b.1 b.2) _ hp h)

end Selection
end LargeTransversals.Upper.Search.Shape

end

section

/-! # The three possible types of physical cut intervals -/

namespace LargeTransversals.Upper.Search.Shape

open Finset Inherit Pattern Form

variable {scene : Scene} {M : Edges} {initial : Bool} {r : ℕ}

/-- An interval is contained in the chosen starting band, in the band of
its parent, or in the gap between the two actual receiver contacts. -/
def Contains (w : Witness scene M initial (2^r)) (z : Plan)
    (current older : ℕ → Band) (c : Cut) (i : ℕ) : Prop :=
  (∃ e ∈ z.chosen, c = (if w.l = .initial then Cut.root e else Cut.gate e) ∧
      i ∈ (current (atEntry w.y e)).points) ∨
  (∃ e ∈ z.chosen, initial = false ∧ c = Cut.parent e ∧
      i ∈ (older (atEntry w.p e)).points) ∨
  (∃ a b, (a,b) ∈ z.receivers ∧ c = Cut.receiver a b ∧
      i ∈ Icc (atEntry w.t a) (atEntry w.t b))

namespace Selection

variable {w : Witness scene M initial (2^r)} {z : Plan}
  {X : Finset ℕ} {n d μ : ℕ} {current older : ℕ → Band}
  (u : Selection w z X n d μ current older)

include u

theorem cut_info {c : Cut} (hc : c ∈ z.cuts w.l) :
    let lo := c.lo w.y w.p w.t (ports current w.y)
    let hi := c.hi w.y w.t (ports current w.y) (ports older w.p)
    lo < hi ∧ hi ≤ n ∧ 50 * (hi - lo) ≤ d ∧
      ∀ i ∈ Icc lo hi, Contains w z current older c i := by
  rw [u.valid.mem_iff] at hc
  dsimp only
  cases c with
  | root e =>
    change w.l = .initial ∧ e ∈ z.chosen at hc
    have hs := w.kind.mp hc.1
    have hx := u.gate e
    have hlt := (u.geo.active.span hx).2.2.2.2.1 hs
    have hh := u.geo.active.gap hx
    dsimp only at hh
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hh
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
    intro i hi
    exact Or.inl ⟨e,hc.2,(ite_eq_left hc.1).symm,hh.2.2.2 hi⟩
  | gate e =>
    change w.l ≠ .initial ∧ e ∈ z.chosen at hc
    have hs : initial = false := Bool.eq_false_iff.mpr (fun h => hc.1 (w.kind.mpr h))
    have hx := u.gate e
    have hlt := (u.geo.active.span hx).2.2.2.2.2 hs
    have hh := u.geo.active.gap hx
    dsimp only at hh
    rw [min_eq_right hlt.le, max_eq_left hlt.le] at hh
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
    intro i hi
    exact Or.inl ⟨e,hc.2,(ite_eq_right hc.1).symm,hh.2.2.2 hi⟩
  | parent e =>
    change w.l ≠ .initial ∧ e ∈ z.chosen at hc
    have hs : initial = false := Bool.eq_false_iff.mpr (fun h => hc.1 (w.kind.mpr h))
    have hx := u.parent hs e
    have hlt := ((u.geo.past hs).span hx).2.2.2.2.1 rfl
    have hh := (u.geo.past hs).gap hx
    dsimp only at hh
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hh
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
    intro i hi
    exact Or.inr (Or.inl ⟨e,hc.2,hs,rfl,hh.2.2.2 hi⟩)
  | receiver a b =>
    change (a,b) ∈ z.receivers at hc
    exact ⟨u.good.contact _ hc,u.geo.contacts _ (w.hit b.1 b.2),
      u.geo.short _ (w.hit a.1 a.2) _ (w.hit b.1 b.2) (u.block hc),
      fun _ hi => Or.inr (Or.inr ⟨a,b,hc,rfl,hi⟩)⟩

theorem unique_cut {c e : Cut} {i : ℕ} (hc : Contains w z current older c i)
    (he : Contains w z current older e i) : c = e := by
  rcases hc with ⟨a,ha,rfl,h₁⟩ | ⟨a,ha,hs,rfl,h₁⟩ | ⟨a,b,hab,rfl,h₁⟩ <;>
    rcases he with ⟨f,hf,rfl,h₂⟩ | ⟨f,hf,hs',rfl,h₂⟩ | ⟨f,g,hfg,rfl,h₂⟩
  · have he : atEntry w.y a = atEntry w.y f := by
      by_contra hne
      exact disjoint_left.mp (u.geo.active.disjoint _ (u.gate a) _ (u.gate f) hne) h₁ h₂
    rw [u.gate_inj ha hf he]
  · exact False.elim (disjoint_left.mp (u.geo.apart hs' _ (u.gate a) _ (u.parent hs' f)) h₁ h₂)
  · exact False.elim (disjoint_left.mp (u.avoid_gate hfg a) h₂ h₁)
  · exact False.elim (disjoint_left.mp (u.geo.apart hs _ (u.gate f) _ (u.parent hs a)) h₂ h₁)
  · have he : atEntry w.p a = atEntry w.p f := by
      by_contra hne
      exact disjoint_left.mp ((u.geo.past hs).disjoint _
        (u.parent hs a) _ (u.parent hs f) hne) h₁ h₂
    exact congrArg Cut.parent (w.distinct hs he)
  · exact False.elim (disjoint_left.mp (u.avoid_parent hs hfg a) h₂ h₁)
  · exact False.elim (disjoint_left.mp (u.avoid_gate hab f) h₁ h₂)
  · exact False.elim (disjoint_left.mp (u.avoid_parent hs' hab f) h₁ h₂)
  · have he := u.receiver_inj hab hfg ((u.hit_block hab h₁).trans (u.hit_block hfg h₂).symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl

theorem bounds : z.Bounds w.l n w.y w.p w.t (ports current w.y) (ports older w.p) := by
  constructor
  · intro c hc
    exact ⟨(u.cut_info hc).1,(u.cut_info hc).2.1⟩
  · intro c hc e he hne
    obtain ⟨h₁,_,_,ha⟩ := u.cut_info hc
    obtain ⟨h₂,_,_,hb⟩ := u.cut_info he
    by_contra! h
    let i := max (c.lo w.y w.p w.t (ports current w.y)) (e.lo w.y w.p w.t (ports current w.y))
    apply hne
    exact u.unique_cut (ha i (mem_Icc.mpr (by unfold i; omega)))
      (hb i (mem_Icc.mpr (by unfold i; omega)))

end Selection

theorem Geometry.cuts {n d μ : ℕ} {current older : ℕ → Band} {X : Finset ℕ}
    (g : Geometry scene X M initial n d current older)
    (h : Distinct scene X M r μ) (ready : Ready scene X r μ initial)
    (hN : n ≤ 2^r) {w : Witness scene M initial (2^r)} {z : Plan} (good : w.Good z) :
    Nonempty (Cuts w z n d (ports current w.y) (ports older w.p)) := by
  have u : Selection w z X n d μ current older := ⟨g,h,ready,good⟩
  exact cuts_of_bounds good u.bounds hN (fun _ hc => (u.cut_info hc).2.2.1)

end LargeTransversals.Upper.Search.Shape

end
