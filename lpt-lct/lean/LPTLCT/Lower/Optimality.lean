module

public import LPTLCT.Lower.Graphs

@[expose] public section

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Boundaries within a block -/

variable {V : Type*} {G : SimpleGraph V} {a : Flux V} {x y : V} {A B C U : Finset V}
    {b : Option (V × V)}

lemma left_flux [DecidableEq V] (a : Flux V) (d : Disjoint A B) (C : Finset V) :
    flux a (A ∪ B) C = flux a A C + flux a B C := sum_union d

lemma right_flux [DecidableEq V] (a : Flux V) (d : Disjoint A B) (C : Finset V) :
    flux a C (A ∪ B) = flux a C A + flux a C B := by
  simp only [flux,sum_union d,sum_add_distrib]

lemma flux_pieces {J : Type*} [DecidableEq V] {S : Finset J} {f : J → Finset V}
    (a : Flux V) (d : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (C : Finset V) :
    flux a (S.biUnion f) C = ∑ i ∈ S, flux a (f i) C :=
  sum_biUnion (fun i _ j _ ne => d i j ne)

lemma singleton_flux (a : Flux V) (x : V) (A : Finset V) :
    flux a {x} A = ∑ y ∈ A, a x y := by simp [flux]

lemma flux_mono_right (a : Flux V) (C : Finset V) (sub : A ⊆ B) :
    flux a C A ≤ flux a C B := flux_mono a Subset.rfl sub

lemma equal_targets (a : Flux V) (A B C : Finset V) (sub : B ⊆ C)
    (stay : ∀ x ∈ A, ∀ y ∈ C, 0 < a x y → y ∈ B) :
    flux a A B = flux a A C := by
  unfold flux
  refine sum_congr rfl fun x hx => sum_subset sub ?_
  exact fun y hy no => Nat.eq_zero_of_not_pos fun pos => no (stay x hx y hy pos)

variable [DecidableEq V] [Fintype V]

lemma rim_split (a : Flux V) (A : Finset V) :
    flux a A A + rim a A = flux a A univ := by
  unfold rim flux
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun x _ => sum_add_sum_compl A (a x))

lemma rim_union (leg : Legal G a) (d : Disjoint A B) :
    rim a (A ∪ B) + 2 * flux a A B = rim a A + rim a B := by
  have h := rim_split a (A ∪ B)
  rw [left_flux a d,right_flux a d,right_flux a d,left_flux a d,leg.flux_symm B A] at h
  have := rim_split a A
  have := rim_split a B
  omega

lemma rim_le_card (bal : Balanced a U b) (S : Finset V) :
    rim a S + mouths b S ≤ 2*S.card := by
  have := rim_split a S
  have := bal.budget S
  omega

lemma boundary_targets (a : Flux V) (d : Disjoint A B)
    (exit : ∀ x ∈ A, ∀ y ∉ A, 0 < a x y → y ∈ B) :
    rim a A = flux a A B :=
  (equal_targets a A B Aᶜ (fun _ h => mem_compl.mpr fun g => Finset.disjoint_left.mp d g h)
    fun i hi j hj => exit i hi j (mem_compl.mp hj)).symm

omit [Fintype V] in
lemma mouths_mono (b : Option (V × V)) (sub : A ⊆ B) : mouths b A ≤ mouths b B :=
  sum_le_sum_of_subset sub

omit [Fintype V] in
lemma no_mouths (b : Option (V × V)) (sub : A ⊆ B) (h : mouths b B = 0) :
    mouths b A = 0 := Nat.eq_zero_of_le_zero ((mouths_mono b sub).trans h.le)

/-- The structural information about a single competitor accessed by
all the block estimates. -/
structure Play (G : SimpleGraph V) (Q : Route V) (b : Option (V × V)) : Prop where
  legal : Legal G Q.wt
  together : United Q.wt Q.verts
  degree : Balanced Q.wt Q.verts b

namespace Play
open Route
variable {Q : Route V}

theorem cycle (h : Cycle G Q) : Play G Q none := by
  obtain ⟨x,p,hp,rfl⟩ := h
  exact ⟨read_legal p,read_united p,read_cycle p hp⟩

theorem path (h : Route.Path G Q) : ∃ x y, Play G Q (some (x,y)) := by
  obtain ⟨x,y,p,hp,rfl⟩ := h
  exact ⟨x,y,read_legal p,read_united p,read_path p hp⟩

variable (p : Play G Q b)

omit [Fintype V] in
lemma tip_off (no : mouths b B = 0) (hit : x ∈ B) : tip b x = 0 :=
  Nat.eq_zero_of_le_zero ((single_le_sum (f:=tip b) (fun _ _ => Nat.zero_le _) hit).trans no.le)

include p

lemma exit_count (sub : A ⊆ B) (sm : B.card < Q.order) (hit : ∃ x ∈ Q.verts, x ∈ A) :
    2 ≤ rim Q.wt A + mouths b A :=
  p.together.exit_count p.legal p.degree _ hit (outside_of_large ((card_le_card sub).trans_lt sm))

lemma exits (sub : A ⊆ B) (sm : B.card < Q.order) (hit : ∃ x ∈ Q.verts, x ∈ A)
    (no : mouths b B = 0) : 2 ≤ rim Q.wt A := by
  simpa only [no_mouths b sub no,add_zero] using p.exit_count sub sm hit

/-- A closed run of traversed replacements would have no way out of
the block. In particular a set of active replacements has strictly more
distinct ends than members whenever it contains no path endpoint. -/
lemma boundary_slack (sub : A ∪ C ⊆ B) (sm : B.card < Q.order)
    (no : mouths b B = 0) (hit : ∃ x ∈ Q.verts, x ∈ A)
    (d : Disjoint A C) (exit : ∀ x ∈ A, ∀ y ∉ A, 0 < Q.wt x y → y ∈ C) :
    2 + rim Q.wt A ≤ 2*C.card := by
  obtain ⟨x,hx,mem⟩ := hit
  have span := p.exits sub sm ⟨x,hx,mem_union_left _ mem⟩ no
  have part := rim_union p.legal d
  have rim := boundary_targets Q.wt d exit
  have bound := rim_le_card p.degree C
  omega

lemma two_outlets {z w : V} (sub : A ∪ {z,w} ⊆ B) (sm : B.card < Q.order)
    (no : mouths b B = 0) (hit : ∃ x ∈ Q.verts, x ∈ A)
    (d : Disjoint A {z,w}) (ne : z ≠ w)
    (exit : ∀ x ∈ A, ∀ y ∉ A, 0 < Q.wt x y → y ∈ ({z,w} : Finset V)) :
    rim Q.wt A = 2 ∧ flux Q.wt {z} A = 1 ∧ flux Q.wt {w} A = 1 := by
  have bound := p.boundary_slack sub sm no hit d exit
  rw [card_pair ne] at bound
  have low := p.exits (Subset.trans subset_union_left sub) sm hit no
  have eq := boundary_targets Q.wt d exit
  rw [p.legal.flux_symm A {z,w},show ({z,w} : Finset V) = {z} ∪ {w} by simp,
    left_flux Q.wt (by simp [ne])] at eq
  have atMost (v : V) (mem : v ∈ ({z,w} : Finset V)) : flux Q.wt {v} A ≤ 1 := by
    have inc : ({v} : Finset V) ⊆ {z,w} := singleton_subset_iff.mpr mem
    have sub' : A ∪ {v} ⊆ B := (union_subset_union Subset.rfl inc).trans sub
    have piece := rim_union p.legal (Disjoint.mono_right inc d)
    rw [p.legal.flux_symm A {v}] at piece
    obtain ⟨x,hx,h⟩ := hit
    have lo := p.exits sub' sm ⟨x,hx,mem_union_left _ h⟩ no
    have cap := rim_le_card p.degree {v}
    rw [card_singleton] at cap
    omega
  have := atMost z (by simp)
  have := atMost w (by simp)
  omega

end Play
end LargeTransversals

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## The pieces adjacent to the pegs of a block -/

open Plus Comparison Site
variable {s : Scale} {I V : Type} [DecidableEq I] {n : ℕ} (z : Board s I V n)

open scoped Classical
variable [Fintype I]

noncomputable def bankKeys (v : Block I s.k) : Finset z.Key := by
  classical
  exact univ.filter (fun u => Site.block u = v ∧ ∀ e a, u ≠ z.plain e a)

lemma mem_bankKeys {v : Block I s.k} {u : z.Key} :
    u ∈ z.bankKeys v ↔ Site.block u = v ∧ ∀ e a, u ≠ z.plain e a := by
  classical
  simp only [bankKeys,mem_filter,mem_univ,true_and]

variable [DecidableEq V]

noncomputable def visits (Q : Route V) (v : Block I s.k) : Finset z.Key :=
  (z.bankKeys v).filter fun u => (z.bin u ∩ Q.verts).Nonempty

lemma mem_visits {Q : Route V} {v : Block I s.k} {u : z.Key} :
    u ∈ z.visits Q v ↔ u ∈ z.bankKeys v ∧ (z.bin u ∩ Q.verts).Nonempty := mem_filter

lemma bin_bank {v : Block I s.k} {u : z.Key} (h : u ∈ z.bankKeys v) :
    z.bin u ⊆ z.bankAll v := by
  obtain ⟨eq,notPlain⟩ := z.mem_bankKeys.mp h
  exact fun x hx => z.in_bankAll.mpr ⟨u,eq,notPlain,hx⟩

lemma bank_join (v : Block I s.k) : (z.bankKeys v).biUnion z.bin = z.bankAll v := by
  ext x
  simp only [mem_biUnion,z.mem_bankKeys,z.in_bankAll,and_assoc]

omit [Fintype I] in
lemma bank_house [Fintype V] (v : Block I s.k) : z.bankAll v ⊆ z.house v :=
  fun _ hx => z.in_house.mpr (z.bankAll_owner hx)

omit [Fintype I] in
lemma bank_pegs (v : Block I s.k) : Disjoint (z.bankAll v) (z.pegs v) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  obtain ⟨_,_,_,h⟩ := z.in_bankAll.mp hx
  exact fun hy => Finset.disjoint_left.mp (z.pegs_bin _ _) hy h

omit [Fintype I] in
lemma bank_portals (v : Block I s.k) : Disjoint (z.bankAll v) (z.portals v) :=
  Finset.disjoint_left.mpr fun _ hx hy => z.portal_not_bank hy hx

omit [Fintype I] in
lemma ordinary_bank (v : Aux.V I) : z.bankAll (.inl v) = z.bank (.inl v) := by
  simp [bankAll,pad]

omit [DecidableEq V] in
lemma ord_keys (e : Aux.V I) :
    z.bankKeys (.inl e) = univ.image (z.strip (.inl e)) := by
  ext u
  rw [z.mem_bankKeys,mem_image]
  rcases u with ⟨v,a⟩ | (⟨b,j⟩|j)
  · exact iff_of_false (fun h => h.2 v a rfl) (by simp [strip])
  · simp [strip,Site.block,plain,eq_comm]
  · simp [Site.block,pad,strip]

omit [DecidableEq V] in
lemma ord_count (e : Aux.V I) : (z.bankKeys (.inl e)).card = 10*s.r+1 := by
  rw [z.ord_keys,card_image_of_injective _ (z.strip_inj _),card_univ,Fintype.card_fin]

end LargeTransversals.Board

end

section

namespace LargeTransversals
open Finset SimpleGraph
open scoped Sym2

/-! ## Recovering the original twenty-vertex graph inside a clean block -/

open Comparison Gadget Route Wire
variable {V : Type} [DecidableEq V] {s : Scale} {c : Cell s V} {G : SimpleGraph V}
  {Q : Route V} {b : Option (V × V)} {i o : Visit → ℕ}

namespace Cell
def filled (c : Cell s V) (Q : Route V) : Finset Edge :=
  univ.filter fun e => (c.box e ∩ Q.verts).Nonempty

def signal (c : Cell s V) (Q : Route V) (e : Edge) : ℕ :=
  if e ∈ c.filled Q then 1 else 0

lemma mem_filled (e : Edge) :
    e ∈ c.filled Q ↔ ∃ x ∈ Q.verts, x ∈ c.box e := by
  simp [filled,Finset.Nonempty,and_comm]

lemma seen_sub : c.region ∩ Q.verts ⊆ c.old ∪ c.parts (c.filled Q) := by
  intro x hit
  obtain ⟨reg,seen⟩ := mem_inter.mp hit
  rcases mem_union.mp reg with old | middle
  · exact mem_union_left _ old
  obtain ⟨e,_,mem⟩ := c.mem_parts.mp middle
  exact mem_union_right _ (c.box_parts ((mem_filled _).mpr ⟨x,seen,mem⟩) mem)

lemma signal_le (e : Edge) : c.signal Q e ≤ 1 := by
  unfold signal
  split <;> decide

lemma signal_sum (c : Cell s V) (Q : Route V) : ∑ e, c.signal Q e = (c.filled Q).card := by
  simp [signal]

lemma old_free_box (c : Cell s V) (e : Edge) : Disjoint c.old (c.box e) :=
  Disjoint.mono_right (c.box_parts (mem_univ _)) (c.body_free _)

end Cell

variable [Fintype V]

/-- The local input after the exceptional incidences have been ruled out.
The fields in the last two lines refer only to the boundary edges, not
to how Q traverses the interior of a replacement. -/
structure Intact (c : Cell s V) (G : SimpleGraph V) (Q : Route V)
    (b : Option (V × V)) (i o : Visit → ℕ) : Prop where
  play : Play G Q b
  beyond : c.region.card < Q.order
  noEnds : mouths b c.region = 0
  matchUsed : ∀ e, heavy e → e ∈ c.filled Q
  outlet : ∀ e, ∀ x ∈ c.box e, ∀ y ∉ c.box e, 0 < Q.wt x y →
    y = c.node (src e) ∨ y = c.node (dst e)
  port : ∀ u, flux Q.wt {c.node u} (c.parts univ)ᶜ = portsAt i o u
  marked : ∀ x ∈ c.box special, 0 < Q.wt (c.node (src special)) x → x = c.mark

namespace Intact
variable (h : Intact c G Q b i o)
include h

lemma use (e : Edge) (seen : e ∈ c.filled Q) :
    rim Q.wt (c.box e) = 2 ∧ flux Q.wt {c.node (src e)} (c.box e) = 1 ∧
    flux Q.wt {c.node (dst e)} (c.box e) = 1 := by
  have inner : ({c.node (src e),c.node (dst e)} : Finset V) ⊆ c.old := by
    simp [insert_subset_iff,c.node_old]
  apply h.play.two_outlets
    (union_subset (c.box_region e) (inner.trans subset_union_left))
    h.beyond h.noEnds ((Cell.mem_filled e).mp seen)
    (Disjoint.mono_right inner (c.old_free_box e).symm) (c.inj.ne (ends_ne e))
  intro x hx y hy pos
  simpa only [mem_insert,mem_singleton] using h.outlet e x hx y hy pos

lemma contact (u : Node) (e : Edge) :
    flux Q.wt {c.node u} (c.box e) =
      c.signal Q e * (atom (src e) u + atom (dst e) u) := by
  by_cases seen : e ∈ c.filled Q
  · have used := h.use _ seen
    rw [Cell.signal,ite_eq_left seen,one_mul]
    by_cases left : src e = u
    · subst u
      simpa [atom,(ends_ne e).symm] using used.2.1
    by_cases right : dst e = u
    · subst u
      simpa [atom,ends_ne e] using used.2.2
    rw [atom,atom,ite_eq_right left,ite_eq_right right,add_zero]
    apply flux_zero
    intro x hx y hy pos
    rw [mem_singleton.mp hx,h.play.legal.flip] at pos
    rcases h.outlet e y hy _ (c.external u e) pos with eq | eq
    · exact left (c.inj eq).symm
    exact right (c.inj eq).symm
  rw [Cell.signal,ite_eq_right seen,zero_mul]
  exact flux_zero (fun x _ y hy pos => seen ((Cell.mem_filled _).mpr
    ⟨y,h.play.degree.active (by rw [h.play.legal.flip]; exact pos),hy⟩))

lemma originals : c.old ⊆ Q.verts := by
  intro x hx
  obtain ⟨u,rfl⟩ := (c.mem_old x).mp hx
  obtain ⟨e,big,either⟩ := mate u
  have seen := h.use _ (h.matchUsed _ big)
  have one : flux Q.wt {c.node u} (c.box e) = 1 := by
    rcases either with rfl | rfl
    · exact seen.2.1
    exact seen.2.2
  by_contra miss
  have zero : flux Q.wt {c.node u} (c.box e) = 0 :=
    flux_zero (fun x hx _ _ pos => miss ((mem_singleton.mp hx) ▸ h.play.degree.active pos))
  omega

lemma token : c.token ∈ Q.links := by
  have one := (h.use _ (h.matchUsed _ heavy_special)).2.1
  by_contra bad
  have zero : flux Q.wt {c.node (src special)} (c.box special) = 0 := by
    apply flux_zero
    intro x hx y hy pos
    rw [mem_singleton.mp hx] at pos
    rw [h.marked _ hy pos] at pos
    exact bad (wt_pos.mp pos)
  omega

lemma degree (u : Node) : inside (c.signal Q) u + portsAt i o u = 2 := by
  have point := h.play.degree (c.node u)
  rw [ite_eq_left (h.originals (c.node_old _)),Play.tip_off h.noEnds (c.node_mem _),
    add_zero] at point
  have sum := sum_add_sum_compl (c.parts univ) (Q.wt (c.node u))
  have part : inside (c.signal Q) u = flux Q.wt {c.node u} (c.parts univ) := by
    rw [h.play.legal.flux_symm,Cell.parts,flux_pieces _ c.separate]
    exact sum_congr rfl (fun e _ => ((h.play.legal.flux_symm _ _).trans (h.contact u e)).symm)
  rw [part,← h.port u,singleton_flux,singleton_flux,sum]
  exact point

/-- An active subcollection cannot contain a cycle. -/
lemma forest (S : Finset Edge) (T : Finset Node) (ne : S.Nonempty)
    (used : S ⊆ c.filled Q) (ends : ∀ e ∈ S, src e ∈ T ∧ dst e ∈ T) :
    S.card < T.card := by
  have nod : T.image c.node ⊆ c.old := image_subset_image (subset_univ T)
  have overlap := Disjoint.mono_left nod (c.body_free S)
  have within : c.parts S ∪ T.image c.node ⊆ c.region :=
    union_subset (Subset.trans (c.parts_mono (subset_univ _)) subset_union_right)
      (nod.trans subset_union_left)
  obtain ⟨e,he⟩ := ne
  obtain ⟨x,xq,hx⟩ := (Cell.mem_filled _).mp (used he)
  have shape (e : Edge) (he : e ∈ S) (x : V) (hx : x ∈ c.box e)
      (y : V) (hy : y ∉ c.box e) (p : 0 < Q.wt x y) : y ∈ T.image c.node := by
    rcases h.outlet e x hx y hy p with rfl | rfl
    · exact mem_image_of_mem _ (ends e he).1
    exact mem_image_of_mem _ (ends e he).2
  have exits : ∀ x ∈ c.parts S, ∀ y ∉ c.parts S, 0 < Q.wt x y → y ∈ T.image c.node := by
    intro x mem y out p
    obtain ⟨e,he,hx⟩ := c.mem_parts.mp mem
    exact shape e he x hx y (fun t => out (c.box_parts he t)) p
  have count := h.play.boundary_slack within h.beyond h.noEnds
    ⟨x,xq,c.box_parts he hx⟩ overlap.symm exits
  rw [boundary_targets _ overlap.symm exits,Cell.parts,flux_pieces _ c.separate,
    card_image_of_injective _ c.inj] at count
  have total : ∑ i ∈ S, flux Q.wt (c.box i) (T.image c.node) = S.card * 2 := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun f hf => ?_
    rw [← boundary_targets _ (Disjoint.mono_left (c.box_parts hf) overlap.symm)
       (shape f hf)]
    exact (h.use _ (used hf)).1
  omega

end Intact
end LargeTransversals

end

section

namespace LargeTransversals.Board
open Finset SimpleGraph
open scoped Sym2

/-! ## Charging a loss only in a visited ordinary block -/

open Comparison Gadget Plus Site
open scoped Classical
noncomputable section

variable {s : Scale} {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]
    {n : ℕ} (z : Board s I V n) (Q : Route V) (e : Aux.V I)

/-- Both kinds of pieces on the ten matching edges, with the divided
edge counted piece by piece. -/
def matching : Finset z.Key := z.bankKeys (.inl e) ∪
  (univ.filter fun a : Ordinary => heavy a.val = true).image (z.plain e)

def missing : Finset z.Key :=
  (z.matching e).filter (fun u => ¬(z.bin u ∩ Q.verts).Nonempty)

def loss : ℕ :=
  if ((z.cell e).region ∩ Q.verts).Nonempty then (z.missing Q e).card else 0

lemma missing_iff {u : z.Key} : u ∈ z.missing Q e ↔
    u ∈ z.matching e ∧ ¬(z.bin u ∩ Q.verts).Nonempty := mem_filter

omit [DecidableEq V] in
lemma matching_iff {u : z.Key} : u ∈ z.matching e ↔
    (∃ j, z.strip (.inl e) j = u) ∨ (∃ a : Ordinary, heavy a.val ∧ z.plain e a = u) := by
  rw [matching,z.ord_keys]
  simp

lemma matching_inside {u : z.Key} (hu : u ∈ z.matching e) :
    z.bin u ⊆ (z.cell e).region := by
  intro x hx
  apply (z.mem_cell e x).mp
  rw [z.bin_owner hx]
  rcases (z.matching_iff e).mp hu with ⟨j,rfl⟩ | ⟨a,_,rfl⟩ <;> rfl

lemma difference : z.bankKeys (.inl e) \ z.visits Q (.inl e) ⊆ z.missing Q e := by
  intro u h
  obtain ⟨inside,out⟩ := mem_sdiff.mp h
  exact (z.missing_iff _ _).mpr
    ⟨mem_union_left _ inside,fun hit => out (z.mem_visits.mpr ⟨inside,hit⟩)⟩

lemma loss_empty (h : ((z.cell e).region ∩ Q.verts).card = 0) : z.loss Q e = 0 := by
  rw [loss,ite_eq_right (mt card_pos.mpr (by omega))]

lemma loss_hit (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) :
    z.loss Q e = (z.missing Q e).card := by
  obtain ⟨x,hx,h⟩ := hit
  exact ite_eq_left (show ((z.cell e).region ∩ Q.verts).Nonempty from
    ⟨x,mem_inter.mpr ⟨h,hx⟩⟩)

lemma coverage (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region) :
    10*s.r+1 ≤ (z.visits Q (.inl e)).card + z.loss Q e := by
  have c := card_le_card_sdiff_add_card (s:=z.bankKeys (.inl e)) (t:=z.visits Q (.inl e))
  rw [z.ord_count] at c
  rw [z.loss_hit _ _ hit]
  have := card_le_card (z.difference Q e)
  omega

lemma no_loss (hit : ∃ x ∈ Q.verts, x ∈ (z.cell e).region)
    (full : z.loss Q e = 0) :
    ∀ a, heavy a → a ∈ (z.cell e).filled Q := by
  have all {u} (hu : u ∈ z.matching e) : ∃ x ∈ Q.verts, x ∈ z.bin u := by
    by_contra! bad
    have none : ¬(z.bin u ∩ Q.verts).Nonempty := by
      rintro ⟨x,h⟩
      exact bad x (mem_inter.mp h).2 (mem_inter.mp h).1
    have pos := card_pos.mpr (show (z.missing Q e).Nonempty
      from ⟨u,(z.missing_iff _ _).mpr ⟨hu,none⟩⟩)
    rw [z.loss_hit _ _ hit] at full
    omega
  intro a ha
  rw [Cell.mem_filled,z.cell_box]
  by_cases test : a = special
  · subst a
    rw [z.room_special]
    obtain ⟨x,hx,mem⟩ := all ((z.matching_iff e).mpr (Or.inl ⟨0,rfl⟩))
    exact ⟨x,hx,mem_union_right _ (z.bank_mem.mpr ⟨0,mem⟩)⟩
  let k : Ordinary := ⟨a,test⟩
  rw [show z.room e a = z.bin (z.plain e k) from z.room_plain _ k]
  exact all ((z.matching_iff e).mpr (Or.inr ⟨k,ha,rfl⟩))

lemma mass : Nonempty (Mass s ((z.cell e).region ∩ Q.verts).card (z.loss Q e)) := by
  obtain ⟨j,_,least⟩ := exists_min_image univ z.d.special univ_nonempty
  refine ⟨z.d.special j,z.d.balanced j,?_⟩
  have leastOf (u) (hu : u ∈ z.missing Q e) : z.d.special j ≤ (z.bin u).card := by
    rw [z.bin_size]
    rcases (z.matching_iff e).mp ((z.missing_iff _ _).mp hu).1 with
      ⟨l,rfl⟩ | ⟨a,ha,rfl⟩
    · exact least l (mem_univ _)
    change z.d.special j ≤ sizeOfEdge s a.val
    rw [sizeOfEdge,ite_eq_left ha]
    have := single_le_sum (f:=z.d.special) (fun i _ => Nat.zero_le _) (mem_univ j)
    have := z.d.sum
    omega
  let A := (z.missing Q e).biUnion z.bin
  have weight : z.loss Q e * z.d.special j ≤ A.card := by
    have le : z.loss Q e ≤ (z.missing Q e).card := by unfold loss; split <;> omega
    apply (Nat.mul_le_mul_right _ le).trans
    unfold A
    rw [card_biUnion (fun _ _ _ _ ne => z.bins_disjoint ne),← smul_eq_mul,← sum_const]
    exact sum_le_sum leastOf
  have sub : A ⊆ (z.cell e).region \ Q.verts := by
    intro x hx
    obtain ⟨u,h,hu⟩ := mem_biUnion.mp hx
    obtain ⟨a,c⟩ := (z.missing_iff _ _).mp h
    exact mem_sdiff.mpr ⟨z.matching_inside e a hu,fun q => c ⟨x,mem_inter.mpr ⟨hu,q⟩⟩⟩
  have cost := weight.trans (card_le_card sub)
  have eq := card_sdiff_add_card_inter (z.cell e).region Q.verts
  rw [Cell.region_size] at eq
  omega

end
end LargeTransversals.Board

end

section

namespace LargeTransversals.Board.Works
open Finset SimpleGraph
open scoped Sym2

/-! ## Total incidence budget at the pegs

Every edge leaving a visited strip tile or a padding tile is charged
either to a peg or to one of the single contacts.
-/
open Plus Site Comparison
variable {s : Scale} {I V : Type} [Fintype I] [DecidableEq I]
    [DecidableEq V] [Fintype V] {n d h : ℕ} {z : Board s I V n}
    (w : z.Works d h) {bottom : SimpleGraph V} (base : z.Base bottom)
    {Q : Route V} {b : Option (V × V)} (p : Play (w.graph bottom) Q b)

include base p

omit [Fintype I] in
lemma portal_budget (v : Block I s.k) :
    flux Q.wt (z.portals v) (z.bankAll v) ≤ (z.portals v).card := by
  calc
    _ ≤ ∑ _ ∈ z.portals v, 1 := by
      apply sum_le_sum
      intro y hy
      by_cases existsEdge : ∃ x ∈ z.bankAll v, 0 < Q.wt y x
      · obtain ⟨x,hx,step⟩ := existsEdge
        rw [sum_eq_single x _ (fun bad => (bad hx).elim)]
        · exact Q.wt_le _ _
        intro a ha ne
        exact Nat.eq_zero_of_not_pos (fun h => ne (w.single_port base v _ hy _ ha _ hx
          (p.legal.2 _ _ h) (p.legal.2 _ _ step)))
      have zero : ∀ x ∈ z.bankAll v, Q.wt y x = 0 :=
        fun x hx => Nat.eq_zero_of_not_pos fun e => existsEdge ⟨x,hx,e⟩
      rw [sum_eq_zero zero]
      decide
    _ = _ := by simp

lemma charged (v : Block I s.k) (u : z.Key) (hu : u ∈ z.bankKeys v) :
    rim Q.wt (z.bin u) = flux Q.wt (z.bin u) (z.pegs v ∪ z.portals v) := by
  obtain ⟨rfl,kind⟩ := z.mem_bankKeys.mp hu
  have inBank := z.bin_bank hu
  apply boundary_targets
  · apply Finset.disjoint_union_right.mpr
    exact ⟨(z.pegs_bin _ _).symm,Disjoint.mono_left inBank (z.bank_portals _)⟩
  exact fun x hx y hy edge => w.bin_exit base _ kind _ hx _ hy (p.legal.2 _ _ edge)

theorem incidence (v : Block I s.k)
    (large : ∀ u ∈ z.bankKeys v, (z.bin u).card < Q.order) :
    2*(z.visits Q v).card + flux Q.wt (z.pegs v) (z.bankAll v)ᶜ ≤
      20*s.r + (z.portals v).card + mouths b (z.bankAll v) := by
  classical
  have small : ∀ u ∈ z.visits Q v, 2 ≤
      flux Q.wt (z.bin u) (z.pegs v ∪ z.portals v) + mouths b (z.bin u) := by
    intro u hv
    obtain ⟨key,x,mem⟩ := z.mem_visits.mp hv
    obtain ⟨hx,hit⟩ := mem_inter.mp mem
    rw [← w.charged base p v u key]
    exact p.exit_count Subset.rfl (large _ key) ⟨x,hit,hx⟩
  have cnt := sum_le_sum small
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,
    ← flux_pieces Q.wt (fun _ _ h => z.bins_disjoint h)] at cnt
  have sub : (z.visits Q v).biUnion z.bin ⊆ z.bankAll v := by
    rw [← z.bank_join v]
    exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)
  have mouth : ∑ u ∈ z.visits Q v, mouths b (z.bin u) ≤ mouths b (z.bankAll v) := by
    have h := mouths_mono b sub
    unfold mouths at h ⊢
    rw [sum_biUnion (fun _ _ _ _ ne => z.bins_disjoint ne)] at h
    exact h
  have total := flux_mono Q.wt sub (Subset.refl (z.pegs v ∪ z.portals v))
  have dis : Disjoint (z.pegs v) (z.portals v) :=
    Finset.disjoint_right.mpr fun _ hx => z.portal_not_peg hx
  rw [right_flux _ dis (z.bankAll v),p.legal.flux_symm (z.bankAll v) (z.pegs v),
    p.legal.flux_symm (z.bankAll v) (z.portals v)] at total
  have budget := p.degree.budget (z.pegs v)
  rw [z.peg_size] at budget
  have split : flux Q.wt (z.pegs v) (z.bankAll v) +
        flux Q.wt (z.pegs v) (z.bankAll v)ᶜ = flux Q.wt (z.pegs v) univ := by
    unfold flux
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_add_sum_compl _ _
  have portal := w.portal_budget base p v
  exact (Nat.add_le_add_right (cnt.trans (Nat.add_le_add total mouth)) _).trans (by omega)

end LargeTransversals.Board.Works

end
