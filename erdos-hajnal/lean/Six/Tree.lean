module
public import Six.Base
public import Mathlib.Data.Finset.Powerset
public import Six.PrismDefs

@[expose] public section
namespace Six
open Finset

abbrev Node (Ω : Type) := Finset Ω
abbrev Pattern (Ω : Type) := Finset (Finset Ω)
abbrev Decoder (Ω : Type) := ℕ → Node Ω → Pattern Ω → Pattern Ω

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]

def cover {Ω : Type} [DecidableEq Ω] (T : Pattern Ω) : Finset Ω := T.biUnion id

def num (d j : ℕ) := d ^ (20^j)
def wt (d R j : ℕ) := d ^ (20^R - 20^j)
def heightOf {Ω : Type} (h : ℕ) (P : Pattern Ω) := P.card / h

structure Tree (Ω : Type) [DecidableEq Ω] [Fintype Ω] (d R : ℕ) where
  layer : ℕ → Pattern Ω
  layers : ∀ j, j ≤ R → Layer (layer j) (num d j) (wt d R j)
  splits : ∀ j, j < R → Splits (layer j) (layer (j+1)) ((num d j)^19)

variable {d R : ℕ} (T : Tree Ω d R)
namespace Tree

def Legal (h : ℕ) (P : Pattern Ω) : Prop :=
  P ⊆ T.layer 0 ∧ 1 ≤ heightOf h P ∧ heightOf h P ≤ R ∧ P.card = heightOf h P * h

open scoped Classical in
noncomputable def labels (h : ℕ) : Finset (Pattern Ω) :=
  (T.layer 0).powerset.filter (T.Legal h)

def pos (h : ℕ) (P : Pattern Ω) : Pattern Ω :=
  insert univ (T.layer (heightOf h P))


def Reads (dec : Decoder Ω) (P : Pattern Ω) (j : ℕ) (Z : Finset Ω) : Prop :=
  ∀ l < j, ∀ v ∈ T.layer l, ¬v ⊆ Z →
    dec l v (kids (kids (T.layer (l+1)) v) Z) = P

structure Valid (h : ℕ) (dec : Decoder Ω) (P L : Pattern Ω) : Prop where
  legal : T.Legal h P
  nodes : L ⊆ T.layer (heightOf h P)
  rows : kids (T.layer 0) (cover L) = P
  reads : T.Reads dec P (heightOf h P) (cover L)

variable {α : Type} [DecidableEq α]
def agreeAt (j : ℕ) (x y : Ω → α) : Pattern Ω :=
  (T.layer j).filter fun i => ∀ u ∈ i, x u = y u

def rows (x y : Ω → α) := T.agreeAt 0 x y
def micro (h : ℕ) (x y : Ω → α) := T.agreeAt (heightOf h (T.rows x y)) x y

def tags {V : Type} (h : ℕ) (f : V → Ω → α) : PrismLabels Ω V where
  P x y := T.rows (f x) (f y)
  T x y := T.micro h (f x) (f y)
  fullMicro x y := cover (T.micro h (f x) (f y))

end Tree
end Six

