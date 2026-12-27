module
public import Six.Tree
public import Mathlib.Data.Nat.Choose.Bounds

/-! Parameters outside the alphabet limit. -/

@[expose] public section
namespace Six

/-- All dimensions of the forest and all numerical budgets which have to be fixed
before choosing the alphabet or any maps. -/
structure Outer (ε : ℝ) where
  H : ℕ
  R : ℕ
  h : ℕ
  a : ℕ
  s : ℕ
  k : ℕ
  d : ℕ
  D : ℕ
  B : ℕ
  c : ℕ
  R_eq : R = 5*H
  h_eq : h = 100^(R+1)
  a_eq : a = H*h
  s_eq : s = R*h
  d_eq : d = k^3
  D_eq : D = num d R
  B_eq : B = wt d R 0
  c_eq : c = d^2
  H_ge : 200 ≤ H
  h_pos : 0 < h
  a_pos : 0 < a
  d_ge : 100 ≤ d
  a_small : 4*a+1 < d
  s_small : s < d
  h_small : 4*h ≤ k
  k_big : 2000*(a+1)^2 ≤ k
  exponent : 3*(h:ℝ)+2 < ε*a/2
  hit_count : 4000*D^6*(D+1)*D^2 < k.choose h
  uniform_width : (D+1) * 2^s + 1 ≤ D^2 / 8
  c_le : c ≤ D
  c_small : 16*c ≤ d^5
  decoder : 12*(D+1)^3*(2^d+1) < 2^c

namespace Outer

variable {ε : ℝ} (p : Outer ε)

def μ : ℕ := p.D^4
def M : ℕ := 4000*p.D^6
def N (q : ℕ) : ℕ := q^p.μ

end Outer
end Six

