import Mathlib

/-!
# Singly exponential algebraic descriptions for circle packing

Source https://mathoverflow.net/questions/200744 by user5810.
We give explicit degree and coefficient bounds for the optimum.
These are the quantities singled out by the author in the comments.
Compare the general bounds of Jeronimo, Perrucci and Tsigaridas
(arXiv:1112.0544) and the quantifier elimination approach in the question.

Coordinates are indexed by a circle and a Boolean axis. Index none
stores the side of the axis-parallel square with lower left corner at
the origin. Touching is permitted. The integer polynomial has degree
at most N = (3d+1 choose 2d+1), d = 2n+1. Its coefficients require
O(N n) bits each. In particular, even with a dense coefficient vector
this is 2^O(n) bits. We also include an explicit
rational isolating interval. Its denominator has O(N³ n) bits.
The proof uses the eigenvalues of a difference of two commuting
copies of a scaled companion matrix. It permits repeated roots.
-/

namespace OMA.S_mo_200744

open Polynomial
noncomputable section

abbrev Coord (n : ℕ) := Option (Fin n × Bool)

def Fits {n : ℕ} (x : Coord n → ℝ) : Prop :=
  (∀ i, 1 ≤ x (some i) ∧ x (some i) + 1 ≤ x none) ∧
  ∀ i j : Fin n, i ≠ j →
    4 ≤ (x (some (i,false))-x (some (j,false)))^2 +
        (x (some (i,true))-x (some (j,true)))^2

def size (n : ℕ) : ℕ := 2*n+1
def degreeBound (n : ℕ) : ℕ := (3*size n+1).choose (2*size n+1)
def entryBound (n : ℕ) : ℕ := 1+128*(n*n+4*n)*(size n+1)^3
def heightBound (n : ℕ) : ℕ :=
  (degreeBound n).factorial * 4^degreeBound n * entryBound n ^ degreeBound n

def denominator (d H : ℕ) : ℕ :=
  4*(d*d*((d*d).factorial * 4^(d*d) * (2*H)^(d*d)) + 1)

/-- The interval [(m−1)/q, (m+1)/q] has x strictly inside
and contains no other real root. -/
def Bracket (n H : ℕ) (p : ℤ[X]) (x : ℝ) : Prop :=
  let q := denominator p.natDegree H
  ∃ m : ℕ, m ≤ q*(2*n) ∧ |(q:ℝ)*x-m| < 1 ∧
    ∀ y : ℝ, aeval y p = 0 → |(q:ℝ)*y-m| ≤ 1 → y = x

theorem main :
    ∀ n : ℕ, 0 < n → ∃ x : Coord n → ℝ,
      Fits x ∧ (∀ y : Coord n → ℝ, Fits y → x none ≤ y none) ∧
      ∃ p : ℤ[X], p ≠ 0 ∧ aeval (x none) p = 0 ∧
        p.natDegree ≤ degreeBound n ∧
        (∀ i : ℕ, |p.coeff i| ≤ (heightBound n : ℤ)) ∧
        Bracket n (heightBound n) p (x none) := by
  sorry

end
end OMA.S_mo_200744
