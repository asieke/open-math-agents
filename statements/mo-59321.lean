import Mathlib

/-!
# A product of linear-system pivots for the cut-and-join sum

Source: https://mathoverflow.net/questions/59321
Background: the Schur bialternant formula. For related Pfaffian
representations of BKP sums, see Orlov, Shiota and Takasaki,
arXiv:1201.4518.
Credit: @asieke

Read the infinite product in the formal sense. We give the
identity at every largest-row cutoff, and coefficient stabilization.
The factors come from linear systems of order the size of the
alphabet. There is no sum over partitions in a factor. They need
not be binomials in individual symmetric monomials.

Use the alternant model. The theorem allows arbitrary columns b_r.
For the question let q=exp(t/2), take an even number n of variables
(one can always append a zero), and use columns

  b_r = q^((r−n)(r−n+1)) (x_1^r, ..., x_n^r).

Use the field of rational functions, then specialize formal
identities. The volume is the determinant in dimension n, extended
by zero at all other lengths. Its cut identity is ordinary Laplace
expansion with a dependent first row φ. Thus its stated laws hold
for this model. The initial determinant is a monomial in q times
the Vandermonde.

An increasing n-subset of [0,n+N) in reverse order is
r_i=λ_i+n−i for a unique partition with largest part ≤ N
(i starts at one). Divide the corresponding determinant by the
initial determinant. The bialternant formula gives the Schur
function. Subtracting the initial exponents gives exactly
κ_λ=∑ λ_i(λ_i−2i+1). Thus the choice to take or omit each column
in the definition of minors is precisely the desired Schur sum.

We mark each column r by z^max(r+1−n,0), so a partition receives
one z for each box on or above the diagonal. This regularizes
the linear systems and gives a formal product in z. The theorem
proves that every finite product has a unique polynomial
continuation in z, calculates its value at z=1 and proves
coefficient stabilization. In particular one may set z=1 after
cancellation at each cutoff. The resulting product converges
degree by degree in the symmetric functions because a partition
new at cutoff N has size at least N. Arbitrary alphabets are
recovered by the usual stable restriction of Schur functions.

In the terminal product, the factor for each new column x is
1+φ(x), where Kφ=s, s is the sum of the preceding columns, and
K is updated by x and s after each step. This also specifies an
algorithm using only quadratic storage in n.
-/

namespace OMA.S_mo_59321
open Polynomial Finset Filter
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Alternating deletion with the deleted entry evaluated by φ. -/
def cut (φ : V →ₗ[F] F) : List V → (List V → F) → F
  | [], _ => 0
  | x::l, f => φ x * f l - cut φ l (fun t => f (x::t))

structure Alternates (F : Type) {V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f : List V → F) : Prop where
  scale : ∀ a (c : F) x t, f (a ++ (c • x)::t) = c * f (a ++ x::t)
  plus : ∀ a x y t, f (a ++ (x+y)::t) = f (a ++ x::t) + f (a ++ y::t)
  swap : ∀ a x y t, f (a ++ x::y::t) = -f (a ++ y::x::t)
  repeatZero : ∀ a x t, f (a ++ x::x::t) = 0

structure Volume (F V : Type) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) where
  det : List V → F
  alt : Alternates F det
  vanish : ∀ l, l.length ≠ n → det l = 0
  laplace : ∀ (φ : V →ₗ[F] F) l, cut φ l det = 0

variable {n : ℕ} (D : Volume F V n) (b : ℕ → V)

def initial : F := D.det ((List.range n).map b)

/-- Sum of the ordered minors, with a fixed suffix and a marker
for the number of boxes on or above the diagonal. -/
def minors : ℕ → List V → F[X]
  | 0, t => C (D.det t)
  | j+1, t => minors j t + X^(j+1-n) * minors j (b j::t)

def schurSum (N : ℕ) : F := (minors D b (n+N) []).eval 1 / initial D b

def power (n r : ℕ) : ℤ := ((r:ℤ)-n)*(r-n+1 : ℤ)

def degreeSum (n : ℕ) (s : List ℕ) : ℤ := (s.map (power n)).sum

def ray (n : ℕ) (b : ℕ → V) (q : F) (r : ℕ) : V := q^(power n r) • b r

/-- Shifted partition coordinates. Lengths other than n automatically
contribute zero by the convention for alternating volume. -/
def weighted (q : F) (N : ℕ) : F :=
  ((List.range (n+N)).sublists.map fun s =>
    q^(degreeSum n s - degreeSum n (List.range n)) *
      (D.det (s.map b) / initial D b)).sum

def columns (n : ℕ) (b : ℕ → V) (z : F) (i : ℕ) := (z^(i+1-n)) • b i

def total (v : ℕ → V) (j : ℕ) := ∑ i ∈ range j, v i

def skew (v : ℕ → V) (φ : V →ₗ[F] F) : ℕ → V
  | 0 => 0
  | j+1 => skew v φ j + (φ (v j)) • total v j - (φ (total v j)) • v j

open scoped Classical in
def pivot (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V]
    (v : ℕ → V) (j : ℕ) : F :=
  if h : ∃! φ : V →ₗ[F] F, skew v φ j = total v j then
    1 + h.exists.choose (v j) else 0

def partialProduct (n : ℕ) (b : ℕ → V) (N : ℕ) (z : F) :=
  ∏ j ∈ range N, pivot F (columns n b z) (n+j)

def represents (n : ℕ) (b : ℕ → V) (N : ℕ) (p : F[X]) :=
  ∀ᶠ z in cofinite, p.eval z = partialProduct n b N z

theorem main : ∀ {F V : Type} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ}, Even n → ∀ (D : Volume F V n)
    (a : ℕ → V) (q : F), initial D a ≠ 0 → q ≠ 0 →
    let b := ray n a q
    (∀ r u : ℕ, power n (r+u) - power n r =
      (u:ℤ) * (u - 2*((n:ℤ)-r)+1)) ∧
    (∀ j, n ≤ j → ∀ᶠ z : F in cofinite,
      ∃! φ : V →ₗ[F] F, skew (columns n b z) φ j = total (columns n b z) j) ∧
    ∃ p : ℕ → F[X],
      (∀ N, represents n b N (p N) ∧
        (∀ r : F[X], represents n b N r → r = p N) ∧
        (p N).eval 1 = weighted D a q N) ∧
      ∀ k N M, k ≤ N → N ≤ M → (p M).coeff k = (p N).coeff k := by
  sorry

end
end OMA.S_mo_59321
