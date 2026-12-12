import Mathlib

/-!
# A test on the link for Euclidean extension of a metric cone

Source: https://mathoverflow.net/questions/499780 by Alkali Zeng
Credit: @asieke

The question asks for the meaning of extension at a singular point and
about the cosine pairing used in Alexandrov geometry, as mentioned in the
comments. A metric cone carries no distinguished linear structure a priori.
We answer the ordinary Riemannian interpretation, including a first-order
criterion which makes sense without a smooth structure. The tests work for
any nonempty metric link of diameter at most π, in particular length links.

Use pairs (x,a), a ≥ 0, with all zero radii identified. The squared distance
in the question is D below. Rescaling a ball about the vertex by 1/r amounts
exactly to dividing the radii by r. Thus a smooth Riemannian extension in
dimension n would give a Euclidean tangent there, with the unit link compact.
Even arbitrary approximations on its unit shell, preserving the distances to
the vertex and the chordal distances to vanishing error and becoming dense
on the target sphere, suffice under compactness. A smooth chart orthonormal
at the vertex gives such approximations by rescaling. Conversely the exact
onto isometry constructed below transports the Euclidean smooth structure
and flat metric to the whole cone. For Riemannian links this agrees off the
vertex with the given warped product by the smooth isometry theorem.

The intrinsic test uses n orthogonal landmarks with antipodes, an identity
for distances to them, and the availability of interpolating points only
between perpendicular directions. The reconstruction uses successive
quarter circles. On a compact length link the interpolation is automatic.

For every link polarization forces the proposed pairing. A genuine
positive-definite ambient inner product representation is not automatic.
The last assertion applies e.g. to three leaves of a metric tripod with
arms of length π/2. It rules out even an embedding in a Hilbert space,
regardless of dimension or surjectivity.

Background: I. J. Schoenberg, Metric Spaces and Positive Definite
Functions (1938), on Hilbert embedding, and the round case in Petersen,
Riemannian Geometry, 3rd edition, §1.4.4 as cited in the question.
-/

namespace OMA.S_mo_499780

open Real Set
open scoped RealInnerProductSpace

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {X : Type} [MetricSpace X]

noncomputable def K (x y : X) := cos (dist x y)

noncomputable def D (x y : X) (a b : ℝ) := a^2 + b^2 - 2*a*b*K x y

def Euclidean (X : Type) [MetricSpace X] (n : ℕ) :=
  ∃ F : X → ℝ → V n,
    (∀ x, F x 0 = 0) ∧
    (∀ x y a b, 0 ≤ a → 0 ≤ b → ‖F x a - F y b‖^2 = D x y a b) ∧
    ∀ v, ∃ x a, 0 ≤ a ∧ F x a = v

def Approx (X : Type) [MetricSpace X] (n : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ f : X → V n,
    (∀ x, |‖f x‖^2 - 1| ≤ ε) ∧
    (∀ x y, |‖f x - f y‖^2 - D x y 1 1| ≤ ε) ∧
    (∀ v : V n, ‖v‖ = 1 → ∃ x, ‖f x - v‖ ≤ ε)

def Intrinsic (X : Type) [MetricSpace X] (n : ℕ) :=
  (∃ p : Fin n → X,
    (∀ i j, i ≠ j → dist (p i) (p j) = π/2) ∧
    (∀ i, ∃ q, dist (p i) q = π) ∧
    ∀ x y : X, K x y = ∑ i, K x (p i) * K y (p i)) ∧
  ∀ x y : X, dist x y = π/2 → ∀ t ∈ Icc (0:ℝ) (π/2),
    ∃ z : X, dist x z = t ∧ dist y z = π/2-t

theorem main :
    ∀ (X : Type) [MetricSpace X] [Nonempty X] (n : ℕ), (∀ x y : X, dist x y ≤ π) →
    (∀ x y : X, ∀ a b : ℝ, (a^2 + b^2 - D x y a b)/2 = a*b*cos (dist x y)) ∧
    (Euclidean X n ↔ Intrinsic X n) ∧
    (Euclidean X n ↔ CompactSpace X ∧ Approx X n) ∧
    (∀ x y z : X, K x y + K y z + K z x < -(3/2 : ℝ) →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H],
        ¬ ∃ f : X → H, ∀ p q, ⟪f p,f q⟫ = K p q) := by
  sorry

end OMA.S_mo_499780
