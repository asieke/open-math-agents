import Mathlib

/-!
# A criterion for the closure of balanced bounded mass transport

Source: https://mathoverflow.net/questions/201745
Question by James Propp (CC BY-SA). Credit: @asieke

We work on Euclidean space of arbitrary finite dimension with σ-finite Borel
measures. The answer uses three simultaneous packet decompositions, with no
unknown number of intermediate states. A common extra measure δ enables the
first decomposition. Each endpoint, scaled by the same positive integer, must
also be able to provide both endpoints and δ in a single decomposition.
Only small positive additions at the endpoints are needed for the closure.
-/

namespace OMA.S_mo_201745

open MeasureTheory Set
open scoped ENNReal

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mass (n : ℕ) := Measure (Point n)

variable {n : ℕ}

/-- A countable decomposition into pairs of finite measures, each pair in a
common ball of uniformly bounded radius with equal mass and first moment.
This is equality of centers of mass on nonzero packets. Zero pairs merely pad
the index set and are discarded. The empty decomposition represents zero. -/
def Balanced (μ ν : Mass n) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (a b : ι → Mass n) (R : ℝ), 0 < R ∧
    Measure.sum a = μ ∧ Measure.sum b = ν ∧
    ∀ i, IsFiniteMeasure (a i) ∧ IsFiniteMeasure (b i) ∧
      a i univ = b i univ ∧
      (∃ c : Point n, (∀ᵐ x ∂a i, dist x c ≤ R) ∧ (∀ᵐ x ∂b i, dist x c ≤ R)) ∧
      (∫ x, x ∂a i) = ∫ x, x ∂b i

/-- One step in the space of σ-finite measures. -/
def Step (μ ν : Mass n) : Prop := SigmaFinite μ ∧ SigmaFinite ν ∧ Balanced μ ν

/-- Total variation distance less than ε, using the total mass norm.
Equivalently the difference has a positive-minus-positive decomposition
of total mass less than ε. The correction equation also applies to measures
of infinite total mass, without subtracting infinities. -/
def TVNear (μ ν : Mass n) (ε : ℝ≥0∞) : Prop :=
  ∃ a b : Mass n, μ + a = ν + b ∧ a univ + b univ < ε

/-- Closure of the transitive closure in the product total variation topology. -/
def ClosedTransport (μ ν : Mass n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ x y : Mass n, TVNear μ x ε ∧ TVNear ν y ε ∧
    Relation.TransGen Step x y

/-- The three decomposition tests for the unperturbed endpoints. -/
def Certificate (μ ν : Mass n) : Prop :=
  ∃ (N : ℕ) (δ a b : Mass n), 0 < N ∧ SigmaFinite δ ∧ SigmaFinite a ∧ SigmaFinite b ∧
    Balanced (μ + δ) (ν + δ) ∧
    Balanced (N • μ) ((μ + ν + δ) + a) ∧
    Balanced (N • ν) ((μ + ν + δ) + b)

/-- A test for belonging to the closed relation using only positive additions. -/
def Test (μ ν : Mass n) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ a b : Mass n, a univ < ε ∧ b univ < ε ∧
    Certificate (μ + a) (ν + b)

/-- The criterion for every pair, and transitivity of the resulting relation. -/
theorem main : ∀ (n : ℕ) (μ ν : Mass n), SigmaFinite μ → SigmaFinite ν →
    (ClosedTransport μ ν ↔ Test μ ν) ∧
    ∀ ξ : Mass n, SigmaFinite ξ → ClosedTransport μ ν →
      ClosedTransport ν ξ → ClosedTransport μ ξ := by
  sorry

end OMA.S_mo_201745
