import Mathlib

/-!
# Minimax design for linear measurements of a vector in the unit ball

Source: https://mathoverflow.net/questions/299017
Question by Aryeh Kontorovich (CC BY-SA).
Credit: @asieke

We use the objective clarified in Edit 2. Each row of A belongs to
the Euclidean unit ball. The estimator sees Ax plus standard white
Gaussian noise. We give an exact variational solution, with a
countable formula for the value and an explicit estimator, for
arbitrary fixed input dimension n and observation dimension m.

* Compute the function score below by integrals, with no unknown
  estimator. Maximize it over probability measures on the unit ball.
  This gives value A. Minimize value A over the row designs.
* Both extrema are attained. Any minimizing design works, and only
  these designs work. At that design use estimate below for ANY
  maximizing prior. This is the posterior mean for a least favorable
  prior, a standard idea in statistical decision theory.
* The score is jointly continuous and the design value is continuous.
  Each optimization can also be done by taking bounds over a fixed
  countable dense sequence. This describes the optimizers by explicit
  scalar tests, without claiming a closed-form frame or a finite algorithm.
* Every rank-deficient design has value exactly one. Every injective
  design strictly improves on it. This gives the sharp transition at m=n.

A risk bound requires measurability and integrability for every input.
This covers all Borel estimators with finite worst-case risk. Those
with infinite risk cannot improve on the zero estimator.
-/

namespace OMA.S_mo_299017
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ball (n : ℕ) := Metric.closedBall (0 : E n) 1
abbrev Design (n m : ℕ) := Fin m → Ball n
abbrev Prior (n : ℕ) := ProbabilityMeasure (Ball n)

variable {n m : ℕ}

def applyRows (A : Design n m) (x : E n) : E m :=
  WithLp.toLp 2 (fun i => ⟪(A i).val, x⟫)

def density (A : Design n m) (x : Ball n) (y : E m) : ℝ :=
  Real.exp (-(1/2 : ℝ) * ‖y - applyRows A x‖^2) /
    (Real.pi / (1/2)) ^ ((m : ℝ) / 2)

def loss (A : Design n m) (f : E m → E n) (x : Ball n) (y : E m) : ℝ :=
  density A x y * ‖x.val - f y‖^2

def bounds (A : Design n m) (f : E m → E n) (r : ℝ) : Prop :=
  Measurable f ∧ ∀ x : Ball n,
    Integrable (loss A f x) ∧ (∫ y, loss A f x y) ≤ r

def evidence (A : Design n m) (P : Prior n) (y : E m) : ℝ :=
  ∫ x, density A x y ∂(P : Measure (Ball n))

def estimate (A : Design n m) (P : Prior n) (y : E m) : E n :=
  (evidence A P y)⁻¹ •
    (∫ x, density A x y • x.val ∂(P : Measure (Ball n)))

def score (A : Design n m) (P : Prior n) : ℝ :=
  ∫ x, (∫ y, loss A (estimate A P) x y) ∂(P : Measure (Ball n))

def value (A : Design n m) : ℝ := ⨆ P, score A P

def optimum (n m : ℕ) : ℝ := ⨅ A : Design n m, value A

theorem main :
    ∀ (n m : ℕ),
      Continuous (fun z : Design n m × Prior n => score z.1 z.2) ∧
      Continuous (value (n := n) (m := m)) ∧
      (∀ A : Design n m,
        (∃ P, score A P = value A) ∧
        (∀ P, score A P = value A →
          Continuous (estimate A P) ∧ bounds A (estimate A P) (value A)) ∧
        (∀ r, (∃ f, bounds A f r) ↔ value A ≤ r) ∧
        value A ≤ 1 ∧
        (value A < 1 ↔ Function.Injective (applyRows A))) ∧
      (∃ A : Design n m, value A = optimum n m) ∧
      (∀ A : Design n m,
        (∃ f, bounds A f (optimum n m)) ↔ value A = optimum n m) ∧
      (∃ (D : ℕ → Design n m) (R : ℕ → Prior n), DenseRange D ∧ DenseRange R) ∧
      (∀ (D : ℕ → Design n m) (R : ℕ → Prior n), DenseRange D → DenseRange R →
        (∀ A : Design n m, value A = ⨆ j, score A (R j)) ∧
        optimum n m = ⨅ i, ⨆ j, score (D i) (R j)) ∧
      (m < n → optimum n m = 1 ∧
        ∀ A : Design n m, bounds A (fun _ => 0) (optimum n m)) ∧
      (n ≤ m → optimum n m < 1) := by
  sorry

end
end OMA.S_mo_299017
