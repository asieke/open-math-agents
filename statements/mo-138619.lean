import Mathlib

/-!
# Positive-frequency real-coefficient white noise

Source: https://mathoverflow.net/questions/138619
Credit: @asieke. Question by John Mangual. For background on Gaussian
power series see Hough, Krishnapur, Peres and Virág, Zeros of Gaussian
Analytic Functions and Determinantal Point Processes. For regularity of
two-sided torus noise see M. Veraar, Regularity of Gaussian white noise
on the d-dimensional torus.

With independent *real* coefficients this is the distributional boundary
of the real-coefficient Gaussian analytic function ∑ aₙ zⁿ. It is the
positive-frequency projection (including zero) of the series in the
question. The ordinary partial sums diverge at every point, simultaneously.
The projections of the complex boundary values onto the real axis have
the Gaussian laws below. Allowing arbitrary complex tests determines
the full joint law by taking real linear combinations, including those
of real and imaginary parts. This distinction matters for real rather
than circular complex coefficients.

Use normalized circle measure. The test b(k) is the Fourier coefficient
of a test function at -k, so the action is ∑ aₙ b(n), and the n-th
coefficient after multiplication by the test is ∑ b(k) a_{n+k}, with a
extended by zero on negative indices. Smooth tests have rapidly decreasing
coefficients. We prove the boundary assertion and an almost sure local
energy law simultaneously for all tests in a larger weighted Wiener
class, even when selected after viewing the sample. Mean squared Fourier
coefficients of the localized distribution recover the full squared
L² norm of the test. Thus every nonzero smooth cutoff retains positive
high-frequency energy, ruling out even local L¹ representations.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real

noncomputable section
namespace OMA.S_mo_138619

abbrev Test := ℤ → ℂ

def weight (j : ℤ) : ℝ := Real.sqrt (1 + Real.log (1 + (j.natAbs:ℝ)))

def Good (b : Test) : Prop := Summable (fun j => weight j * ‖b j‖)

def coeff (a : ℕ → ℝ) (j : ℤ) : ℝ := if 0 ≤ j then a j.toNat else 0

def powerSeries (a : ℕ → ℝ) (z : ℂ) := ∑' n, (a n : ℂ) * z^n

def circleTerm (a : ℕ → ℝ) (t : ℝ) (n : ℕ) :=
  (a n : ℂ) * Complex.exp (2 * π * Complex.I * n * t)

def action (a : ℕ → ℝ) (b : Test) : ℂ := ∑' n : ℕ, (a n : ℂ) * b n

def pairingAt (a : ℕ → ℝ) (b : Test) (r : ℝ) :=
  ∑' n : ℕ, (r:ℂ)^n * ((a n : ℂ) * b n)

def localized (a : ℕ → ℝ) (b : Test) (n : ℕ) :=
  ∑' j : ℤ, b j * (coeff a (n+j) : ℂ)

def Boundary (a : ℕ → ℝ) : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → Summable (fun n => (a n : ℂ) * z^n)) ∧
  DifferentiableOn ℂ (powerSeries a) (Metric.ball 0 1) ∧
  (∀ t : ℝ, ¬ ∃ z : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, circleTerm a t n)
    atTop (𝓝 z)) ∧
  (∀ b : Test, Good b →
    Summable (fun n : ℕ => (a n : ℂ) * b n) ∧
    Tendsto (pairingAt a b) (𝓝[<] 1) (𝓝 (action a b)) ∧
    (∀ n : ℕ, Summable (fun j : ℤ => b j * (coeff a (n+j) : ℂ))) ∧
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ‖localized a b n‖^2) / (N:ℝ))
      atTop (𝓝 (∑' j, ‖b j‖^2)))

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ), iIndepFun X μ → (∀ n, HasLaw (X n) (gaussianReal 0 1) μ) →
      (∀ᵐ ω ∂μ, Boundary (fun n => X n ω)) ∧
      ∀ b : Test, Good b →
        HasLaw (fun ω => (action (fun n => X n ω) b).re)
          (gaussianReal 0 (∑' n : ℕ, (b n).re ^ 2).toNNReal) μ := by
  sorry

end OMA.S_mo_138619
end
