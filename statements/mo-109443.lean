import Mathlib

/-!
# A Gaussian series for the fractional Schrödinger kernel

Source: https://mathoverflow.net/questions/109443
Credit: @asieke. Question by user23078. See also A. Miyachi, On some
singular Fourier multipliers, for the asymptotics discussed on the page.
We use the Bernstein polynomial approximation method and the Gaussian
Fourier integral.

We take the exponent 2α as in the opening line and both examples.
This also covers an exponent α by substituting α/2. Mathlib uses the
Fourier phase exp(-2πi⟪x,ξ⟫). The action of the transformed distribution
is written directly on Schwartz test functions, without conjugation.

At integer scale R > 0 the formula has R³+1 Gaussian terms. Their
coefficients are given by one explicit polynomial. The formula applies
even at the wave exponent and at time zero. Its error on every test
function is bounded by an explicit constant times R^(-min(α,1)).
Taking dyadic differences gives an absolutely convergent series
on each test function, with no oscillatory integral in the kernels.
-/

open MeasureTheory Filter Topology Polynomial
open scoped FourierTransform SchwartzMap Real
noncomputable section
namespace OMA.S_mo_109443

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def phase (α t x : ℝ) : ℂ := Complex.exp (Complex.I * ((t * x ^ α : ℝ) : ℂ))

def dataPoly (α t : ℝ) (R : ℕ) : ℂ[X] :=
  ∑ k : Fin (R^3+1),
    C (phase α t (R * (1 - ((k.val : ℝ) / ((R^3 : ℕ) : ℝ)))) *
      ((R^3).choose k.val : ℂ)) * X^k.val * (1-X)^(R^3-k.val)

def gaussian {d : ℕ} (b : ℝ) (x : E d) : ℂ :=
  ((π:ℂ) / (b:ℂ)) ^ ((d:ℂ) / 2) *
    Complex.exp (-(π:ℂ)^2 * (‖x‖:ℂ)^2 / (b:ℂ))

def kernel {d : ℕ} (α t : ℝ) (R : ℕ) (x : E d) : ℂ :=
  ∑ j ∈ Finset.range (R^3+1),
    (dataPoly α t R).coeff j * gaussian (((j:ℝ)+1)/R) x

def sample {d : ℕ} (α t : ℝ) (R : ℕ) (f : 𝓢(E d, ℂ)) : ℂ :=
  ∫ x, kernel α t R x * f x

def target {d : ℕ} (α t : ℝ) (f : 𝓢(E d, ℂ)) : ℂ :=
  ∫ ξ, phase α t (‖ξ‖^2) * (𝓕 f) ξ

def errorConstant {d : ℕ} (α t : ℝ) (f : 𝓢(E d, ℂ)) : ℝ :=
  (3 + |t| * (1+2*α)) *
    ∫ ξ, (1+‖ξ‖^2)^(⌈α⌉₊ + 1) * ‖(𝓕 f) ξ‖

def block {d : ℕ} (α t : ℝ) (f : 𝓢(E d, ℂ)) (j : ℕ) :=
  sample α t (2^(j+1)) f - sample α t (2^j) f

theorem main : ∀ (d : ℕ) (α t : ℝ), 0 < α → ∀ f : 𝓢(E d, ℂ),
    (∀ R : ℕ, 0 < R →
      Integrable (fun x => kernel α t R x * f x) volume ∧
      ‖sample α t R f - target α t f‖ ≤ errorConstant α t f / (R:ℝ) ^ min α 1) ∧
    Tendsto (fun R : ℕ => sample α t R f) atTop (𝓝 (target α t f)) ∧
    Summable (fun j => ‖block α t f j‖) ∧
    sample α t 1 f + ∑' j, block α t f j = target α t f := by
  sorry

end OMA.S_mo_109443
end
