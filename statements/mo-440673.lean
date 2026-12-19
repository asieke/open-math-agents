import Mathlib

/-!
# A Gaussian integral with a linear denominator and its divergent summation

Source: https://mathoverflow.net/questions/440673
Question by Guoqing (CC BY-SA).
Credit: @asieke

Use the sign -c x² from the body of the question. We give a closed
form in a standard special function and answer the concluding question
about summing the Hermite series. Claude Leibovici's answer gives a
different series in powers of d. Here we instead translate the pole to
the origin, producing an upper incomplete Fox–Wright function. See e.g.
Pogány, Tudor and Valčić, Acta Polytechnica Hungarica 11(10), 2014,
https://acta.uni-obuda.hu/Pogany_Tudor_Valcic_56.pdf for this function.
We include the defining entire series and prove absolute convergence.

Real parameters are used. For a genuine pole and Gaussian decay take
c > 0 and a/b > 0 (a pole to the left of the integration ray).
The value formula allows either sign of b and either sign of d.
Also included are the elementary degenerations to a constant
denominator or an exponential tail (c = 0, d < 0).

For the proposed Laplace/Hermite calculation use a,b > 0, d < 0
so the separate moments exist. We interpret the terms by the post's
integral of a Hermite polynomial, since the last gamma quotient is
undefined at integer poles as written. The correct Hermite argument
is -by/(2√c). The printed -by/2 corresponds to replacing b by b√c.
BOTH series diverge. We give the exact factorial asymptotic and
a Borel sum for the corrected series. The explicit local Borel
transform is evaluated at (-d)x, so its Laplace integral is rescaled
by the same factor.
-/

namespace OMA.S_mo_440673
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

def integralValue (a b c d : ℝ) :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-c*x^2+d*x) / (a+b*x)

/-- Γ(n/2,q), including E₁(q) at n=0 for q>0. -/
def upperHalf (n : ℕ) (q : ℝ) :=
  ∫ t in Ioi q, Real.exp (-t) * (Real.sqrt t)^n / t

/-- Upper incomplete ₁Ψ₀ with parameter (0,1/2), cutoff q, argument z. -/
def psi (q z : ℝ) :=
  ∑' n : ℕ, upperHalf n q * z^n / n.factorial

/-- Complementary error function for the constant-denominator case. -/
def erfc (w : ℝ) := (2 / Real.sqrt Real.pi) * ∫ y in Ioi w, Real.exp (-y^2)

def hermite (n : ℕ) (z : ℝ) :=
  (n.factorial:ℝ) * ∑ k ∈ Finset.range (n/2+1),
    (-1:ℝ)^k / k.factorial * ((2*z)^(n-2*k) / (n-2*k).factorial)

/-- The n-th term after separately performing the x and y integrals. -/
def term (a b c d : ℝ) (n : ℕ) :=
  (Real.sqrt c)^n / (-d)^(n+1) *
    ∫ y in Ioi (0 : ℝ), hermite n (-b*y/(2*Real.sqrt c)) * Real.exp (-(a*y))

def printed (a b c d : ℝ) (n : ℕ) :=
  (Real.sqrt c)^n / (-d)^(n+1) *
    ∫ y in Ioi (0 : ℝ), hermite n (-b*y/2) * Real.exp (-(a*y))

def borel (a b c d x : ℝ) := Real.exp (-c*x^2) / (a+b*x) / (-d)

theorem main :
    (∀ q z, 0 < q → Summable fun n : ℕ => |upperHalf n q * z^n / n.factorial|) ∧
    (∀ a b c d : ℝ, 0 < a/b → 0 < c →
      IntegrableOn (fun x => Real.exp (-c*x^2+d*x) / (a+b*x)) (Ioi 0) ∧
      integralValue a b c d = Real.exp (-c*(a/b)^2 - d*(a/b)) / (2*b) *
        psi (c*(a/b)^2) ((2*c*(a/b)+d) / Real.sqrt c)) ∧
    (∀ a c d : ℝ, 0 < c → integralValue a 0 c d =
      Real.sqrt Real.pi / (2*a*Real.sqrt c) * Real.exp (d^2/(4*c)) *
        erfc (-d/(2*Real.sqrt c))) ∧
    (∀ a b d : ℝ, 0 < a/b → d < 0 →
      integralValue a b 0 d = Real.exp (-d*(a/b)) / b * upperHalf 0 (-d*(a/b))) ∧
    (∀ a d : ℝ, d < 0 → integralValue a 0 0 d = -1/(a*d)) ∧
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → d < 0 →
      (∀ x y : ℝ, HasSum (fun n : ℕ => (Real.sqrt c * x)^n / n.factorial *
        hermite n (-b*y/(2*Real.sqrt c))) (Real.exp (-c*x^2-b*x*y))) ∧
      Tendsto (fun n => term a b c d n * (a*(-d)) * (a*d/b)^n / n.factorial)
        atTop (𝓝 (Real.exp (-c*(a/b)^2))) ∧
      (¬ Summable (term a b c d)) ∧
      (printed a b c d = term a (b*Real.sqrt c) c d) ∧
      (¬ Summable (printed a b c d)) ∧
      (∀ x : ℝ, |b*x/a| < 1 →
        HasSum (fun n => term a b c d n * ((-d)*x)^n / n.factorial)
          (borel a b c d x)) ∧
      (∀ x : ℝ, 0 ≤ x → AnalyticAt ℝ (borel a b c d) x) ∧
      (∫ x in Ioi (0:ℝ), (-d) * Real.exp (d*x) * borel a b c d x) =
        integralValue a b c d := by
  sorry

end
end OMA.S_mo_440673
