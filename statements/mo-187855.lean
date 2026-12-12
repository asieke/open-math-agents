import Mathlib

/-!
# A closed form for the coupled equations with hypergeometric coefficients

Source https://mathoverflow.net/questions/187855 by Eckhard, Question 1.
See also E. Schlemm, arXiv:1506.06238, on the five-species Bak–Sneppen model.

We use only two Gauss hypergeometric functions and first derivatives.
In the notation below, series 1 0 and series 0 1 are respectively
₂F₁((1+i√2)/3, (1−i√2)/3, 2/3, −x³/2) and
x ₂F₁((2+i√2)/3, (2−i√2)/3, 4/3, −x³/2).
We define them directly by their real coefficient ratios. The three
residue classes in the recurrence are independent, the third being zero.
The series with coefficients dcoef give first derivatives.

F is the prescribed function. V solves the same scalar equation with
data (1/2,−1/2) at 1. Form A = p(F−xF') and B = p(V−xV').
The answer is H = xB/(5A), G = (FB−x)/(5A).

The theorem includes convergence, a uniform denominator bound, existence
and uniqueness. Derivatives at the endpoints are one-sided. No assertion
is made about the literature question (Question 2).
-/

namespace OMA.S_mo_187855

open Set
noncomputable section

abbrev I : Set ℝ := Icc 0 1

def p (x : ℝ) : ℝ := (2+x^3)/3

def coef (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => 0
  | n+3 => -(((n:ℝ)+1)^2+2)/(2*(n+3)*(n+2)) * coef a b n

def dcoef (c : ℕ → ℝ) (n : ℕ) : ℝ := (n+1:ℝ)*c (n+1)

def powerSeries (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n : ℕ, c n * x^n

def series (a b : ℝ) := powerSeries (coef a b)
def seriesD (a b : ℝ) := powerSeries (dcoef (coef a b))

def combination (a b : ℝ) (x : ℝ) : ℝ := a * series 1 0 x + b * series 0 1 x
def combinationD (a b : ℝ) (x : ℝ) : ℝ := a * seriesD 1 0 x + b * seriesD 0 1 x

def aF : ℝ := (3/2) * seriesD 0 1 1
def bF : ℝ := -(3/2) * seriesD 1 0 1
def aV : ℝ := (3/4) * (seriesD 0 1 1 + series 0 1 1)
def bV : ℝ := -(3/4) * (seriesD 1 0 1 + series 1 0 1)

def F := combination aF bF
def F₁ := combinationD aF bF
def V := combination aV bV
def V₁ := combinationD aV bV
def A (x : ℝ) := p x * (F x - x * F₁ x)
def B (x : ℝ) := p x * (V x - x * V₁ x)
def R (x : ℝ) := B x / A x
def G (x : ℝ) := (F x * R x - x / A x)/5
def H (x : ℝ) := x * R x / 5

def Twice (f f₁ f₂ : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt f (f₁ x) I x ∧ HasDerivWithinAt f₁ (f₂ x) I x

def Scalar (f f₁ f₂ : ℝ → ℝ) : Prop :=
  Twice f f₁ f₂ ∧ ∀ x ∈ I, x*f x + x^2*f₁ x + p x*f₂ x = 0

def Solves (f g h : ℝ → ℝ) : Prop :=
  ∃ f₁ f₂ g₁ g₂ h₁ h₂ : ℝ → ℝ,
    Scalar f f₁ f₂ ∧ Twice g g₁ g₂ ∧ Twice h h₁ h₂ ∧
    f 1 = 1 ∧ f₁ 1 = 0 ∧ g 1 = 0 ∧ g₁ 1 = 0 ∧ h 1 = 1/5 ∧ h₁ 1 = 0 ∧
    ∀ x ∈ I, x*g₂ x = f₂ x*h x - f x*h₂ x ∧
      4*x*g x + x^2*g₁ x + p x*g₂ x = 3*x*f x*h₁ x - p x*f₁ x*h₂ x

theorem main :
    (∀ (a b : ℝ) (x : ℝ), x ∈ I →
      Summable (fun n : ℕ => coef a b n * x^n) ∧
      Summable (fun n : ℕ => dcoef (coef a b) n * x^n) ∧
      HasDerivAt (series a b) (seriesD a b x) x) ∧
    (∀ x ∈ I, 1/3 ≤ A x) ∧
    Solves F G H ∧
    ∀ f g h, Solves f g h → EqOn f F I ∧ EqOn g G I ∧ EqOn h H I := by
  sorry

end
end OMA.S_mo_187855
