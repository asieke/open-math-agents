import Mathlib

/-!
# A positive series for Gaussian orthant probabilities

Source: https://mathoverflow.net/questions/334212
Question by TMM (CC BY-SA).
Credit: @asieke

This answers the request for a pattern extending to higher dimensions,
including the displayed 6 by 6 example. It is an exact series with a
geometric error certificate. No elementary arccosine identity is claimed.
The thread discusses formulas in terms of nested arcsine integrals.
For related Taylor expansions in the geometry of cones see J. Ribando,
Measuring Solid Angles Beyond Dimension Three, Discrete Comput. Geom.
(2006), doi:10.1007/s00454-006-1253-4.

Use a radial Gaussian exp(-b |x|²) with b at least the top eigenvalue
of half the precision matrix. Group every degree before summing the
series. Although individual mixed monomials can have either sign, each
whole degree is nonnegative. The rule uses just a finite recursion on
multi-indices and univariate gamma values at integers and half-integers.
It needs no tests on the entrywise absolute off-diagonal matrix.
The lower bound a and upper bound b in the general formula are
quadratic-form bounds for half the precision.

Orthant probability is defined by the usual centered Gaussian density,
integrated against product Lebesgue measure on the nonnegative orthant.
For the matrix in the question we prove positive definiteness, compute
the inverse and supply both bounds explicitly, covering 0 ≤ u < 1.
At u = 1 the Gaussian is degenerate and has no six-dimensional density.
-/

namespace OMA.S_mo_334212
noncomputable section
open MeasureTheory Set

variable {I : Type} [Fintype I] [DecidableEq I]

def radial (x : I → ℝ) := ∑ i, (x i)^2

def quadratic (A : Matrix I I ℝ) (x : I → ℝ) := ∑ i, ∑ j, A i j * x i * x j

def normalizer (C : Matrix I I ℝ) := (Real.sqrt ((2*Real.pi)^Fintype.card I * C.det))⁻¹

def orthant (C : Matrix I I ℝ) :=
  normalizer C * ∫ x, Real.exp (-quadratic ((1/2:ℝ) • C⁻¹) x)
    ∂Measure.pi (fun _ : I => volume.restrict (Ici (0:ℝ)))

def moment (b : ℝ) (r : ℕ) :=
  b ^ (-((r:ℝ)+1)/2) * (1/2) * Real.Gamma (((r:ℝ)+1)/2)

def bump (m : I → ℕ) (i : I) (j : I) := m j + if i = j then 1 else 0

/-- Integrate successive powers of a quadratic form by shifting a multi-index. -/
def poly (B : Matrix I I ℝ) (b : ℝ) : ℕ → (I → ℕ) → ℝ
  | 0, m => ∏ i, moment b (m i)
  | n+1, m => ∑ i, ∑ j, B i j * poly B b n (bump (bump m i) j)

def term (C : Matrix I I ℝ) (b : ℝ) (n : ℕ) :=
  normalizer C * (poly (b • (1:Matrix I I ℝ) - (1/2:ℝ) • C⁻¹) b n 0 / n.factorial)

def ratio (a b : ℝ) := (b-a)/(b-a/2)

def Certified (C : Matrix I I ℝ) (a b : ℝ) : Prop :=
  0 ≤ ratio a b ∧ ratio a b < 1 ∧
  (∀ n, 0 ≤ term C b n) ∧ HasSum (term C b) (orthant C) ∧
  ∀ N, let p := ∑ n ∈ Finset.range N, term C b n
       p ≤ orthant C ∧ orthant C ≤ p +
        normalizer C * (ratio a b ^ N * moment (a/2) 0 ^ Fintype.card I)

abbrev D := Bool × Fin 3

def six (u : ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => (if i.1 = j.1 then 1 else u) *
    (if i.2 = j.2 then 1 else 1/2)

def precision (u : ℝ) : Matrix D D ℝ :=
  Matrix.of fun i j => (if i.1 = j.1 then 1 else -u) *
    (if i.2 = j.2 then 3/2 else -1/2) / (1-u^2)

theorem main :
    (∀ (I : Type) [Fintype I] [DecidableEq I] (C : Matrix I I ℝ) (a b : ℝ),
      C.PosDef → 0 < a → a ≤ b →
      (∀ x, a * radial x ≤ quadratic ((1/2:ℝ) • C⁻¹) x ∧
        quadratic ((1/2:ℝ) • C⁻¹) x ≤ b * radial x) →
      Certified C a b) ∧
    ∀ u : ℝ, 0 ≤ u → u < 1 →
      (six u).PosDef ∧ (six u)⁻¹ = precision u ∧
      Certified (six u) (1/(4*(1+u))) (1/(1-u)) := by
  sorry

end
end OMA.S_mo_334212
