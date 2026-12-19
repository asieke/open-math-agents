import Mathlib

/-!
# Integration on high dimensional sphere

Source: https://mathoverflow.net/questions/102857
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

The question asks how to evaluate the surface integral
$$\int_{\|U\| = 1} \sqrt{U^T M U}\, dU$$
over the unit sphere $S^{n-1} \subset \mathbb{R}^n$, where $M$ is a positive semidefinite
$n \times n$ matrix, without spherical coordinates.

Answer formalized here: the integral reduces to a one-dimensional integral,
$$\int_{S^{n-1}} \sqrt{u^T M u}\, d\sigma(u)
  = \frac{\pi^{(n-1)/2}}{\Gamma\left(\frac{n+1}{2}\right)}
    \int_0^\infty t^{-3/2} \left(1 - \det(I + tM)^{-1/2}\right) dt,$$
and the integral on the right converges (absolutely). Here
$\det(I + tM) = \prod_i (1 + t\lambda_i)$ for the eigenvalues $\lambda_i \ge 0$ of $M$.
No elementary closed form exists in general: for $n = 2$ the integral is the perimeter of the
ellipse with semi-axes $\sqrt{\lambda_1}, \sqrt{\lambda_2}$, an elliptic integral.

* The surface measure $\sigma$ on the unit sphere is Mathlib's `Measure.toSphere` of Lebesgue
  measure on `EuclideanSpace ℝ (Fin n)`: $\sigma(A) = n \cdot \mathrm{vol}\{r a : 0 < r < 1, a \in A\}$.
  This is the usual surface (area) measure; its total mass is $2\pi^{n/2}/\Gamma(n/2)$.
* $u^T M u$ is `dotProduct u (M.mulVec u)` and positive semidefinite is Mathlib's
  `Matrix.PosSemidef` (symmetric with $x^T M x \ge 0$ for all $x$).
* The statement is for every `n : ℕ` (for `n = 0` both sides are `0`).
-/

namespace OMA.S_mo_102857

open MeasureTheory

/-- The quadratic form `uᵀ M u` of a real `n × n` matrix `M` at a point `u` of `ℝⁿ`. -/
noncomputable def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct (WithLp.ofLp u) (M.mulVec (WithLp.ofLp u))

/-- The surface measure on the unit sphere `S^{n-1}` of `ℝⁿ`. -/
noncomputable def sphereMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- The asker's integral `∫_{‖u‖ = 1} √(uᵀ M u) dσ(u)`. -/
noncomputable def sphereIntegral (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ u, Real.sqrt (quadForm M u.1) ∂(sphereMeasure n)

/-- The one-dimensional integrand `t ↦ t^{-3/2} (1 - det(I + tM)^{-1/2})` on `(0, ∞)`. -/
noncomputable def radialIntegrand {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  t ^ (-(3 : ℝ) / 2) * (1 - (1 + t • M).det ^ (-(1 : ℝ) / 2))

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef →
    IntegrableOn (radialIntegrand M) (Set.Ioi 0) ∧
    sphereIntegral n M =
      Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) *
        ∫ t in Set.Ioi (0 : ℝ), radialIntegrand M t := by
  sorry

end OMA.S_mo_102857
