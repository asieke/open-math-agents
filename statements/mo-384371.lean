import Mathlib

/-!
# An entropy maximizer on the hyperbolic plane with log-cosh dispersion

Source: https://mathoverflow.net/questions/384371
Question by popstack (CC BY-SA).
Credit: @asieke

We choose as mean the point minimizing expected log(cosh distance),
and as variance v the minimum itself. The loss is quadratic near zero
and grows linearly at infinity. The log-cosh center has precedents,
e.g. Ivan Izmestiev, "Fitting centroids by a projective transformation".
We solve the corresponding maximum entropy problem explicitly.

Use polar coordinates in curvature −1 about the prescribed mean, which
can be any point. Write t = log(cosh r) with r the hyperbolic radius.
An angle is θ in (0,π) on one of two opposite semicircles, indexed
by a bit. The omitted rays and pole have area zero. The coordinate
measure μ is dt times angle measure. Hyperbolic area in these coordinates
is sinh(r) dr dθ = exp(t) dμ. Thus a coordinate density f represents
area density f exp(−t) and contributes f(t − log f) to the differential
entropy relative to area. As usual 0 log 0 = 0.

For comparison with another center, b ≥ 1 is the cosh of its distance
from the prescribed mean and φ is its direction. The formula inside
the logarithm in loss is the hyperbolic cosine law in these coordinates.
In particular b=1 gives t. All other centers have b>1.

For v>0 the maximizing area density is
  (2πv)⁻¹ cosh(r)^(−1−1/v).
Equivalently the angle is uniform and independent of the exponential
variable t of mean v. The mean of this optimizer is unique. We give the
sharp entropy and equality case. We also verify integrability of the
positive part, so that a nonintegrable entropy density means entropy −∞.
-/

namespace OMA.S_mo_384371
noncomputable section
open MeasureTheory Real Set

abbrev Coord := ℝ × Bool × ℝ

def μ : Measure Coord :=
  (volume.restrict (Ioi (0 : ℝ))).prod
    ((Measure.dirac true + Measure.dirac false).prod (volume.restrict (Ioo (0 : ℝ) π)))

def loss (b φ : ℝ) (p : Coord) :=
  log (b * exp p.1 - Real.sqrt (b^2 - 1) * Real.sqrt (exp p.1 ^ 2 - 1) *
    ((if p.2.1 then 1 else -1) * cos (p.2.2 - φ)))

def cost (f : Coord → ℝ) (b φ : ℝ) := ∫ p, loss b φ p * f p ∂μ

def admissible (v : ℝ) (f : Coord → ℝ) : Prop :=
  (∀ᵐ p ∂μ, 0 ≤ f p) ∧ Integrable f μ ∧ (∫ p, f p ∂μ) = 1 ∧
    cost f 1 0 = v ∧ ∀ b φ, 1 ≤ b →
      Integrable (fun p => loss b φ p * f p) μ ∧ v ≤ cost f b φ

def contribution (f : Coord → ℝ) (p : Coord) := f p * (p.1 - log (f p))

open Classical in
def entropy (f : Coord → ℝ) : EReal :=
  if Integrable (contribution f) μ then ((∫ p, contribution f p ∂μ : ℝ) : EReal) else ⊥

def maximizer (v : ℝ) (p : Coord) := exp (-(v⁻¹ * p.1)) / (2 * π * v)

theorem main :
    ∀ v : ℝ, 0 < v →
      admissible v (maximizer v) ∧
      (∀ b φ, 1 < b → v < cost (maximizer v) b φ) ∧
      entropy (maximizer v) = ((1 + v + log (2 * π * v) : ℝ) : EReal) ∧
      ∀ f, admissible v f →
        Integrable (fun p => max (contribution f p) 0) μ ∧
        entropy f ≤ entropy (maximizer v) ∧
        (entropy f = entropy (maximizer v) ↔ f =ᵐ[μ] maximizer v) := by
  sorry

end
end OMA.S_mo_384371
