import Mathlib

/-!
# Effect of the inverse exponential map on the curvature of a given curve

Source: https://mathoverflow.net/questions/338413
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

A curve `α` in a Riemannian manifold, a point `x` near `α(t)`: what is the curvature at `s = t` of the curve
`exp_x⁻¹ (α s)` of the tangent space `T_x M`?  The asker is content with spaces of constant sectional curvature,
works the example of the 2-sphere, and expects the answer to depend on `a = d(x, α t)` and on the angle `β`
between `α'(t)` and the minimal geodesic from `α(t)` to `x` (and, of course, on the curvature `κ` of `α` at `t`,
which equals the curvature of `exp_{α t}⁻¹ ∘ α` at `t`).

## The answer stated here

For the surfaces of constant curvature (the round sphere of radius `R`, curvature `1/R²`; the Euclidean plane;
the hyperbolic plane of curvature `-1/R²`), with generalized sine `sn` and cosine `cs`
(`R sin (a/R)`, `cos (a/R)`; `a`, `1`; `R sinh (a/R)`, `cosh (a/R)`), `g = a / sn a` and
`D = cos² β + g² sin² β`, the signed curvature of `exp_x⁻¹ ∘ α` at `t` is

  `g * (κ + sin β * (2 cos² β / a - (cs a / sn a) * (1 + cos² β) + a sin² β / sn(a)²)) / D^(3/2)`

(`newCurv` below).  Everything is explicit in coordinates:
* the sphere of radius `R` is `{v ∈ ℝ³ | v ⬝ v = R²}`, the hyperbolic plane is the upper sheet of the
  hyperboloid `{v | v₀² + v₁² - v₂² = -R², v₂ > 0}` with the Minkowski form `mink`, the plane is `ℝ² = Fin 2 → ℝ`;
* `sphLog R x y`, `hypLog R x y`, `y - x` are the inverse exponential maps `exp_x⁻¹ y` (the tangent vector at `x`
  of length `d(x,y)` along the minimal geodesic from `x` to `y`), with the geodesic distances `sphDist`, `hypDist`;
* `curv ν nrm c t = det(ν, c'(t), c''(t)) / |c'(t)|³` is the signed curvature of a curve lying in a plane, resp.
  surface, with unit normal `ν` (for the hyperbolic plane `ν` is the Lorentz unit normal and `|·|` the Minkowski
  length).  For the curve `exp_x⁻¹ ∘ α` in the tangent plane `T_x` (unit normal `x / R`) this is its curvature as a
  plane curve; for `α` itself (unit normal `α t / R`) it is the signed geodesic curvature `κ` of `α` at `t`.
  Both tangent planes are oriented by the same (outward) normal, so the signs are consistent;
* `β` is the oriented angle from `α'(t)` to the initial velocity of the minimal geodesic from `α(t)` to `x`, i.e.
  `exp_{α t}⁻¹ x = a (cos β T + sin β n)` with `T = α'(t)/|α'(t)|` and `n` the rotation of `T` by `+π/2`; it is
  pinned down by its cosine (a scalar product) and its sine (a determinant).
The point `x` ranges over all points with `0 < d(x, α t)` and, on the sphere, `d(x, α t) < π R` (inside the
injectivity radius, where `exp_x` is a diffeomorphism), the curve over all regular `C²` curves on the surface.

The question is posed for curves in surfaces (the asker's worked example is the 2-sphere and the tangent line of
`α` is the hyperplane the asker refers to).  The asker's further remark (intuitively the maximum curvature
change would happen when you move perpendicularly) is offered as an example of a qualitative statement that
would be interesting; it is not part of the formula asked for.
-/

namespace OMA.S_mo_338413

open Matrix

/-- The Euclidean length `√(v ⬝ v)` on `ℝ³ = Fin 3 → ℝ` (the default norm of `Fin 3 → ℝ` is the sup norm). -/
noncomputable def len3 (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The Minkowski form of signature `(+, +, -)` on `ℝ³`. -/
def mink (v w : Fin 3 → ℝ) : ℝ := v 0 * w 0 + v 1 * w 1 - v 2 * w 2

/-- The Minkowski length of a (spacelike) vector of `ℝ³`. -/
noncomputable def lenMink (v : Fin 3 → ℝ) : ℝ := Real.sqrt (mink v v)

/-- The determinant of three vectors of `ℝ³`. -/
noncomputable def det3 (u v w : Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of ![u, v, w])

/-- Signed curvature at `t` of a curve `c` in `ℝ³` lying in a plane (or surface) with unit normal `ν`, lengths
measured by `nrm`: `det(ν, c'(t), c''(t)) / |c'(t)|³`. -/
noncomputable def curv (ν : Fin 3 → ℝ) (nrm : (Fin 3 → ℝ) → ℝ) (c : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  det3 ν (deriv c t) (deriv (deriv c) t) / nrm (deriv c t) ^ 3

/-- The round sphere of radius `R` in `ℝ³` (constant curvature `1 / R²`). -/
def sphere (R : ℝ) : Set (Fin 3 → ℝ) := {v | v ⬝ᵥ v = R ^ 2}

/-- The geodesic (great circle) distance on the sphere of radius `R`. -/
noncomputable def sphDist (R : ℝ) (x y : Fin 3 → ℝ) : ℝ := R * Real.arccos (x ⬝ᵥ y / R ^ 2)

/-- The inverse exponential map `exp_x⁻¹ y ∈ T_x` of the sphere of radius `R`
(`exp_x v = cos (|v|/R) x + R sin (|v|/R) v / |v|`). -/
noncomputable def sphLog (R : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (sphDist R x y / (R * Real.sin (sphDist R x y / R))) • (y - Real.cos (sphDist R x y / R) • x)

/-- The hyperbolic plane of curvature `-1 / R²`: the upper sheet of the hyperboloid `mink v v = -R²`. -/
def hypPlane (R : ℝ) : Set (Fin 3 → ℝ) := {v | mink v v = -R ^ 2 ∧ 0 < v 2}

/-- The geodesic distance on the hyperbolic plane of curvature `-1 / R²`. -/
noncomputable def hypDist (R : ℝ) (x y : Fin 3 → ℝ) : ℝ := R * Real.arcosh (-mink x y / R ^ 2)

/-- The inverse exponential map `exp_x⁻¹ y ∈ T_x` of the hyperbolic plane of curvature `-1 / R²`
(`exp_x v = cosh (|v|/R) x + R sinh (|v|/R) v / |v|`). -/
noncomputable def hypLog (R : ℝ) (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (hypDist R x y / (R * Real.sinh (hypDist R x y / R))) • (y - Real.cosh (hypDist R x y / R) • x)

/-- The Euclidean length on `ℝ² = Fin 2 → ℝ`. -/
noncomputable def len2 (v : Fin 2 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- The determinant of two vectors of `ℝ²`. -/
def det2 (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- Signed curvature at `t` of a plane curve `c`: `det(c'(t), c''(t)) / |c'(t)|³`. -/
noncomputable def curv2 (c : ℝ → Fin 2 → ℝ) (t : ℝ) : ℝ :=
  det2 (deriv c t) (deriv (deriv c) t) / len2 (deriv c t) ^ 3

/-- The answer: the curvature at `s = t` of `exp_x⁻¹ (α s)` on a surface of constant curvature with
generalized sine `sn` and cosine `cs`, where `a = d(x, α t)`, `β` is the oriented angle from `α'(t)` to the
geodesic from `α(t)` to `x`, and `κ` is the (signed geodesic) curvature of `α` at `t`. -/
noncomputable def newCurv (sn cs : ℝ → ℝ) (a β κ : ℝ) : ℝ :=
  (a / sn a) * (κ + Real.sin β * (2 * Real.cos β ^ 2 / a - cs a / sn a * (1 + Real.cos β ^ 2)
      + a * Real.sin β ^ 2 / sn a ^ 2)) /
    ((Real.cos β ^ 2 + (a / sn a) ^ 2 * Real.sin β ^ 2) *
      Real.sqrt (Real.cos β ^ 2 + (a / sn a) ^ 2 * Real.sin β ^ 2))

theorem main :
    -- the round sphere of radius `R`
    (∀ (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ),
      0 < R → ContDiff ℝ 2 α → (∀ s, α s ∈ sphere R) → x ∈ sphere R → deriv α t ≠ 0 →
      0 < sphDist R x (α t) → sphDist R x (α t) < Real.pi * R →
      Real.cos β = sphLog R (α t) x ⬝ᵥ deriv α t / (sphDist R x (α t) * len3 (deriv α t)) →
      Real.sin β = det3 ((1 / R) • α t) (deriv α t) (sphLog R (α t) x) /
        (sphDist R x (α t) * len3 (deriv α t)) →
      curv ((1 / R) • x) len3 (fun s => sphLog R x (α s)) t =
        newCurv (fun r => R * Real.sin (r / R)) (fun r => Real.cos (r / R))
          (sphDist R x (α t)) β (curv ((1 / R) • α t) len3 α t)) ∧
    -- the Euclidean plane (`exp_x⁻¹ y = y - x`)
    (∀ (α : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ) (t β : ℝ),
      ContDiff ℝ 2 α → deriv α t ≠ 0 → 0 < len2 (x - α t) →
      Real.cos β = (x - α t) ⬝ᵥ deriv α t / (len2 (x - α t) * len2 (deriv α t)) →
      Real.sin β = det2 (deriv α t) (x - α t) / (len2 (x - α t) * len2 (deriv α t)) →
      curv2 (fun s => α s - x) t =
        newCurv (fun r => r) (fun _ => 1) (len2 (x - α t)) β (curv2 α t)) ∧
    -- the hyperbolic plane of curvature `-1 / R²`
    (∀ (R : ℝ) (α : ℝ → Fin 3 → ℝ) (x : Fin 3 → ℝ) (t β : ℝ),
      0 < R → ContDiff ℝ 2 α → (∀ s, α s ∈ hypPlane R) → x ∈ hypPlane R → deriv α t ≠ 0 →
      0 < hypDist R x (α t) →
      Real.cos β = mink (hypLog R (α t) x) (deriv α t) / (hypDist R x (α t) * lenMink (deriv α t)) →
      Real.sin β = det3 ((1 / R) • α t) (deriv α t) (hypLog R (α t) x) /
        (hypDist R x (α t) * lenMink (deriv α t)) →
      curv ((1 / R) • x) lenMink (fun s => hypLog R x (α s)) t =
        newCurv (fun r => R * Real.sinh (r / R)) (fun r => Real.cosh (r / R))
          (hypDist R x (α t)) β (curv ((1 / R) • α t) lenMink α t)) := by
  sorry

end OMA.S_mo_338413
