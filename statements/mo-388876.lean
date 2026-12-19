import Mathlib

/-!
# Deducing elliptic regularity using spherical formula for Laplacian

Source: https://mathoverflow.net/questions/388876
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The exercise

Let `U = {x ∈ ℝ³ : r₁ ≤ |x| ≤ r₂}` be an annulus (`0 < r₁ < r₂`). In the setting the asker adopts
("assume for simplicity that `u ∈ C^∞` and vanishes on the boundary"), with `Δu = f`, prove
`‖u‖_{H²(U)} ≤ C ‖f‖_{L²(U)}` for a constant `C` (depending only on the annulus, not on `u`).

Conventions:
* `ℝ³` is `EuclideanSpace ℝ (Fin 3)`, integrals are for Lebesgue measure on the closed annulus;
* `∂ᵢ u x = fderiv ℝ u x eᵢ`, `Δ u = ∑ᵢ ∂ᵢ ∂ᵢ u`;
* `‖u‖²_{H²(U)} = ∫_U (u² + ∑ᵢ (∂ᵢu)² + ∑ᵢ ∑ⱼ (∂ᵢ∂ⱼu)²)`, `‖f‖²_{L²(U)} = ∫_U f²`;
* `u` is a `C^∞` function on `ℝ³` vanishing on both boundary spheres (every function that is `C^∞` up to the
  boundary of `U` is the restriction of such a function, and the inequality only involves `u` on `U`).
All integrands are continuous on the compact set `U`, so the integrals are genuine (no junk values).
-/

namespace OMA.S_mo_388876

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed annulus `{x ∈ ℝ³ : r₁ ≤ |x| ≤ r₂}`. -/
def annulus (r₁ r₂ : ℝ) : Set E3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

/-- The partial derivative `∂ᵢ u`. -/
noncomputable def pd (i : Fin 3) (u : E3 → ℝ) : E3 → ℝ :=
  fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The Laplacian `Δ u = ∑ᵢ ∂ᵢ ∂ᵢ u`. -/
noncomputable def lap (u : E3 → ℝ) : E3 → ℝ :=
  fun x => ∑ i, pd i (pd i u) x

/-- The squared Sobolev norm `‖u‖²_{H²(U)}`. -/
noncomputable def H2NormSq (U : Set E3) (u : E3 → ℝ) : ℝ :=
  ∫ x in U, (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2)

/-- The squared norm `‖f‖²_{L²(U)}`. -/
noncomputable def L2NormSq (U : Set E3) (f : E3 → ℝ) : ℝ :=
  ∫ x in U, f x ^ 2

/-- The `H²` estimate `‖u‖_{H²(U)} ≤ C ‖Δu‖_{L²(U)}` on the annulus `U = {r₁ ≤ |x| ≤ r₂} ⊆ ℝ³`, for smooth `u`
vanishing on the boundary of `U`, with `C` depending only on `r₁, r₂`. -/
theorem main : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
    ∃ C : ℝ, ∀ u : E3 → ℝ, ContDiff ℝ ∞ u →
      (∀ x : E3, ‖x‖ = r₁ ∨ ‖x‖ = r₂ → u x = 0) →
      Real.sqrt (H2NormSq (annulus r₁ r₂) u) ≤ C * Real.sqrt (L2NormSq (annulus r₁ r₂) (lap u)) := by
  sorry

end OMA.S_mo_388876
