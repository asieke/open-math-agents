import Mathlib

/-!
# Two-sided finite-time bounds for a joint Brownian tail

Source: https://mathoverflow.net/questions/453664 (Thomas Kojar)
Credit: @asieke

Write δᵢ for the positive time increments, so the observation times
are tᵢ = ∑ⱼ≤ᵢ δⱼ. The joint tail below uses independent N(0,δᵢ)
increments of standard Brownian motion. The thresholds gᵢ can be
arbitrary. In particular they need no regularity or slope condition.

Let C be the Brownian covariance matrix, Cᵢⱼ = min(tᵢ,tⱼ).
The contact equations determine a nonnegative multiplier u and
the optimal profile h = C u, a piecewise linear concave majorant
at the observation points. The theorem proves existence and gives
bounds using only this finite optimization and scalar Gaussian tails.

The lower product uses the diagonal a of the precision C⁻¹.
The upper product allows any positive weights w. For instance one
can take all weights equal to one. Both products retain the same
exponential rate and polynomial power when g is multiplied by a
large constant. If all contacts have positive multipliers, the last
pair of inequalities also gives a relative error tending to zero.
-/

namespace OMA.S_mo_453664

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def cum (x : Vec n) (i : Fin n) := ∑ j, if j ≤ i then x j else 0

noncomputable def tails (x : Vec n) (i : Fin n) := ∑ j, if i ≤ j then x j else 0

noncomputable def cov (δ x : Vec n) (i : Fin n) : ℝ :=
  cum (fun j => δ j * tails x j) i

noncomputable def diagonal (δ : Vec n) (i : Fin n) : ℝ :=
  (δ i)⁻¹ + ∑ j : Fin n, if j.val = i.val + 1 then (δ j)⁻¹ else 0

noncomputable def tail (δ g : Vec n) : ℝ :=
  (Measure.pi (fun i => gaussianReal 0 (δ i).toNNReal)).real {x | ∀ i, g i < cum x i}

noncomputable def factor (δ u : Vec n) : ℝ :=
  (∏ i, (Real.sqrt (2 * Real.pi * δ i))⁻¹) * Real.exp (-(∑ i, u i * cov δ u i)/2)

noncomputable def mills (b u s : ℝ) : ℝ :=
  ∫ x in Ioi s, Real.exp (-(u*x) - b*x^2/2)

def Contact (δ g u : Vec n) : Prop :=
  ∀ i, 0 ≤ u i ∧ g i ≤ cov δ u i ∧ u i * (cov δ u i - g i) = 0

theorem main : ∀ (n : ℕ) (δ g : Vec n), (∀ i, 0 < δ i) →
    (∃ u : Vec n, Contact δ g u) ∧
    ∀ u : Vec n, Contact δ g u →
      factor δ u * (∏ i, mills (diagonal δ i) (u i) 0) ≤ tail δ g ∧
      (∀ w : Vec n, (∀ i, 0 < w i) →
        tail δ g ≤ factor δ u *
          ∏ i, mills (w i / cov δ w i) (u i) (g i - cov δ u i)) ∧
      ((∀ i, 0 < u i) →
        factor δ u * (∏ i, max 0 (1 - diagonal δ i / (u i)^2) / u i) ≤ tail δ g ∧
        tail δ g ≤ factor δ u * ∏ i, (u i)⁻¹) := by
  sorry

end OMA.S_mo_453664
