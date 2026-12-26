import Mathlib

/-!
# Exact series for the Barnard–Steinerberger autocorrelation constant

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/1c.md
Credit: @asieke

We use the equivalent level-set formulation in the second paragraph of the
source, normalized to total mass one by homogeneity. Nonnegative L¹ functions
are represented by measurable nonnegative densities with finite integral.
Changing a density on a null set has no effect at any fixed lag. We integrate
the product in the extended nonnegative reals since even at lag zero it need
not be integrable. Using both signs of the lag is equivalent by translation.

The proposed answer is a series of rational numbers obtained from cyclic
integer arrays. Each term requires only a bounded finite computation. The
inequalities certify a relative truncation error at most 16/m, where m
doubles at each step. No efficiency of enumerating these arrays is asserted.
-/

namespace OMA.S_barnard_steinerberger_autocorrelation_constant

open MeasureTheory
open scoped ENNReal

def attainable (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∫⁻ x, f x) = 1 ∧
    ∀ t : ℝ, |t| ≤ 1 → ENNReal.ofReal c ≤ ∫⁻ x, f x * f (x + t)

/-- Period m³, mass budget (m+2)m³ and lags 0 through m². -/
def record (m : ℕ) [NeZero m] : ℕ :=
  let A := ZMod (m ^ 3)
  let T := (m + 2) * m ^ 3
  Finset.univ.sup (fun w : A → Fin (T + 1) =>
    if (∑ i, (w i).val) ≤ T then
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (m ^ 2 + 1) =>
        ∑ i : A, (w i).val * (w (i + (k.val : A))).val)
    else 0)

noncomputable def term (m : ℕ) [NeZero m] : ℝ :=
  (record m : ℝ) / ((m : ℝ) * (m + 1 : ℝ) * (m + 2 : ℝ)) ^ 2

noncomputable def value : ℝ :=
  term 2 + ∑' j : ℕ, (term (2 ^ (j + 2)) - term (2 ^ (j + 1)))

theorem main :
    IsLUB {c : ℝ | attainable c} value ∧
    Summable (fun j : ℕ => |term (2 ^ (j + 2)) - term (2 ^ (j + 1))|) ∧
    ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      term m ≤ value ∧ value ≤ (1 + 16 / (m : ℝ)) * term m := by
  sorry

end OMA.S_barnard_steinerberger_autocorrelation_constant
