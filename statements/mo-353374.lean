import Mathlib

/-!
# Banach lattices containing or contained in an Lp space

Source: https://mathoverflow.net/questions/353374
Question by M. González (CC BY-SA). Credit: @asieke

Work in the probability-space representation fixed in the question.
We give tests using only decreasing sequences of measurable sets with
empty intersection. Such a sequence has the form Eₙ = {n < k}, where
k is its measurable, finite, integer-valued count of memberships.
Compare ordinary norm convergence in X of the series of indicators
with convergence of the numerical series of weighted measures.

The two implications characterize the two inclusions at each finite real
exponent ≥ 1. To test for some p > 1, take existence of such a p on
the right, and likewise for q. This includes the endpoint q = 1 and
determines which improvements over it hold. No rearrangement invariance
is needed. We use real Banach lattices and identify functions a.e.
-/

namespace OMA.S_mo_353374

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An order-continuous Banach function ideal in the stated representation.
The order is pulled back from L¹. The unit represents the constant one,
solidity includes lattice norm monotonicity, and decreasing nonnegative
sequences with a.e. limit zero converge to zero in norm. -/
structure Representation (J : X →L[ℝ] Lp ℝ 1 μ) : Prop where
  injective : Function.Injective J
  unit : ∃ e, ∀ᵐ ω ∂μ, J e ω = 1
  solid : ∀ (x : X) (f : Ω → ℝ), AEStronglyMeasurable f μ →
    (∀ᵐ ω ∂μ, |f ω| ≤ |J x ω|) → ∃ y, (∀ᵐ ω ∂μ, J y ω = f ω) ∧ ‖y‖ ≤ ‖x‖
  orderContinuous : ∀ u : ℕ → X, (∀ᵐ ω ∂μ, Antitone (fun n => J (u n) ω) ∧
    Tendsto (fun n => J (u n) ω) atTop (𝓝 0)) → Tendsto u atTop (𝓝 0)

/-- Norm convergence of the series of the indicators of {n < k}. -/
def IndicatorSeries (J : X →L[ℝ] Lp ℝ 1 μ) (k : Ω → ℕ) : Prop :=
  ∃ (u : ℕ → X) (x : X), (∀ n, ∀ᵐ ω ∂μ, J (u n) ω = if n < k ω then 1 else 0) ∧
    Tendsto (fun N => ∑ n ∈ Finset.range N, u n) atTop (𝓝 x)

/-- The numerical test at exponent p. -/
def Weighted (μ : Measure Ω) (p : ℝ) (k : Ω → ℕ) : Prop :=
  (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) ^ p - (n : ℝ) ^ p) *
    μ {ω | n < k ω}) < ∞

theorem main : ∀ (Ω X : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (J : X →L[ℝ] Lp ℝ 1 μ), Representation J → ∀ p : ℝ, 1 ≤ p →
    ((∀ f : Ω → ℝ, MemLp f (ENNReal.ofReal p) μ → ∃ x, ∀ᵐ ω ∂μ, J x ω = f ω) ↔
      (∀ k : Ω → ℕ, Measurable k → Weighted μ p k → IndicatorSeries J k)) ∧
    ((∀ x, MemLp (fun ω => J x ω) (ENNReal.ofReal p) μ) ↔
      (∀ k : Ω → ℕ, Measurable k → IndicatorSeries J k → Weighted μ p k)) := by
  sorry

end OMA.S_mo_353374
