import Mathlib

/-!
# Smooth structures on probability measures and two-point laws

Source: https://mathoverflow.net/questions/337266 (Matt Rosenzweig)
Credit: @asieke

The question leaves naturality open. We ask for a manifold without boundary
on all Borel probabilities, compatible with ordinary randomization. Here are
local requirements that suffice to rule this out for every Hausdorff locally
convex model. They apply to any candidate topology, even one finer than weak
convergence, provided the following tests hold at a point mass.

* A mixture of two point masses is a continuous arc, differentiable from
  the right at its initial point in local coordinates.
* The expectation of one bounded continuous test is continuous there.
* Elementary Markov operations obey the first-order chain rule. These are
  mixing with a fixed nearby two-point law in equal proportions and
  randomizing a sample y to b with probability min(1, dist y a / dist a b),
  to a otherwise. No differentiability of the real expectation is assumed.

We express only the required local chart data. The chart is centered at the
point mass at a. Maps may be extended arbitrarily outside their domains,
keeping the inverse probability-valued. In particular this does not assume
there is a global chart or that every measure lies on a smooth arc.
-/

namespace OMA.S_mo_337266

open Filter Topology MeasureTheory Set
open scoped ENNReal

variable {H E : Type*} [MeasurableSpace H] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Two-point laws for 0 ≤ t ≤ 1. -/
noncomputable def arc (a b : H) (t : ℝ) : Measure H :=
  ENNReal.ofReal (1 - t) • Measure.dirac a + ENNReal.ofReal t • Measure.dirac b

noncomputable def half (μ ν : Measure H) : Measure H :=
  ENNReal.ofReal (1/2) • (μ + ν)

noncomputable def statistic [MetricSpace H] (a b : H) (μ : Measure H) : ℝ :=
  ∫ y, min 1 (dist y a / dist a b) ∂μ

def RightTangent (c : ℝ → E) (v : E) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (c t - c 0)) (𝓝[>] 0) (𝓝 v)

/-- Differentiability at the chart origin tested only on incoming velocities. -/
def FirstOrder (F : E → E) : Prop :=
  ∃ L : E →L[ℝ] E, ∀ (c : ℝ → E) (v : E), c 0 = 0 → RightTangent c v →
    RightTangent (F ∘ c) (L v)

theorem main : ∀ {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [LocallyConvexSpace ℝ E] (a b : H), a ≠ b →
    ¬ ∃ (chart : Measure H → E) (inv : E → Measure H) (ε : ℝ),
      0 < ε ∧ ε ≤ 1 ∧ (∀ x, IsProbabilityMeasure (inv x)) ∧
      chart (arc a b 0) = 0 ∧ (∀ t ∈ Icc 0 ε, inv (chart (arc a b t)) = arc a b t) ∧
      ContinuousOn (chart ∘ arc a b) (Icc 0 ε) ∧
      (∃ v, RightTangent (chart ∘ arc a b) v) ∧
      ContinuousAt (statistic a b ∘ inv) 0 ∧
      FirstOrder (fun x => chart (arc a b (statistic a b (inv x)))) ∧
      ∀ s ∈ Icc 0 ε, FirstOrder (fun x => chart (half (inv x) (arc a b s))) := by
  sorry

end OMA.S_mo_337266
