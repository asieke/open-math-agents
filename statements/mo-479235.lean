import Mathlib

/-!
# The large-exponent limit of the asymptotic radius problem

Source: https://mathoverflow.net/questions/479235 (Nate River)
Credit: @asieke

We interpret the question about the limit of the minimization problems as asking
for the limiting functional and the limit of their optimal values, including
attainment in the limit. We also ask for the variational lower bound
along every weakly convergent L² sequence. Together with the constant
recovery sequences this identifies the sequential Gamma limit. We use an arbitrary probability space, in particular
the unit interval with Lebesgue measure, and real functions. The value outside
the domain of a functional is infinity. Thus even when some data lack high
moments the formulation makes sense. Real exponents tend to positive infinity.

The proposed interpretation of the answer is a tube about a measurable
function. At every strictly larger radius the probability of missing the tube
must go to zero. There is also a moment condition, since rare large outliers
can affect the finite-exponent problems. The center need not be essentially
bounded. In particular, radius zero detects convergence in measure to a
center with all finite moments, subject to bounded tails in every finite norm.
-/

namespace OMA.S_mo_479235

open Filter Topology MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : ℕ → Ω → ℝ)

/-- The objective at exponent p, extended by infinity outside Lp. -/
noncomputable def cost (p : ℝ) (h : Ω → ℝ) : ℝ≥0∞ :=
  ⨅ _ : MemLp h (ENNReal.ofReal p) μ,
    limsup (fun i => eLpNorm (f i - h) (ENNReal.ofReal p) μ) atTop

/-- The asymptotic radius in Lp. -/
noncomputable def radius (p : ℝ) : ℝ≥0∞ := ⨅ h, cost μ f p h

/-- Feasibility of a tube of radius R in the limiting problem. -/
def Tube (h : Ω → ℝ) (R : ℝ) : Prop :=
  (∀ p : ℝ, 1 ≤ p →
    MemLp h (ENNReal.ofReal p) μ ∧
      limsup (fun i => eLpNorm (f i) (ENNReal.ofReal p) μ) atTop < ∞) ∧
  ∀ t : ℝ, R < t → Tendsto (fun i => μ {x | t ≤ ‖f i x - h x‖}) atTop (𝓝 0)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : ℕ → Ω → ℝ), (∀ i, MemLp (f i) 1 μ) →
    ∃ F : (Ω → ℝ) → ℝ≥0∞,
      (∀ h, Tendsto (fun p => cost μ f p h) atTop (𝓝 (F h))) ∧
      (∀ h R, 0 ≤ R → (F h ≤ ENNReal.ofReal R ↔ Tube μ f h R)) ∧
      (∀ (u : ℕ → Lp ℝ 2 μ) (h : Lp ℝ 2 μ) (p : ℕ → ℝ),
        Tendsto p atTop atTop →
        Tendsto (fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (u n)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) h)) →
        F (⇑h) ≤ liminf (fun n => cost μ f (p n) (⇑(u n))) atTop) ∧
      Tendsto (radius μ f) atTop (𝓝 (⨅ h, F h)) ∧
      ∃ h, F h = ⨅ u, F u := by
  sorry

end OMA.S_mo_479235
