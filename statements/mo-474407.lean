import Mathlib

/-!
# Pointwise regression with a separable L² output space

Source: https://mathoverflow.net/questions/474407
Question by emma bernd (CC BY-SA).
Credit: @asieke

Use the entire real L² space with its Borel structure, assuming it is
separable. No continuity of the sample functions is needed. Choose one
representative simultaneously for every output so that evaluation is
jointly measurable, even though it need not be continuous or linear.
The choice can be made independently of the regression law.

For an independent random grid, the expected squared error then agrees
with the Hilbert loss for every pair of functions. In addition to the
usual measurable representative construction, we give a consistency
result for a shared random grid, with the same evaluation sites for all
observations. Almost surely in the training sequence, almost surely in
the site sequence, the normalized double sum tends to the population
loss in the iterated limit, grid size first. This concerns a fixed
predictor, or any countable family by intersecting full measure sets.
No guarantee at prescribed deterministic sites is implied. The
observation variable may include both input and response.
-/

namespace OMA.S_mo_474407
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

abbrev H {X : Type} [MeasurableSpace X] (ρ : Measure X) := Lp ℝ 2 ρ

def average (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ Finset.range n, f i) / n

def Draws {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) (Z : ℕ → A → B) : Prop :=
  (∀ i, MeasurePreserving (Z i) P Q) ∧ iIndepFun Z P

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
      [TopologicalSpace.SeparableSpace (H ρ)] [MeasurableSpace (H ρ)] [BorelSpace (H ρ)],
    ∃ E : H ρ × X → ℝ, Measurable E ∧
      (∀ f, ∀ᵐ x ∂ρ, E (f,x) = f x) ∧
      (∀ f g, Integrable (fun x => (E (f,x) - E (g,x))^2) ρ ∧
        (∫ x, (E (f,x) - E (g,x))^2 ∂ρ) = ‖f-g‖^2) ∧
      ∀ (D : Type) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
        (f g : D → H ρ), Measurable f → Measurable g →
        Integrable (fun d => ‖f d - g d‖^2) μ →
        let R := ∫ d, ‖f d - g d‖^2 ∂μ
        let L := fun z : D × X => (E (f z.1,z.2) - E (g z.1,z.2))^2
        Integrable L (μ.prod ρ) ∧ (∫ z, L z ∂μ.prod ρ) = R ∧
        ∀ (Ω Ξ : Type) [MeasurableSpace Ω] [MeasurableSpace Ξ]
          (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (Z : ℕ → Ω → D) (S : ℕ → Ξ → X), Draws P μ Z → Draws Q ρ S →
          ∀ᵐ ω ∂P, ∀ᵐ ξ ∂Q,
            let B := fun n => average n fun i => ‖f (Z i ω) - g (Z i ω)‖^2
            Tendsto B atTop (𝓝 R) ∧
            ∀ n, Tendsto
              (fun m => average n fun i => average m fun j => L (Z i ω,S j ξ))
              atTop (𝓝 (B n)) := by
  sorry

end
end OMA.S_mo_474407
