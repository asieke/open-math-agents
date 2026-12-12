import Mathlib

/-!
# Sparse quadrature when dependence between blocks is uncertain

Source: https://mathoverflow.net/questions/58663
Question by Arthur B (CC BY-SA).
Credit: @asieke

A pointwise map retaining unbiasedness for every indicator leaves even
the complete iid sample law unchanged. Instead use the original cloud
and its product of empirical marginals, with one interpolation parameter.
The blocks may be arbitrary vectors in nonlinear coordinates. Keep any
strongly dependent variables together inside a block. Only the two lists
and their original pairing need to be stored. A general localized test
may still require quadratically many evaluations.

For the known independent case see Kuntz, Crucinio and Johansen,
Product-form estimators: exploiting independence to scale up Monte Carlo
(doi:10.1007/s11222-021-10069-9). The question also asks how to handle
uncertain dependence. We give a sharp finite-sample robustness tradeoff.
Fix the two lists. Arbitrary dependence can change the law of their
matching. Under independence we may shuffle uniformly. For every law
of the matching the proposed rule changes the paired mean in expectation
by at most r times the independent matching standard deviation times
the square root of the chi-square divergence from uniform. Here w is
the density of the law relative to uniform, so no positivity of the
individual matching probabilities is required.

At that tolerance the rule uniquely minimizes independent mean squared
error, even against arbitrary functions of the matching. The lower bound
includes the full mean square distance to the optimum. We also prove the
unconditional risk comparison and optimality for independent samples,
and an exact formula for the bias for iid draws from any joint law.
It is r(1 - 1/N) times the discrepancy of product and joint expectations.
The parameter is a bias budget, not an assumption that independence or
a hidden parametrization can be discovered from finitely many samples.
-/

namespace OMA.S_mo_58663
noncomputable section
open MeasureTheory Equiv

def avg {A : Type} [Fintype A] (f : A → ℝ) := (∑ a, f a) / Fintype.card A

def spread {A : Type} [Fintype A] (f : A → ℝ) := avg fun a => (f a - avg f)^2

def safe {A : Type} [Fintype A] (f g : A → ℝ) (r : ℝ) : Prop :=
  ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → avg w = 1 →
    (avg fun a => w a * (g a - f a))^2 ≤
      r^2 * spread f * avg (fun a => (w a - 1)^2)

variable {I X Y : Type} [Fintype I] [DecidableEq I]

abbrev Cloud (I X Y : Type) := (I → X) × (I → Y)

def shuffle (z : Cloud I X Y) (p : Perm I) : Cloud I X Y :=
  (z.1,fun i => z.2 (p i))

def paired (φ : X × Y → ℝ) (z : Cloud I X Y) :=
  avg fun i => φ (z.1 i,z.2 i)

def crossed (φ : X × Y → ℝ) (z : Cloud I X Y) :=
  avg fun i => avg fun j => φ (z.1 i,z.2 j)

def rule (φ : X × Y → ℝ) (r : ℝ) (z : Cloud I X Y) :=
  (1-r) * paired φ z + r * crossed φ z

def losses (t : ℝ) (T : Cloud I X Y → ℝ) (z : Cloud I X Y) := (T z - t)^2

def admissible (φ : X × Y → ℝ) (r : ℝ) (T : Cloud I X Y → ℝ) : Prop :=
  ∀ z, safe (paired φ ∘ shuffle z) (T ∘ shuffle z) r

theorem main :
    (∀ (E : Type) [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
      (M : E → E), Measurable M →
      (∀ s : Set E, MeasurableSet s →
        (∫ x, s.indicator (fun _ => (1:ℝ)) (M x) ∂P) =
        ∫ x, s.indicator (fun _ => (1:ℝ)) x ∂P) →
      ∀ n : ℕ, MeasurePreserving (fun z : Fin n → E => M ∘ z)
        (Measure.pi fun _ => P) (Measure.pi fun _ => P)) ∧
    ∀ (I X Y : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (φ : X × Y → ℝ) (r : ℝ), 0 ≤ r → r ≤ 1 →
      admissible (I := I) φ r (rule φ r) ∧
      (∀ (z : Cloud I X Y) (t : ℝ),
        let F := paired φ ∘ shuffle z
        let G := rule φ r ∘ shuffle z
        avg F = crossed φ z ∧ avg G = crossed φ z ∧
        avg (fun p => (G p - t)^2) = (crossed φ z - t)^2 + (1-r)^2 * spread F ∧
        ∀ S, safe F S r →
          avg (fun p => (G p - t)^2) + avg (fun p => (S p - G p)^2) ≤
            avg (fun p => (S p - t)^2)) ∧
      (∀ [MeasurableSpace X] [MeasurableSpace Y] (R : Measure (X × Y))
          [IsProbabilityMeasure R],
        let R₀ := (R.map Prod.fst).prod (R.map Prod.snd)
        let μ := Measure.pi (fun _ : I => R)
        Integrable φ R → Integrable φ R₀ →
          (∫ z, rule φ r (Prod.fst ∘ z, Prod.snd ∘ z) ∂μ) - (∫ x, φ x ∂ R) =
          r * (1 - 1/(Fintype.card I : ℝ)) * ((∫ x, φ x ∂ R₀) - ∫ x, φ x ∂ R)) ∧
      ∀ [MeasurableSpace X] [MeasurableSpace Y]
        (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
        let μ := (Measure.pi (fun _ : I => P)).prod (Measure.pi (fun _ : I => Q))
        let t := ∫ x, φ x ∂P.prod Q
        Integrable φ (P.prod Q) →
        (∫ z, rule φ r z ∂μ) = t ∧
        (Integrable (losses t (rule φ r)) μ →
          (Integrable (losses t (paired φ)) μ →
            (∫ z, losses t (rule φ r) z ∂μ) ≤ ∫ z, losses t (paired φ) z ∂μ) ∧
          ∀ T, admissible φ r T → Integrable (losses t T) μ →
            (∫ z, losses t (rule φ r) z ∂μ) ≤ ∫ z, losses t T z ∂μ) := by
  sorry

end
end OMA.S_mo_58663
