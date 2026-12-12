import Mathlib

/-!
# Derivatives and quasiconformality of a Poisson average on the bidisk

Source: https://mathoverflow.net/questions/71455
Question by Analysis Now. Credit: @asieke

Use angles in radians. The boundary map sends exp(it) to exp(i h(t)).
A strictly increasing lift of degree one defines an orientation-preserving circle
homeomorphism. The witnesses below are real-analytic diffeomorphisms, so in particular
they satisfy the smoothness, bi-Lipschitz and quasisymmetry conditions in the question.

Questions 1–3 ask whether boundary regularity suffices for the indicated conclusions
on the partial derivatives. For each order we exhibit an antiholomorphic partial in w
that vanishes on the diagonal (so either variable can be held fixed) and a pure z
partial with the exact integrability threshold k p < 3. This excludes essential
boundedness and even continuous extension. The z slices in this example are
holomorphic, so ordinary complex differentiation computes ∂/∂z.

For question 4 we answer both the possibility and the guarantee readings. In the
positive example the map is bi-Lipschitz onto the disk for each fixed z, which
implies quasiconformality by the metric definition. For every prescribed z there
is also an analytic diffeomorphism giving a noninjective map.
-/

namespace OMA.S_mo_71455

open Complex MeasureTheory Metric Real Set
open scoped ComplexConjugate ENNReal

/-- Open unit disk. -/
def disk : Set ℂ := ball 0 1

/-- An analytic degree-one lift with everywhere positive derivative. -/
def RegularLift (h : ℝ → ℝ) : Prop :=
  StrictMono h ∧ (∀ t, h (t + 2 * π) = h t + 2 * π) ∧
    (∀ t, AnalyticAt ℝ h t) ∧ ∀ t, 0 < deriv h t

/-- Poisson extension of the transformed boundary data in angular coordinates. -/
noncomputable def G (h : ℝ → ℝ) (z w : ℂ) : ℂ :=
  (2 * π)⁻¹ • ∫ t in 0..2 * π, poissonKernel 0 z (circleMap 0 1 t) •
    ((circleMap 0 1 (h t) - w) / (1 - conj w * circleMap 0 1 (h t)))

/-- Wirtinger derivative with respect to the conjugate variable. -/
noncomputable def dbar (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (fderiv ℝ f w 1 + I * fderiv ℝ f w I) / 2

/-- The pure z partial on slices holomorphic in z. -/
noncomputable def dz (k : ℕ) (h : ℝ → ℝ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv k (fun z => G h z p.2) p.1

/-- Global two-sided Lipschitz inequalities and surjectivity on the disk. -/
def BiLipDisk (F : ℂ → ℂ) : Prop :=
  F '' disk = disk ∧ ∃ L : ℝ, 0 < L ∧ ∀ u ∈ disk, ∀ v ∈ disk,
    dist (F u) (F v) ≤ L * dist u v ∧ dist u v ≤ L * dist (F u) (F v)

theorem main :
    (∃ h : ℝ → ℝ, RegularLift h ∧
      (∀ w ∈ disk, DifferentiableOn ℂ (fun z => G h z w) disk) ∧
      (∀ k : ℕ, 0 < k →
        (∀ z ∈ disk, (dbar^[k] (G h z)) z = 0) ∧
        (∀ p : ℝ, 1 ≤ p → (MemLp (dz k h) (ENNReal.ofReal p)
          (volume.restrict (disk ×ˢ disk)) ↔ (k : ℝ) * p < 3)) ∧
        ¬ MemLp (dz k h) ∞ (volume.restrict (disk ×ˢ disk)) ∧
        ¬ ∃ F : ℂ × ℂ → ℂ, ContinuousOn F (closure (disk ×ˢ disk)) ∧
          EqOn F (dz k h) (disk ×ˢ disk)) ∧
      (∀ z ∈ disk, BiLipDisk (G h z))) ∧
    (∀ z ∈ disk, ∃ h : ℝ → ℝ, RegularLift h ∧ ¬ InjOn (G h z) disk) := by
  sorry

end OMA.S_mo_71455
