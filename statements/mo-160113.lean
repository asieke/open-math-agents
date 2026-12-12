import Mathlib

/-!
# Norms and distributions

Source: https://mathoverflow.net/questions/160113
Question by alvarezpaiva (CC BY-SA). Credit: @asieke

Use the distributional meaning of the cosine transform. One tests in
the ambient variable v against a smooth compactly supported φ *before*
applying the distribution. This avoids applying it to a nonsmooth
function. Indeed the resulting test on the sphere is smooth. Locally
choose a smoothly varying rotation carrying a fixed pole to ξ and
rotate the variable of integration, so derivatives only hit φ on a
fixed compact set. The proof needs just the values on these tests
and on coordinate functions. Thus we allow any linear functional on
sphere functions, taking an arbitrary algebraic extension from smooth
functions for distributions. No values outside the tests matter.

For Question 1 take m = 0. For Question 2 use the author's final
observation that the positive-part transform is half the sum of
the cosine transform and the linear first moment m. Both questions
reduce to testing whether the cosine transform is represented by a
norm strictly dominating |m| off zero. The criterion uses just one
signed test at a time and finite lists of ordinary linear forms.
-/

namespace OMA.S_mo_160113

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev S (n : ℕ) := ↥(Metric.sphere (0 : V n) 1)
abbrev Functional (n : ℕ) := (S n → ℝ) →ₗ[ℝ] ℝ
abbrev Test (n : ℕ) := {φ : V n → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}

variable {n : ℕ}

noncomputable def kernel (φ : Test n) (ξ : S n) : ℝ :=
  ∫ v, |⟪(ξ : V n), v⟫| * φ.val v

noncomputable def pair (f : V n → ℝ) (φ : Test n) : ℝ :=
  ∫ v, f v * φ.val v

noncomputable def moment (μ : Functional n) (v : V n) : ℝ :=
  μ (fun ξ => ⟪(ξ : V n), v⟫)

def Represents (μ : Functional n) (f : V n → ℝ) : Prop :=
  ∀ φ : Test n, μ (kernel φ) = pair f φ

def Gauge (f : V n → ℝ) : Prop :=
  Continuous f ∧ (∀ x, x ≠ 0 → 0 < f x) ∧
    (∀ x y, f (x + y) ≤ f x + f y) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x

def IsNorm (f : V n → ℝ) : Prop :=
  Gauge f ∧ ∀ x, f (-x) = f x

def PositivePart (μ : Functional n) (g : V n → ℝ) : Prop :=
  ∃ f, Represents μ f ∧ (∀ x, f (-x) = f x) ∧
    ∀ x, g x = (f x + moment μ x) / 2

noncomputable def model (m : V n → ℝ) (c : ℝ) (s : Finset (V n →ₗ[ℝ] ℝ))
    (hs : s.Nonempty) (x : V n) : ℝ :=
  max (|m x| + c * ‖x‖) (s.sup' hs (fun l => |l x|))

def Passes (μ : Functional n) (m : V n → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ (∀ x, |m x| + c * ‖x‖ ≤ C * ‖x‖) ∧
    ∀ (φ : Test n) (ε : ℝ), 0 < ε →
      ∃ (s : Finset (V n →ₗ[ℝ] ℝ)) (hs : s.Nonempty),
        (∀ l ∈ s, ∀ x, |l x| ≤ C * ‖x‖) ∧ μ (kernel φ) < pair (model m c s hs) φ + ε

theorem main :
    (∀ (n : ℕ) (μ : Functional n),
      ((∃ f, IsNorm f ∧ Represents μ f) ↔ Passes μ 0) ∧
      ((∃ g, Gauge g ∧ PositivePart μ g) ↔ Passes μ (moment μ))) ∧
    (∃ g : V 1 → ℝ, Gauge g ∧ ∀ μ, ¬ PositivePart μ g) ∧
    (∀ (n : ℕ) (ν : Measure (S n)) [IsFiniteMeasure ν] (φ : Test n),
      (∫ ξ, kernel φ ξ ∂ν) = pair (fun v => ∫ ξ, |⟪(ξ : V n), v⟫| ∂ν) φ) := by
  sorry

end OMA.S_mo_160113
