import OMAStatements.S_mo_125500
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Real MeasureTheory

lemma mo125500_h (a : ℝ) :
    Integrable (fun x : ℝ => x * exp (-2 * (x - a) ^ 2)) ∧
      ∫ x : ℝ, x * exp (-2 * (x - a) ^ 2) = a * √(π / 2) := by
  have hI : Integrable (fun y : ℝ => y * exp (-2 * y ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have hG : Integrable (fun y : ℝ => exp (-2 * y ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
  have hint : Integrable (fun y : ℝ => (y + a) * exp (-2 * y ^ 2)) volume := by
    have := hI.add (hG.const_mul a)
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring
  constructor
  · exact hint.comp_sub_right a |>.congr (Filter.Eventually.of_forall fun y => by simp)
  · have h0 : ∫ y : ℝ, y * exp (-2 * y ^ 2) = 0 := by
      have h : ∫ y : ℝ, (-y) * exp (-2 * (-y) ^ 2) = ∫ y : ℝ, y * exp (-2 * y ^ 2) :=
        integral_neg_eq_self (fun y : ℝ => y * exp (-2 * y ^ 2)) volume
      have h2 : ∫ y : ℝ, (-y) * exp (-2 * (-y) ^ 2) = -∫ y : ℝ, y * exp (-2 * y ^ 2) := by
        rw [← integral_neg]; congr 1; ext y; rw [neg_sq]; ring
      linarith
    have h1 := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => (y + a) * exp (-2 * y ^ 2)) a
    simp only [sub_add_cancel] at h1
    rw [h1]
    have : (fun y : ℝ => (y + a) * exp (-2 * y ^ 2)) =
        fun y => y * exp (-2 * y ^ 2) + a * exp (-2 * y ^ 2) := by
      ext y; ring
    rw [this, integral_add hI (hG.const_mul a), integral_const_mul, h0, integral_gaussian]
    ring

lemma mo125500_g (l : ℝ) (x : ℝ) :
    sinh (2 * l * x) * x * exp (-2 * x ^ 2) =
      exp (l ^ 2 / 2) / 2 *
        (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-l / 2)) ^ 2)) := by
  have e1 : exp (-2 * (x - l / 2) ^ 2) =
      exp (-2 * x ^ 2) * exp (2 * l * x) * exp (-(l ^ 2 / 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (-2 * (x - (-l / 2)) ^ 2) =
      exp (-2 * x ^ 2) * exp (-(2 * l * x)) * exp (-(l ^ 2 / 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e3 : exp (l ^ 2 / 2) * exp (-(l ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
  rw [e1, e2, sinh_eq]
  have : exp (l ^ 2 / 2) / 2 * (x * (exp (-2 * x ^ 2) * exp (2 * l * x) * exp (-(l ^ 2 / 2))) -
      x * (exp (-2 * x ^ 2) * exp (-(2 * l * x)) * exp (-(l ^ 2 / 2)))) =
      (exp (l ^ 2 / 2) * exp (-(l ^ 2 / 2))) *
        (x * exp (-2 * x ^ 2) * (exp (2 * l * x) - exp (-(2 * l * x))) / 2) := by ring
  rw [this, e3]; ring

theorem OMA.solution : type_of% @OMA.S_mo_125500.main := by
  intro l hl
  have hC : ∀ x, OMA.S_mo_125500.f l x =
      (4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2)) *
        (sinh (2 * l * x) * x * exp (-2 * x ^ 2)) := by
    intro x; unfold OMA.S_mo_125500.f; ring
  set C := 4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) with hCdef
  have hCpos : 0 < C := by positivity
  set g : ℝ → ℝ := fun x => sinh (2 * l * x) * x * exp (-2 * x ^ 2) with hg
  have hgeq : g = fun x => exp (l ^ 2 / 2) / 2 *
      (x * exp (-2 * (x - l / 2) ^ 2) - x * exp (-2 * (x - (-l / 2)) ^ 2)) := by
    ext x; exact mo125500_g l x
  have hgint : Integrable g := by
    rw [hgeq]
    exact ((mo125500_h (l/2)).1.sub (mo125500_h (-l/2)).1).const_mul _
  have hgint' : ∫ x, g x = exp (l ^ 2 / 2) / 2 * (l * √(π / 2)) := by
    rw [hgeq, integral_const_mul, integral_sub (mo125500_h (l/2)).1 (mo125500_h (-l/2)).1,
      (mo125500_h (l/2)).2, (mo125500_h (-l/2)).2]
    ring
  have hev : ∀ x, g |x| = g x := by
    intro x
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; simp only [hg]; rw [mul_neg, mul_neg, sinh_neg]; simp
  have hhalf : ∫ x in Set.Ioi (0:ℝ), g x = exp (l ^ 2 / 2) / 4 * (l * √(π / 2)) := by
    have := integral_comp_abs (f := g)
    simp only [hev] at this
    rw [hgint'] at this
    linarith
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [hC]
    have : 0 < sinh (2 * l * x) := sinh_pos_iff.mpr (by positivity)
    positivity
  · have : OMA.S_mo_125500.f l = fun x => C * g x := by ext x; exact hC x
    rw [this]; exact (hgint.const_mul C).integrableOn
  · have : OMA.S_mo_125500.f l = fun x => C * g x := by ext x; exact hC x
    rw [this, integral_const_mul, hhalf, hCdef]
    have h2 : √(π / 2) = √π / √2 := Real.sqrt_div' _ (by norm_num)
    have hp : 0 < √π := by positivity
    have h3 : 0 < √2 := by positivity
    have e3 : exp (-(1 / 2) * l ^ 2) * exp (l ^ 2 / 2) = 1 := by
      rw [← exp_add]; rw [show -(1 / 2) * l ^ 2 + l ^ 2 / 2 = 0 by ring]; simp
    rw [h2]
    field_simp
    simp only [neg_div] at *
    rw [← exp_add]; simp
