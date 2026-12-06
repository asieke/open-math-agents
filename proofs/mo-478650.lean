import OMAStatements.S_mo_478650
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, hμ⟩
  have h0 := hμ 0 le_rfl
  have h2 := hμ 2 (by norm_num)
  have hf : IntegrableOn (fun y : ℝ => Real.exp (-y ^ 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi (0:ℝ))
    simpa using this
  have hg' : IntegrableOn (fun y : ℝ => Real.exp (-2 * y - y ^ 2)) (Ioi 0) := by
    refine Integrable.mono' hf.integrable ?_ ?_
    · exact (by fun_prop : Continuous fun y : ℝ => Real.exp (-2 * y - y ^ 2)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
      have : (0:ℝ) < y := hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith)
  have e0 : ∀ y : ℝ, Real.exp (-(0 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2) = Real.exp (-y ^ 2) := by
    intro y; rw [← Real.exp_add]; congr 1; ring
  have e2 : ∀ y : ℝ, Real.exp (-(2 + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)
      = Real.exp (-2) * Real.exp (-2 * y - y ^ 2) := by
    intro y; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [e0] at h0
  simp only [e2] at h2
  have hμ0 : μ = ∫ y in Ioi (0:ℝ), Real.exp (-y ^ 2) := by
    rw [h0]; simp
  have hlt : ∫ y in Ioi (0:ℝ), Real.exp (-2 * y - y ^ 2)
      < ∫ y in Ioi (0:ℝ), Real.exp (-y ^ 2) := by
    have hd : 0 < ∫ y in Ioi (0:ℝ), (Real.exp (-y ^ 2) - Real.exp (-2 * y - y ^ 2)) := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioi (0:ℝ) ⊆ Function.support (fun y : ℝ => Real.exp (-y ^ 2) - Real.exp (-2 * y - y ^ 2)) := by
          intro y hy
          have : (0:ℝ) < y := hy
          simp only [Function.mem_support, ne_eq, sub_eq_zero, Real.exp_eq_exp]
          intro h
          nlinarith
        refine lt_of_lt_of_le ?_ (measure_mono hsub)
        rw [Measure.restrict_apply_self]
        simp
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
        have : (0:ℝ) < y := hy
        simp only [Pi.zero_apply, sub_nonneg]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · exact hf.sub hg'
    rw [integral_sub hf hg'] at hd
    linarith
  rw [integral_const_mul] at h2
  have : Real.exp (-2 ^ 2 / 2) = Real.exp (-2) := by norm_num
  rw [this] at h2
  have h3 : ∫ y in Ioi (0:ℝ), Real.exp (-2 * y - y ^ 2) = μ := by
    have := Real.exp_pos (-2)
    have h4 : Real.exp (-2) * (∫ y in Ioi (0:ℝ), Real.exp (-2 * y - y ^ 2)) = Real.exp (-2) * μ := by
      rw [h2]; ring
    exact mul_left_cancel₀ this.ne' h4
  linarith
