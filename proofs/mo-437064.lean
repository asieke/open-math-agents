import OMAStatements.S_mo_437064

open Set MeasureTheory ProbabilityTheory
open OMA.S_mo_437064 (cdf)
open scoped ENNReal NNReal

lemma OMA.gaussianPDF_complete_square (v : ℝ≥0) (hv : v ≠ 0) (d x : ℝ) :
    gaussianPDF 0 v x * gaussianPDF 0 v (x + d) =
      gaussianPDF 0 (2 * v) d * gaussianPDF (-d / 2) (v / 2) x := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 (2 * v) d)]
  apply congrArg ENNReal.ofReal
  have hv_real : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  conv_lhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv_rev]
  conv_rhs => rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_inv_rev]
  congr 1
  · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply congrArg (fun t : ℝ => (Real.sqrt t)⁻¹)
    ring
  · apply congrArg Real.exp
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_437064.main := by
  intro v hv r d ν C f
  have hcdf : Monotone (cdf v) := fun _ _ hab => measure_mono (Iic_subset_Iic.mpr hab)
  have hf : Measurable f := (hcdf.measurable.comp (measurable_id.add_const d)).pow_const r
  have hf_le_one (x : ℝ) : f x ≤ 1 :=
    pow_le_one₀ zero_le (prob_le_one (μ := gaussianReal 0 v))
  have hpdf := measurable_gaussianPDF (-d / 2) (v / 2)
  have hν : ν = volume.withDensity (gaussianPDF (-d / 2) (v / 2)) :=
    gaussianReal_of_var_ne_zero _ (div_ne_zero hv (by norm_num))
  have hconv : OMA.S_mo_437064.convolution v r d = C * (∫⁻ x, f x ∂ν) := by
    calc
      OMA.S_mo_437064.convolution v r d =
          ∫⁻ x : ℝ, C * (gaussianPDF (-d / 2) (v / 2) x * f x) := by
        unfold OMA.S_mo_437064.convolution
        apply lintegral_congr
        intro x
        calc
          _ = (r + 1 : ℕ) * (gaussianPDF 0 v x * gaussianPDF 0 v (x + d)) * f x := by
            dsimp only [f]
            ac_rfl
          _ = _ := by
            rw [OMA.gaussianPDF_complete_square v hv d x]
            dsimp only [C]
            ac_rfl
      _ = C * (∫⁻ x, f x ∂ν) := by
        rw [lintegral_const_mul C (hpdf.fun_mul hf), hν,
          lintegral_withDensity_eq_lintegral_mul _ hpdf hf]
        simp only [Pi.mul_apply]
  refine ⟨hconv, ?_⟩
  intro S hS
  rw [hconv]
  refine ⟨mul_le_mul_right (setLIntegral_le_lintegral S f) C, ?_⟩
  have htail : (∫⁻ x in Sᶜ, f x ∂ν) ≤ ν Sᶜ := by
    calc
      _ ≤ ∫⁻ _ in Sᶜ, (1 : ℝ≥0∞) ∂ν := lintegral_mono hf_le_one
      _ = ν Sᶜ := by rw [setLIntegral_const, one_mul]
  rw [← lintegral_add_compl f hS, mul_add]
  exact add_le_add_right (mul_le_mul_right htail C) _
