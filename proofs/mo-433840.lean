import OMAStatements.S_mo_433840

theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  constructor
  · simp
  · intro b hb h
    have hstar : star b ≠ 0 := star_ne_zero.mpr hb
    have hprod : b * star b ≠ 0 := mul_ne_zero hb hstar
    rw [← mul_inv] at h
    have heq : (1 : ℂ) = -(b * star b) := by
      calc
        1 = (b * star b) * (b * star b)⁻¹ := (mul_inv_cancel₀ hprod).symm
        _ = -(b * star b) := by rw [h, mul_neg_one]
    rw [Complex.star_def, Complex.mul_conj] at heq
    have hre : (1 : ℝ) = -Complex.normSq b := by
      simpa using congrArg Complex.re heq
    linarith [Complex.normSq_nonneg b]
