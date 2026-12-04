import OMAStatements.S_mo_430877

theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  constructor
  · intro t
    exact ⟨Real.cos_sq_add_sin_sq t, Real.hasDerivAt_cos t, Real.hasDerivAt_sin t⟩
  · have speed_eq_one (t : ℝ) : Real.sqrt ((-Real.sin t) ^ 2 + (Real.cos t) ^ 2) = 1 := by
      rw [neg_sq, add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    simp only [speed_eq_one, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
