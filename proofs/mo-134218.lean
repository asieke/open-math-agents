import OMAStatements.S_mo_134218

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨?_, continuous_abs, not_differentiableAt_abs_zero⟩
  intro x
  simpa only [abs_abs, one_mul] using
    mul_le_mul_of_nonneg_right (Real.one_le_exp (abs_nonneg x)) (abs_nonneg x)
