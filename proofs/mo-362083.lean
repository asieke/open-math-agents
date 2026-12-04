import OMAStatements.S_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have hhalf : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    simp only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hfactor : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [hhalf, show -(2 : ℝ) * (1 / 2 - 1) = 1 by norm_num]
  refine ⟨hhalf, hfactor, ?_⟩
  rw [hfactor, ← Real.exp_add, show (-1 : ℝ) + 1 = 0 by norm_num, Real.exp_zero]
  exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))
