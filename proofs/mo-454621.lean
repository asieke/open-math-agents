import OMAStatements.S_mo_454621

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  change 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧
    Real.sqrt 2 - 1 = 1 / (2 + (Real.sqrt 2 - 1)) ∧
    1 + (Real.sqrt 2 - 1) = Real.sqrt 2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt : 1 < Real.sqrt 2 := by nlinarith
  have hgt : Real.sqrt 2 < 2 := by nlinarith
  have hden : 0 < 2 + (Real.sqrt 2 - 1) := by linarith
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  exact (eq_div_iff (ne_of_gt hden)).2 (by nlinarith only [hsq])
