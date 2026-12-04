import OMAStatements.S_mo_424176

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  refine ⟨?_, Real.sin_periodic⟩
  intro x
  have hsum : 0 < c + Real.sin x := by
    linarith [Real.neg_one_le_sin x]
  refine ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x,
    mul_pos hsum (Real.exp_pos _), ?_⟩
  have hexp : Real.exp (-Real.sin x) * Real.exp (Real.sin x) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [mul_assoc, hexp, mul_one]
  ring
