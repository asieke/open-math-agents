import OMAStatements.S_mo_209900

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hD hF hUniform
  have hAbs : HasDerivAt (abs : ℝ → ℝ) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOnFilter (f := F) hUniform
      (Filter.Eventually.of_forall fun p => hD p.1 p.2)
      (Filter.Eventually.of_forall hF)
  exact not_differentiableAt_abs_zero hAbs.differentiableAt
