import OMAStatements.S_mo_260021

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have hsquare (x : ℝ) : -g * x^2 + 2 * a * x = a^2 / g + -g * (x - a / g)^2 := by
    field_simp [ne_of_gt hg]
    ring
  calc
    _ = ∫ x in -r..r, Real.exp (a^2 / g) * Real.exp (-g * (x - a / g)^2) := by
      simp only [hsquare, Real.exp_add]
    _ = _ := intervalIntegral.integral_const_mul _ _
