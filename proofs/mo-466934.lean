import OMAStatements.S_mo_466934

theorem OMA.solution : type_of% @OMA.S_mo_466934.main := by
  intro s r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = (Real.cos r)^2 * ((Real.cos s)^2 + (Real.sin s)^2) + (Real.sin r)^2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.cos_sq_add_sin_sq]
  · calc
      _ = (Real.cos r)^2 * ((Real.cos s)^2 + (Real.sin s)^2) := by ring
      _ = (Real.cos r)^2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · calc
      _ = (Real.sin r)^2 * ((Real.cos s)^2 + (Real.sin s)^2) + (Real.cos r)^2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  · ring
  · simpa only [mul_neg, neg_mul] using (Real.hasDerivAt_cos s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_sin s).const_mul (Real.cos r)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.cos s)
  · exact (Real.hasDerivAt_cos r).mul_const (Real.sin s)
  · exact Real.hasDerivAt_sin r
