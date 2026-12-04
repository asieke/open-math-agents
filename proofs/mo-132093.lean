import OMAStatements.S_mo_132093

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  constructor
  · intro x0 x1 y0 y1
    ring
  · intro a b c d h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using h 1 0 1 0
    · simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using h 1 0 0 1
    · simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using h 0 1 1 0
    · simpa only [mul_one, mul_zero, zero_mul, add_zero, zero_add] using h 0 1 0 1
