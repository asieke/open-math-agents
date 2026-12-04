import OMAStatements.S_mo_111344

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  have hdet : Matrix.det (A.transpose * A) = (Matrix.det A) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, pow_two]
  refine ⟨hdet, ?_⟩
  rw [hdet, pow_two]
  constructor
  · intro h hzero
    exact h (by rw [hzero, zero_mul])
  · intro h
    exact mul_ne_zero h h
