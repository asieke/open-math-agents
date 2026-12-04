import OMAStatements.S_mo_217830

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have hsign : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    simp [pow_add, pow_mul]
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hsign, neg_one_mul] at hdet
  linarith only [hdet]
