import OMAStatements.S_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  constructor
  · rw [Matrix.det_fin_one, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, OMA.S_mo_301361.boundary]
    decide +kernel
  · rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
    decide +kernel
