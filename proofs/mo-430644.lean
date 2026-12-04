import OMAStatements.S_mo_430644

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring
