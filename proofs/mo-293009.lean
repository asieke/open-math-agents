import OMAStatements.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V
  intros
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative (k := ℂ) (A := A) (V := V)
