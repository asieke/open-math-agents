import OMAStatements.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hnonneg hker hL v hv
  by_contra h
  have hsum : q v + q (J v) ≤ 0 := le_of_not_gt h
  have hqv : q v = 0 := by
    linarith only [hsum, hnonneg v, hnonneg (J v)]
  have hqJv : q (J v) = 0 := by
    linarith only [hsum, hnonneg v, hnonneg (J v)]
  exact hv (hL v ((hker v).mp hqv) ((hker (J v)).mp hqJv))
