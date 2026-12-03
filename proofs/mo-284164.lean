import OMAStatements.S_mo_284164

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [pow_two]
  exact (Fintype.sum_mul_sum x x).symm
