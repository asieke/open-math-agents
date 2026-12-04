import OMAStatements.S_mo_118616

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  simpa only [mul_comm] using h g⁻¹
