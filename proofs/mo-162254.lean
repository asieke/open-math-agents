import OMAStatements.S_mo_162254

open OMA.S_mo_162254

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, jumpX]
  · intro i
    fin_cases i <;> norm_num [terminalV₁, terminalV₂, jumpK₁, jumpK₂, jumpX]
  · norm_num [Fin.sum_univ_two, terminalV₁, jumpK₁, jumpX]
  · norm_num [Fin.sum_univ_two, terminalV₂, jumpK₂, jumpX]
  · intro i
    fin_cases i <;> norm_num [terminalV₁, terminalV₂, jumpK₁, jumpK₂, jumpX]
