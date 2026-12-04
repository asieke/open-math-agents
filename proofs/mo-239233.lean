import OMAStatements.S_mo_239233

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    constructor
    · linear_combination (1 / 4 : ℝ) * hr
    · ring
  · intro x
    fin_cases x <;> decide
  · decide
  · intro x
    fin_cases x <;> decide
