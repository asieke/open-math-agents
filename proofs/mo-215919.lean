import OMAStatements.S_mo_215919

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  refine ⟨by norm_num, ?_⟩
  intro a ha
  have cases_a : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases cases_a with rfl | rfl | rfl | rfl | rfl <;> decide
