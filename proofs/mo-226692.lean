import OMAStatements.S_mo_226692

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  exact ⟨Subgroup.index_dvd_of_le h, Subgroup.index_antitone h⟩
