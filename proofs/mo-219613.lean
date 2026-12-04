import OMAStatements.S_mo_219613

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hCard H hIndex
  rcases (Subgroup.normal_of_index_eq_two hIndex).eq_bot_or_eq_top with rfl | rfl
  · exact hCard (Subgroup.index_bot.symm.trans hIndex)
  · simp at hIndex
