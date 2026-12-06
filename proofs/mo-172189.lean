import OMAStatements.S_mo_172189

theorem OMA.solution : type_of% @OMA.S_mo_172189.main := by
  intro E F _ _ _ _ _ _ g hg
  exact g.continuous_of_isClosed_graph hg
