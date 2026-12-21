import OMAStatements.S_mo_200554

theorem OMA.solution : type_of% @OMA.S_mo_200554.main := by
  intro X Sol SolClosed T u hT hu hbound hext hno M
  by_contra h
  push_neg at h
  exact hno (hext T u hT (hbound T u hT hu ⟨M, h⟩))
