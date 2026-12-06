import OMAStatements.S_mo_39936

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply CategoryTheory.Iso.ext
  have := p.epi
  rw [← CategoryTheory.cancel_epi p.quotient]
  rw [he', he]
