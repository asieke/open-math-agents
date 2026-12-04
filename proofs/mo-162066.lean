import OMAStatements.S_mo_162066

theorem OMA.solution : type_of% @OMA.S_mo_162066.main := by
  intro p q P Q h
  obtain ⟨A, B, hP, hQ⟩ := h
  rw [hP, hQ]
  exact Matrix.trace_mul_comm A B
