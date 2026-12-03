import OMAStatements.S_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx, equations⟩
    rcases hx with rfl | rfl
    · left
      simpa using equations
    · right
      simpa using equations
  · rintro (atZero | atOne)
    · refine ⟨0, Or.inl rfl, ?_⟩
      simpa using atZero
    · refine ⟨1, Or.inr rfl, ?_⟩
      simpa using atOne
