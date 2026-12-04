import OMAStatements.S_mo_184898

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    rw [mul_neg]
    omega
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by ring⟩
