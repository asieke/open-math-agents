import OMAStatements.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hωpos hηpos hωinv hηinv
  constructor
  · intro e f h
    rcases h with he | hf
    · by_cases hf : f = 0
      · simpa [hf] using hωpos e he
      · exact add_pos (hωpos e he) (hηpos f hf)
    · by_cases he : e = 0
      · simpa [he] using hηpos f hf
      · exact add_pos (hωpos e he) (hηpos f hf)
  · intro e₁ e₂ f₁ f₂
    rw [hωinv e₁ e₂, hηinv f₁ f₂]
