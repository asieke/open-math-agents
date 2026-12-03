import OMAStatements.S_mo_231561

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ htwo
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp [htwo]
    linear_combination hu
  · rintro ⟨v, hv⟩
    refine ⟨2 * v + 1, ?_⟩
    linear_combination 4 * hv
