import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hf
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_map, ← h,
      QuotientGroup.map_mk'_self]
  · exact QuotientGroup.map_surjective_of_surjective K L f hf h.le
