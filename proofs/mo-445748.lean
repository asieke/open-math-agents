import OMAStatements.S_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A inst x y ht hdiv hne
  subst x
  refine ⟨hne, ?_, ?_⟩
  · simpa only [add_assoc] using ht
  · intro hy
    apply hne
    simp [hy]
