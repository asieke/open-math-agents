import OMAStatements.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A inst x y
  constructor
  · constructor
    · intro h
      exact (congrArg Prod.snd h).symm
    · intro h
      rw [h, neg_neg]
  · constructor
    · simp only [neg_neg]
    · intro a b h
      exact congrArg Prod.fst h
