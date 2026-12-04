import OMAStatements.S_mo_337663

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · simp only [deriv_const, sub_zero]
    · norm_num [deriv_neg'']
  · intro x y u v _ h
    rw [neg_mul, neg_mul, ← neg_add, h, neg_zero]
  · norm_num
