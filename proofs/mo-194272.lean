import OMAStatements.S_mo_194272

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  constructor
  · intro v hv
    rcases le_total 0 v with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hv)
    · rw [abs_of_nonpos h] at hv
      right
      omega
  · intro a b
    rw [Real.volume_Icc]
    rcases le_total (-a) b with h | h
    · have hsum : 0 ≤ a + b := by linarith
      rw [min_eq_left h, max_eq_right h, abs_of_nonneg hsum, sub_neg_eq_add, add_comm b a]
    · have hsum : a + b ≤ 0 := by linarith
      rw [min_eq_right h, max_eq_left h, abs_of_nonpos hsum]
      congr 1
      ring
