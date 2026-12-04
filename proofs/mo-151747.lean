import OMAStatements.S_mo_151747

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c hc0 hc1 hc2 hc3
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising,
    Finset.sum_range_succ, Finset.sum_range_zero,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num
  field_simp [hc0, hc1, hc2, hc3]
  dsimp only [c]
  ring
