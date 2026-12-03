import OMAStatements.S_mo_212236

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have hzero : f 0 = 0 := by
    simpa using hh 0 le_rfl x
  have hconc := hc.2
  have hmid := hconc (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_neg, add_neg_cancel, hzero, smul_eq_mul] at hmid
  linarith [hn x, hn (-x)]
