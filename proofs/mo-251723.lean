import OMAStatements.S_mo_251723

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M h1 h2
  have hd := Matrix.det_fin_two M
  have h00 := congrFun (congrFun h1 0) 0
  have h11 := congrFun (congrFun h1 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  have ht : M 0 0 + M 1 1 = 0 := by
    have : (M 0 0 + M 1 1) ^ 2 = 0 := by
      linear_combination h00 + h11 + 2 * (h2 - hd)
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, ht, h2]
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp
    linear_combination h2 - hd - ht
  · rw [Matrix.det_fin_two]
    simp
    linear_combination h2 - hd + ht
