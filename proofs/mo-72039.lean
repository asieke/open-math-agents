import OMAStatements.S_mo_72039

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hd : z - (1 - u) / t ≠ 0 := by
    intro hzero
    exact ht (by simpa [hzero] using h)
  have hmul : t * (z - (1 - u) / t) = -1 := by
    apply (eq_div_iff hd).mp
    simpa [div_eq_mul_inv] using h
  have hcancel : t * ((1 - u) / t) = 1 - u := by
    rw [mul_comm t, div_mul_cancel₀ _ ht]
  rw [mul_sub, hcancel] at hmul
  have htz : t * z = -u := by
    linear_combination hmul
  apply (eq_div_iff hz).2
  rw [pow_two, mul_assoc, htz, mul_neg]
