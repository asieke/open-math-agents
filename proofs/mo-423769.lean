import OMAStatements.S_mo_423769

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : j ≤ i
  · simp only [if_pos h, div_mul_eq_mul_div₀, mul_div_assoc]
  · simp only [if_neg h, zero_mul, mul_zero]
