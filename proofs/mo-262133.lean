import OMAStatements.S_mo_262133

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  constructor
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ t hN'
  · ring
