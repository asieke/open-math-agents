import OMAStatements.S_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    unfold OMA.S_mo_217990.flux3 OMA.S_mo_217990.fluxThreeHalves
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, if_pos (mul_nonneg hx hx), Real.sqrt_mul_self hx]
    · have hx' : x < 0 := lt_of_not_ge hx
      have hneg : -(x * x) < 0 := neg_lt_zero.mpr (mul_pos_of_neg_of_neg hx' hx')
      rw [abs_of_neg hx', mul_neg, if_neg (not_le_of_gt hneg), neg_neg,
        Real.sqrt_mul_self_eq_abs, abs_of_neg hx', neg_neg]
  · intro y
    unfold OMA.S_mo_217990.flux3 OMA.S_mo_217990.fluxThreeHalves
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · have hy' : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hy))
      rw [if_neg hy, abs_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg (-y))),
        neg_neg, neg_mul, Real.mul_self_sqrt hy', neg_neg]
