import OMAStatements.S_mo_435891

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  open PowerSeries in
  constructor
  · ext n
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff]
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul, map_sub, coeff_one]
      simp [Nat.factorial_succ]
      ring
  · ext n
    rcases n with _ | n
    · simp [coeff_zero_eq_constantCoeff]
    · have h2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat (C : ℚ →+* PowerSeries ℚ) 2).symm
      rw [h2, mul_comm (C (2 : ℚ)) X, mul_assoc, coeff_succ_X_mul, coeff_C_mul, map_sub,
        coeff_one, coeff_rescale, coeff_mk]
      simp
      have h4 : (4 : ℚ) ^ n = 2 ^ (n * 2) := by
        rw [mul_comm, pow_mul]; norm_num
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      rw [this, h4]
      ring
