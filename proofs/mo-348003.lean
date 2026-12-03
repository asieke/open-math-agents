import OMAStatements.S_mo_348003

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  constructor
  · norm_num [Real.sqrt_one]
  · intro m
    have h : (fun n : ℕ => m (n + 1) * (0 : ℝ) ^ (n + 1)) = fun _ => 0 := by
      funext n
      rw [zero_pow (Nat.succ_ne_zero n), mul_zero]
    rw [h, tsum_zero]
