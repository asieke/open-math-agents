import OMAStatements.S_mo_56400

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  refine ⟨C + 1, hL, ?_, ?_⟩
  · simp [intervalIntegral.integral_const, smul_eq_mul]
  · have hratio : C / (C + 1) < 1 :=
      (div_lt_one hL).2 (lt_add_of_pos_right C zero_lt_one)
    simpa only [one_mul] using mul_lt_mul_of_pos_right hratio (Real.sqrt_pos.2 hL)
