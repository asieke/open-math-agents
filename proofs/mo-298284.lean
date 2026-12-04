import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  have hpow : HasDerivAt (fun s : ℝ => c ^ s) (Real.log c) 0 := by
    simpa [Real.rpow_zero] using (hasDerivAt_id (0 : ℝ)).const_rpow hc
  constructor
  · simpa only [Real.rpow_zero, mul_one] using hf.fun_mul hpow
  · intro hc_one hf_zero heq
    have hzero : f 0 * Real.log c = 0 :=
      add_left_cancel (heq.trans (add_zero d).symm)
    exact mul_ne_zero hf_zero (Real.log_ne_zero_of_pos_of_ne_one hc hc_one) hzero
