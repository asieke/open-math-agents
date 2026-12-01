import OMAReductions.R_mo_499750_R2_H2_R1

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hpow : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 5 = 32 by norm_num] using
      Real.log_pow 2 5
  have hden : 1 ≤ Real.log a - 11/10 := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 32) ha, Real.log_two_gt_d9]
  have hdiff : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [sub_div, div_self ha0.ne', ← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  apply (div_le_div_iff₀ (by linarith : 0 < Real.log a - 11/10)
    (by linarith : 0 < Real.log b - 11/10)).mpr
  nlinarith [(le_div_iff₀ ha0).mp hdiff,
    mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hden)]
