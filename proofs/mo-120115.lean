import OMAStatements.S_mo_120115

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioc]
    norm_num
  · calc
      (∫ t : ℝ in Ioi (1 : ℝ), 1 / t ^ 2) = ∫ t : ℝ in Ioi (1 : ℝ), t ^ (-2 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht_pos : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
        change 1 / t ^ (2 : ℕ) = t ^ (-2 : ℝ)
        rw [Real.rpow_neg ht_pos.le (2 : ℝ), Real.rpow_two, one_div]
      _ = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one,
          Real.one_rpow]
        norm_num
