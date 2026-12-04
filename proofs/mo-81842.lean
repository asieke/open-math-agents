import OMAStatements.S_mo_81842

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w _ hbounds hw hdamped
  constructor
  · rw [← integral_const_mul]
    apply integral_mono_ae (hw.const_mul _) hdamped
    filter_upwards [hbounds] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp_of_le (neg_le_neg hx.2.1)) hx.2.2
  · apply integral_mono_ae hdamped hw
    filter_upwards [hbounds] with x hx
    have hexp : Real.exp (-a x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hx.2.2
