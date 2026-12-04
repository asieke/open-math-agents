import OMAStatements.S_mo_270683

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hxy ha_pos) 1
  · intro x hx
    have hax : a ≤ a * x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx ha_pos.le
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith [Real.sqrt_nonneg x]
  · have h : Tendsto (fun x : ℝ => a - x⁻¹) atTop (nhds a) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := a) (f := atTop)).sub tendsto_inv_atTop_zero
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
    change a - x⁻¹ = (a * x - 1) / x
    rw [sub_div, mul_div_cancel_right₀ a hx_ne, one_div]
