import OMAStatements.S_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd_pos hdr
  have hd : d ≠ 0 := ne_of_gt hd_pos
  have hr : r ≠ 0 := ne_of_gt (hd_pos.trans hdr)
  have hquot : HasDerivAt (fun s : ℝ => s / d) (1 / d) r :=
    (hasDerivAt_id' r).div_const d
  have hscale : (1 / d) / (r / d) / (2 * Real.pi) = 1 / (2 * Real.pi * r) := by
    rw [div_div_div_cancel_right₀ hd, div_div, mul_comm r]
  simpa only [hscale] using (hquot.log (div_ne_zero hr hd)).div_const (2 * Real.pi)
