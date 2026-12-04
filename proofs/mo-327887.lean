import OMAStatements.S_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have hSecond : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 + y| / 4)) 1 := by
    have hSmooth : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-(1 + y) / 4)) 1 := by
      fun_prop
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 1 by norm_num)] with y hy
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 + y)]
  have hFirst : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 - y| / 4)) 1 := by
    have hSub : DifferentiableAt ℝ
        (fun y : ℝ => OMA.S_mo_327887.displayed y - Real.exp (-|1 + y| / 4)) 1 :=
      h.sub hSecond
    simpa only [OMA.S_mo_327887.displayed, add_sub_cancel_right] using hSub
  have hLog := hFirst.log (Real.exp_ne_zero _)
  have hScaled :
      (fun y : ℝ => -4 * Real.log (Real.exp (-|1 - y| / 4))) = (fun y : ℝ => |1 - y|) := by
    funext y
    rw [Real.log_exp]
    ring
  have hAbs : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) 1 := by
    rw [← hScaled]
    exact hLog.const_mul (-4 : ℝ)
  have hReflect : DifferentiableAt ℝ (fun y : ℝ => 1 - y) 0 := by
    fun_prop
  have hAbsAt : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) ((fun y : ℝ => 1 - y) 0) := by
    simpa only [sub_zero] using hAbs
  have hCompose := hAbsAt.comp 0 hReflect
  change DifferentiableAt ℝ (fun y : ℝ => |1 - (1 - y)|) 0 at hCompose
  exact not_differentiableAt_abs_zero (by simpa only [sub_sub_cancel] using hCompose)
