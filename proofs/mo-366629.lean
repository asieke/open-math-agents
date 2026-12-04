import OMAStatements.S_mo_366629

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, x u
  have hF (s : ℝ) : HasDerivAt F (x s) s :=
    (hx.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hweight (s : ℝ) : HasDerivAt (fun r => t - r) (-1) s :=
    (hasDerivAt_id' s).const_sub t
  have hweight_cont : Continuous (fun s : ℝ => t - s) :=
    continuous_const.sub continuous_id
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := t) (u' := fun _ => (-1 : ℝ)) (v' := x)
    hweight_cont.continuousOn hF_cont.continuousOn (fun s _ => hweight s) (fun s _ => hF s)
    (continuous_const.intervalIntegrable 0 t) (hx.intervalIntegrable 0 t)
  simpa only [sub_self, zero_mul, F, intervalIntegral.integral_same, mul_zero, sub_zero,
    neg_one_mul, intervalIntegral.integral_neg, zero_sub, neg_neg] using h
