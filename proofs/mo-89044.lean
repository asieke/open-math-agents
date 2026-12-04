import OMAStatements.S_mo_89044

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  let c : ℝ := 1 / Real.sqrt 2
  change deriv (deriv (fun x => c / Real.cosh x)) 0 + (c / Real.cosh 0) ^ 3 ≠
    c / Real.cosh 0
  have hFirst : deriv (fun x => c / Real.cosh x) =
      fun x => (-c) * Real.sinh x / (Real.cosh x) ^ 2 := by
    funext x
    simpa only [zero_mul, zero_sub, neg_mul] using
      ((hasDerivAt_const x c).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').deriv
  have hDenom : HasDerivAt (fun x => (Real.cosh x) ^ 2) 0 0 := by
    simpa only [Real.sinh_zero, mul_zero] using (Real.hasDerivAt_cosh 0).fun_pow 2
  have hSecond : deriv (fun x => (-c) * Real.sinh x / (Real.cosh x) ^ 2) 0 = -c := by
    simpa only [Real.cosh_zero, one_pow, mul_one, mul_zero, sub_zero, div_one] using
      (((Real.hasDerivAt_sinh 0).const_mul (-c)).fun_div hDenom
        (pow_ne_zero 2 (Real.cosh_pos 0).ne')).deriv
  rw [hFirst, hSecond, Real.cosh_zero, div_one]
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hcSq : c ^ 2 = 1 / 2 := by
    dsimp [c]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcCube : c ^ 3 = c / 2 := by
    rw [pow_succ, hcSq]
    ring
  rw [hcCube]
  linarith
