import OMAStatements.S_mo_180380

theorem OMA.solution : type_of% @OMA.S_mo_180380.main := by
  intro a T o
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro ε t
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
    have hphase : HasDerivAt (fun s : ℝ => a*s + ε*(T*s^2/2 - s^3/3))
        (a + ε*t*(T-t)) t := by
      have hquad := ((hid.fun_pow 2).const_mul T).div_const 2
      have hcubic := (hid.fun_pow 3).div_const 3
      refine ((hasDerivAt_const_mul a).add ((hquad.sub hcubic).const_mul ε)).congr_deriv ?_
      norm_num
      ring
    exact hphase.exp.congr_deriv (mul_comm _ _)
  · intro ε
    simp
  · have hid : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
    have hphase : HasDerivAt (fun ε : ℝ => a*T + ε*(T*T^2/2 - T^3/3))
        (T^3/6) 0 := by
      refine ((hid.mul_const (T*T^2/2 - T^3/3)).const_add (a*T)).congr_deriv ?_
      ring
    refine (hphase.exp.const_mul o).congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
