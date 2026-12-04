import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u a r h
  have hcosh := Real.cosh_pos u
  have ha : 0 < a := one_div_pos.mpr (pow_pos hcosh 2)
  have hr : 0 < r := mul_pos ha hcosh
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · have hcosh_sq : 1 + Real.sinh u ^ 2 = Real.cosh u ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq u]
    have ha_mul : a * Real.cosh u ^ 2 = 1 :=
      one_div_mul_cancel (pow_pos hcosh 2).ne'
    calc
      r ^ 2 + h ^ 2 = (a * Real.cosh u) ^ 2 * (1 + Real.sinh u ^ 2) := by
        dsimp only [r, h]
        ring
      _ = (a * Real.cosh u ^ 2) ^ 2 := by
        rw [hcosh_sq]
        ring
      _ = 1 := by rw [ha_mul, one_pow]
  · exact mul_div_cancel_left₀ (Real.sinh u) hr.ne'
  · have harg : (a * u) / a = u := mul_div_cancel_left₀ u ha.ne'
    have hlinear : HasDerivAt (fun x : ℝ => x / a) (1 / a) (a * u) :=
      (hasDerivAt_id (a * u)).div_const a
    have hderiv := ((Real.hasDerivAt_cosh ((a * u) / a)).comp (a * u) hlinear).const_mul a
    have hslope : a * (Real.sinh ((a * u) / a) * (1 / a)) = Real.sinh u := by
      rw [harg, one_div, ← mul_assoc, mul_comm a (Real.sinh u), mul_assoc,
        mul_inv_cancel₀ ha.ne', mul_one]
    rw [hslope] at hderiv
    exact hderiv
