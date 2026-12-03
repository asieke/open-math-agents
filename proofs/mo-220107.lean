import OMAStatements.S_mo_220107

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h₁ h₂
  let phase : ℂ := Complex.exp ((Real.log 2 : ℂ) * Complex.I)
  change A + B * phase = C + D * phase at h₂
  have hLogPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogLtOne : Real.log 2 < 1 := calc
    Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    _ = 1 := by norm_num
  have hLogLtPi : Real.log 2 < Real.pi := by
    linarith only [hLogLtOne, Real.pi_gt_three]
  have hImag : 0 < phase.im := by
    simpa only [phase, Complex.exp_ofReal_mul_I_im] using
      Real.sin_pos_of_pos_of_lt_pi hLogPos hLogLtPi
  have hPhase : phase ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at hImag
    exact (lt_irrefl 0) hImag
  have hProduct : (B - D) * (phase - 1) = 0 := calc
    (B - D) * (phase - 1) =
        (A + B * phase - (C + D * phase)) - (A + B - (C + D)) := by ring
    _ = 0 := by simp [h₁, h₂]
  have hBD : B = D :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right (sub_ne_zero.mpr hPhase))
  rw [hBD] at h₁
  exact ⟨add_right_cancel h₁, hBD⟩
