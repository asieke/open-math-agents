import OMAStatements.S_mo_419667

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    calc
      Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  simp only [Real.sqrt_one, mul_one, div_one] at h1
  norm_num [hs] at h4
  have huSq : u ^ 2 = 0 := by linarith only [h1, h4]
  have hu : u = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp huSq
  refine ⟨hu, ?_⟩
  rw [hu] at h1
  linarith only [h1]
