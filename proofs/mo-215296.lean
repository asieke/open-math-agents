import OMAStatements.S_mo_215296

open OMA.S_mo_215296

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr hr'
  have hplus (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < x ^ 2 + 2 * r * x * y + y ^ 2 := by
    have hsum : 0 < x ^ 2 + y ^ 2 := by
      rcases hxy with hx | hy
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
    rw [show x ^ 2 + 2 * r * x * y + y ^ 2 = (1 - r) * (x ^ 2 + y ^ 2) + r * (x + y) ^ 2 by
      ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr') hsum)
      (mul_nonneg hr.le (sq_nonneg (x + y)))
  refine ⟨hplus, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [show x ^ 2 - 2 * r * x * y + y ^ 2 = x ^ 2 + 2 * r * x * (-y) + (-y) ^ 2 by ring]
    exact hplus x (-y) (hxy.imp id neg_ne_zero.mpr)
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    change r = -r at hentry
    linarith
  · unfold D
    rw [← sub_eq_add_neg (1 : ℝ) r, sub_neg_eq_add,
      add_comm (Real.log (1 + r) ^ 2) (Real.log (1 - r) ^ 2)]
