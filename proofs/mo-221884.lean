import OMAStatements.S_mo_221884

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  have hessian : (6*x)*(-6*x)-(-6*y)^2 = -36*(x^2+y^2) := by ring
  refine ⟨hessian, ?_, ?_⟩
  · ring
  · intro h
    rw [hessian]
    apply mul_neg_of_neg_of_pos (by norm_num)
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
