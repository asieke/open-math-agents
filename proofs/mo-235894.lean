import OMAStatements.S_mo_235894

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
