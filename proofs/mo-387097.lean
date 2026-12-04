import OMAStatements.S_mo_387097

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  dsimp only
  norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    ← pow_two, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
