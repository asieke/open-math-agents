import OMAStatements.S_mo_423906

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have hTrace : (X.transpose * X).trace = ∑ j, ∑ i, (X i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  refine ⟨hTrace, ?_⟩
  rw [hTrace]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X i j)
