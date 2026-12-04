import OMAStatements.S_mo_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  have squareR : Matrix.diagonal ![(1 : ℝ), -1] * Matrix.diagonal ![1, -1] = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have squareS : Matrix.diagonal ![(-1 : ℝ), 1, 1] * Matrix.diagonal ![-1, 1, 1] = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have detR : (Matrix.diagonal ![(1 : ℝ), -1]).det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have detS : (Matrix.diagonal ![(-1 : ℝ), 1, 1]).det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num [Matrix.cons_val_two]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, squareR, squareS, detR, detS]
  norm_num
