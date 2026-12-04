import OMAStatements.S_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  have hdet : (A⁻¹).det * A.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA, Matrix.det_one]
  rw [Matrix.det_mul, mul_right_comm, hdet, one_mul]
