import OMAStatements.S_mo_371274

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  have hfix : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    simp only [Matrix.mul_assoc, hB, Matrix.mul_one]
  apply eq_sub_of_add_eq
  simpa only [Matrix.mul_add] using hfix
