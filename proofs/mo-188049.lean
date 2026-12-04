import OMAStatements.S_mo_188049

theorem OMA.solution : type_of% @OMA.S_mo_188049.main := by
  intro a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, OMA.S_mo_188049.R,
      ← pow_two, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq] <;> ring
