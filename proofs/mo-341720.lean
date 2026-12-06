import OMAStatements.S_mo_341720

open OMA.S_mo_341720 in
theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, E, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_341720.comm, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [F, v]
  · ext i; fin_cases i <;> simp [H, v]
  · intro h
    have := congrFun h 0
    simp [E, v] at this
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, F, J, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, J, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  · intro z hz
    simp [q, v]
    positivity
  · simp [q, v]
  · simp [q, E, v]
  · simp [J, Matrix.det_fin_two]
