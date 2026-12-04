import OMAStatements.S_mo_249475

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  intro A B
  have hsum : A * B + B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hdiff : A * B - B * A = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hsum, hdiff, ?_⟩
  rw [hsum, hdiff]
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) h
  norm_num [Matrix.one_apply] at hentry
