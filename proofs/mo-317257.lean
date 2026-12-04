import OMAStatements.S_mo_317257

open OMA.S_mo_317257

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      two_smul, Matrix.add_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> norm_num [L, Λ, H]
