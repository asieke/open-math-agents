import OMAStatements.S_mo_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_comm x y
  · simp [Matrix.det_fin_two]
  · constructor
    · intro h
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    · rintro rfl
      rfl
