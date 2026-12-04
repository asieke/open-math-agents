import OMAStatements.S_mo_430534

open Matrix OMA.S_mo_430534

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have upper (i j : Fin 2) (h : j < i) : I i j = 0 :=
    Matrix.one_apply_ne (ne_of_gt h)
  have positive : IsQZ I I I I I I := by
    refine ⟨by simp [I], by simp [I], ?_, by simp [I], by simp [I]⟩
    exact fun i j h => ⟨upper i j h, upper i j h⟩
  have negative : IsQZ I I (-I) (-I) (-I) I := by
    refine ⟨by simp [I], by simp [I], ?_, by simp [I], by simp [I]⟩
    intro i j h
    simp [upper i j h]
  have objective_positive : objective I I I I = 8 := by
    norm_num [objective, I, Fin.sum_univ_two, Matrix.one_apply]
  have objective_negative : objective (-I) (-I) (-I) I = -4 := by
    norm_num [objective, I, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨I, I, by simp [I], by simp [I], ?_⟩
  intro f
  by_cases h : objective I I I I = f I I
  · refine ⟨-I, -I, -I, I, negative, ?_⟩
    rw [← h, objective_negative, objective_positive]
    norm_num
  · exact ⟨I, I, I, I, positive, h⟩
