import OMAStatements.S_mo_186500

open OMA.S_mo_186500 (A B)

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.det_fin_two]
    change (1 : ℝ) * 2 - 0 * 0 = 2
    norm_num
  · rw [Matrix.det_fin_two]
    change (1 : ℝ) * 1 - 1 * 1 = 0
    norm_num
  · intro h
    have h₀₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    change (1 : ℝ) = 0 at h₀₀
    norm_num at h₀₀
  · intro h
    have h₀₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h₀₁
    change (1 : ℝ) * 1 + 0 * 1 = 1 * 0 + 1 * 2 at h₀₁
    norm_num at h₀₁
