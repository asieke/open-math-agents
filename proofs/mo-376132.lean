import OMAStatements.S_mo_376132

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  have hzero (x : ℝ) : -deriv (deriv (fun _ : ℝ => (0 : ℝ))) x = (0 : ℝ) ^ 3 := by
    simp
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const,
    HasCompactSupport.zero, ?_, fun x _ => hzero x, fun x _ => hzero x, ?_, ?_⟩
  · intro x
    simp
  · exact Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  · intro h
    have hmem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      norm_num [Set.mem_Ioo]
    rw [h] at hmem
    exact (lt_irrefl (0 : ℝ)) hmem
