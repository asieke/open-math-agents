import OMAStatements.S_mo_251895

theorem OMA.solution : type_of% @OMA.S_mo_251895.main := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩
  · intro h
    have hzero : (0 : ℝ) = 1 := congrFun h (0 : ℝ)
    exact zero_ne_one hzero
  · intro x
    simp [deriv_const]
  · intro v
    simp [deriv_const]
