import OMAStatements.S_mo_297153

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  rw [Finset.sum_range_succ', pow_zero, pow_one, add_comm]
  apply congrArg (β + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ' (2 : ℕ), pow_mul]
