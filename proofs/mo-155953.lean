import OMAStatements.S_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    apply le_antisymm
    · exact Nat.find_min' _ (Nat.lt_succ_self m)
    · exact Nat.find_spec _
  · simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]
    have cast_tendsto : Filter.Tendsto (fun m : ℕ => (m : ℝ))
        Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp cast_tendsto)
