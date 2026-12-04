import OMAStatements.S_mo_152194

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  constructor
  · intro k hk
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs hk
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg a) hk_abs
  · constructor
    · exact ⟨1, one_ne_zero, by simp⟩
    · rw [div_right_comm, div_self (ne_of_gt (abs_pos.mpr ha))]
