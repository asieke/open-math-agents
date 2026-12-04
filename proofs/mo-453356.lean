import OMAStatements.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with ha | hb
  · refine ⟨0, a⁻¹, ?_⟩
    simp only [mul_zero, sub_zero, mul_inv_cancel₀ ha]
  · refine ⟨-b⁻¹, 0, ?_⟩
    simp only [mul_zero, mul_neg, mul_inv_cancel₀ hb, zero_sub, neg_neg]
