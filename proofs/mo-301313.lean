import OMAStatements.S_mo_301313

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf _
  have hk : k ≤ 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hsize : k = 0 ∨ k = 1 := by omega
  rcases hsize with rfl | rfl
  · exact ⟨1, SignType.coe_one.trans Matrix.det_fin_zero.symm⟩
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply,
      show f 0 = 0 from Subsingleton.elim _ _]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, SignType.coe_zero.trans h.symm⟩
    · exact ⟨1, SignType.coe_one.trans h.symm⟩
    · exact ⟨-1, SignType.coe_neg_one.trans h.symm⟩
