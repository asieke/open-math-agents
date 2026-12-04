import OMAStatements.S_mo_453607

theorem OMA.solution : type_of% @OMA.S_mo_453607.main := by
  intro i
  have hdet : (OMA.S_mo_453607.rays i).det = -1 := by
    rw [OMA.S_mo_453607.rays, Matrix.det_fin_two_of]
    ring
  refine ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).2 ?_⟩
  rw [hdet]
  exact isUnit_neg_one
