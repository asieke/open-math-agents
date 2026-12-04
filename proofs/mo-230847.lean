import OMAStatements.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hdet : Matrix.det (OMA.S_mo_230847.Q z w) =
      ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [OMA.S_mo_230847.Q, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add,
      Complex.mul_conj, Complex.mul_conj, Complex.ofReal_add]
  refine ⟨hdet, ?_⟩
  intro h
  rw [hdet, Complex.ofReal_ne_zero]
  apply ne_of_gt
  rcases h with hz | hw
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg w)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr hw)
