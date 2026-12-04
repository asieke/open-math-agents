import OMAStatements.S_arxiv_1802_08329

open OMA.S_arxiv_1802_08329

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08329.main := by
  intro R _ I m n i A
  have minors_map (k : ℕ) :
      minors k (A.map (Ideal.Quotient.mk I)) = Ideal.Quotient.mk I '' minors k A := by
    have det_map (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) :
        ((A.map (Ideal.Quotient.mk I)).submatrix rows cols).det =
          Ideal.Quotient.mk I (A.submatrix rows cols).det := by
      rw [Matrix.submatrix_map]
      exact ((Ideal.Quotient.mk I).map_det (A.submatrix rows cols)).symm
    ext x
    constructor
    · rintro ⟨rows, cols, hx⟩
      exact ⟨(A.submatrix rows cols).det, ⟨rows, cols, rfl⟩, (det_map rows cols).symm.trans hx⟩
    · rintro ⟨y, ⟨rows, cols, hy⟩, hx⟩
      exact ⟨rows, cols, (det_map rows cols).trans ((congrArg (Ideal.Quotient.mk I) hy).trans hx)⟩
  by_cases h : m ≤ i ∨ n < m
  · simp only [fitting, if_pos h, Ideal.map_top]
  · simp only [fitting, if_neg h, Ideal.map_span, minors_map]
