import OMAStatements.S_mo_313368

theorem OMA.solution : type_of% @OMA.S_mo_313368.main := by
  intro G _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [ne_eq, MonoidAlgebra.single_eq_zero]
    norm_num
  · rw [MonoidAlgebra.one_def, ← MonoidAlgebra.single_add,
      MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    norm_num
  · have h : ‖(-1 / 2 : ℂ)‖ < 1 := by
      rw [Complex.norm_div, norm_neg, norm_one, Complex.norm_two]
      norm_num
    have hs := hasSum_geometric_of_norm_lt_one h
    have hinv : (1 - (-1 / 2 : ℂ))⁻¹ = 2 / 3 := by norm_num
    rw [hinv] at hs
    simpa only [← mul_pow, neg_one_mul, neg_div] using hs
