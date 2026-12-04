import OMAStatements.S_mo_236687

lemma affineSquareHasDerivAtZero (a b : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * b) ^ 2) (2 * a * b) 0 := by
  have h : HasDerivAt (fun t : ℝ => a + t * b) b 0 :=
    (hasDerivAt_mul_const b).const_add a
  simpa using h.fun_pow 2

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      constructor
      · apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg x, sq_nonneg y]
      · apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl, rfl⟩
      simp
  · intro g z hz h
    apply mul_right_cancel₀ hz
    simpa using h
  · refine ⟨-1, ?_, ?_, mul_zero _⟩
    · simp
    · norm_num
  · intro x y v w
    have h : (2 * x * v + 2 * y * w) / 2 = x * v + y * w := by ring
    rw [← h]
    exact ((affineSquareHasDerivAtZero x v).add
      (affineSquareHasDerivAtZero y w)).div_const 2
