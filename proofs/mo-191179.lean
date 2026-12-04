import OMAStatements.S_mo_191179

theorem OMA.solution : type_of% @OMA.S_mo_191179.main := by
  intro A B C hA
  unfold OMA.S_mo_191179.u
  have square_deriv (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id' s).fun_pow 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul (continuous_snd.pow 2))
  · intro x y
    constructor
    · have coefficient : C * (2 * x) = 2 * C * x := by ring
      simpa only [coefficient] using ((square_deriv x).const_mul C).sub_const (A * y ^ 2)
    · have coefficient : -(A * (2 * y)) = -2 * A * y := by ring
      simpa only [coefficient] using ((square_deriv y).const_mul A).const_sub (C * x ^ 2)
  · intro x y
    exact ⟨hasDerivAt_const_mul (2 * C), hasDerivAt_const y (2 * C * x),
      hasDerivAt_const_mul (-2 * A)⟩
  · ring
  · intro h
    apply hA
    ring_nf at h
    linarith only [h]
