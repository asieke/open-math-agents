import OMAStatements.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  have hsquare : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · have hshift : HasDerivAt (fun x : ℝ => x - 1) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).sub_const 1
    have hproduct : HasDerivAt (fun x : ℝ => x ^ 2 * (x - 1)) 0 0 := by
      simpa using hsquare.fun_mul hshift
    simpa only [neg_zero] using hproduct.const_sub ((0 : ℝ) ^ 2)
  · simpa using hsquare
  · intro x y
    ring
