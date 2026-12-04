import OMAStatements.S_mo_301974

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact Real.exp_pos (2 * Real.sin x)
  · intro x
    rw [Real.sin_periodic x]
  · have hs : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).neg
    simpa only [Real.sin_zero, neg_zero, Real.exp_zero, Real.cos_zero, one_mul] using hs.exp
  · intro x
    exact hasDerivAt_const x (1 : ℝ)
