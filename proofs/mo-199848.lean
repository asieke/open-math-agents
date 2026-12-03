import OMAStatements.S_mo_199848

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  unfold OMA.S_mo_199848.u
  refine ⟨by simp, ?_, ?_⟩
  · exact (hasDerivAt_const_mul (x := t) (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)
  · exact ((hasDerivAt_const_mul (x := x) p).add_const b).add_const (s * Real.sqrt (1 + p ^ 2) * t)
