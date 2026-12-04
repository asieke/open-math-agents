import OMAStatements.S_mo_386620

open OMA.S_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · simp only [omega, sub_mul, Matrix.trace_sub]
      rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle B A C]
    · simp [omega]
    · rw [omega, sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle B A A, sub_self]
  · refine ⟨Matrix.single 0 1 (1 : ℚ), Matrix.single 1 2 (1 : ℚ),
      Matrix.single 2 0 (1 : ℚ), ?_⟩
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simp [omega, h01, h12, h20]
