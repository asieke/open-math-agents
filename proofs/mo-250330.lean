import OMAStatements.S_mo_250330

open OMA.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> simp [Q₁, Q₂, Q₃] <;> ring
  · intro s t h
    simpa using congrFun h (1 : Fin 4)
  · intro a b c h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Q₁, Q₂, Q₃] using h ![0, 1, 0, 0]
    · simpa [Q₁, Q₂, Q₃] using h ![1, 0, 0, 1]
    · simpa [Q₁, Q₂, Q₃] using h ![0, 0, 1, 0]
