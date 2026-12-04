import OMAStatements.S_mo_440002

theorem OMA.solution : type_of% @OMA.S_mo_440002.main := by
  intro a t
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    intro i
    fin_cases i <;> decide +kernel
  · apply Equiv.ext
    intro i
    fin_cases i <;> decide +kernel
  · apply Equiv.ext
    intro i
    fin_cases i <;> decide +kernel
  · intro h
    have ha : a 0 = 1 := by decide +kernel
    have hinv : (a⁻¹) 0 = 2 := by decide +kernel
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
    change a 0 = (a⁻¹) 0 at h0
    rw [ha, hinv] at h0
    exact (by decide : (1 : Fin 3) ≠ 2) h0
