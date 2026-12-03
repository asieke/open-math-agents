import OMAStatements.S_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha _ _
  let u : Fin 4 → ℂ := ![0, 1, 0, -(c / a)]
  let v : Fin 4 → ℂ := ![0, 0, a, b]
  refine ⟨u, v, ?_, ?_⟩
  · intro s t h
    have hs : s = 0 := by simpa [u, v] using h (1 : Fin 4)
    have ht : t * a = 0 := by simpa [u, v] using h (2 : Fin 4)
    exact ⟨hs, (mul_eq_zero.mp ht).resolve_right ha⟩
  · simp [u, v, div_mul_cancel₀ c ha]
