import OMAStatements.S_mo_121440

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have prodRank : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
  have tensorRank : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    simp only [Module.finrank_tensorProduct, Module.finrank_fin_fun]
  refine ⟨prodRank, tensorRank, ?_⟩
  rintro ⟨equiv⟩
  have rankEq := equiv.finrank_eq
  rw [prodRank, tensorRank] at rankEq
  exact (by decide : (5 : ℕ) ≠ 6) rankEq
