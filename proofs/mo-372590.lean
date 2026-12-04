import OMAStatements.S_mo_372590

theorem OMA.solution : type_of% @OMA.S_mo_372590.main := by
  intro R M _ _ _ _
  constructor
  · rintro ⟨B, _, hB⟩
    let e : M ≃ₗ[R] Module.Dual R M := LinearEquiv.ofBijective B hB
    exact ⟨(e.rTensor M).trans (Module.Invertible.linearEquiv R M)⟩
  · rintro ⟨e⟩
    refine ⟨TensorProduct.curry e.toLinearMap, ?_, Module.Invertible.bijective_curry e⟩
    intro x y
    exact congrArg e (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := y))
