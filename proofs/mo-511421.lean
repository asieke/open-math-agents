import OMAStatements.S_mo_511421

open OMA.S_mo_511421 in
theorem OMA.solution : type_of% @OMA.S_mo_511421.main := by
  intro R _ _ A₁ A₂ A₃ h h1 h2 h3 g
  refine ⟨fun x₁ x₂ x₃ x₄ => ?_, fun x₂ x₃ x₄ => ?_, fun x₃ x₄ => ?_⟩ <;>
    simp [gaugeTransform1, gaugeTransform2, gaugeTransform3, g, h1, h2, h3]
