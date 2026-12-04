import OMAStatements.S_mo_466305

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂
  constructor
  · intro identity
    have atZero := identity 0
    have atOne := identity 1
    have atNegOne := identity (-1)
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (atOne + atNegOne) / 2 - atZero
    · linear_combination (atNegOne - atOne) / 2
    · linear_combination atZero
  · rintro ⟨quadratic, linear, constant⟩ t
    linear_combination t ^ 2 * quadratic - t * linear + constant
