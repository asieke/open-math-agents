import OMAStatements.S_mo_439826

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h₁ h₃ heq
    have hform : 2 * (v 0 * v 1 + v 2 * v 3) = 4 * (v 0 ^ 2 - v 2 ^ 2) := by
      rw [h₁, h₃]
      ring
    rw [hform] at heq
    omega
  · intro m hm v h₁ h₃
    constructor
    · apply mul_left_cancel₀ hm
      calc
        m * v 1 = 2 * (m * v 0) := h₁
        _ = m * (2 * v 0) := by ring
    · apply mul_left_cancel₀ hm
      calc
        m * v 3 = -2 * (m * v 2) := h₃
        _ = m * (-2 * v 2) := by ring
