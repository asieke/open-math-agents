import OMAStatements.S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q hnorm hden
  dsimp only
  apply (div_eq_iff hnorm).2
  calc
    _ = -(((x ^ 2 + y ^ 2) / (y * P - x * Q)) * (y * P - x * Q)) := by ring
    _ = -(x ^ 2 + y ^ 2) := by rw [div_mul_cancel₀ _ hden]
    _ = -1 * (x ^ 2 + y ^ 2) := by ring
