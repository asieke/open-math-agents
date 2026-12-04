import OMAStatements.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hd : 1 - x ^ 2 - y ^ 2 ≠ 0 := ne_of_gt (by linarith)
  have hdet : (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 := by
    ring
  have hgrad : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    field_simp [hd]
    ring
  rw [hdet, hgrad]
  field_simp [hd]
