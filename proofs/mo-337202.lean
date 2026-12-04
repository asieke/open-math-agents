import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d ha hb hab
  have hdet : (-a^2 + c^2) * (-b^2 + d^2) - (-a * b + c * d)^2 =
      -((a * d - b * c)^2) := by
    ring
  rw [ha, hb, hab] at hdet
  linarith only [hdet, sq_nonneg (a * d - b * c)]
