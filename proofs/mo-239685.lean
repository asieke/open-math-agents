import OMAStatements.S_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hcentral hcancel hbracket x y z
  have scale (a b : R) : h * (a * b - b * a) = (h * a) * b - b * (h * a) := by
    rw [mul_sub, ← mul_assoc h a b, ← mul_assoc h b a, hcentral b, mul_assoc b h a]
  apply hcancel
  apply hcancel
  simp only [mul_add, hbracket, scale]
  noncomm_ring
