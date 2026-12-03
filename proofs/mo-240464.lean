import OMAStatements.S_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h hFirst hSecond
  by_cases hLeft : a * g - c * e = 0
  · right
    intro hRight
    have ha : a * (e * h - f * g) = 0 := calc
      a * (e * h - f * g) = e * (a * h - c * f) - f * (a * g - c * e) := by ring
      _ = 0 := by simp [hLeft, hRight]
    have hc : c * (e * h - f * g) = 0 := calc
      c * (e * h - f * g) = g * (a * h - c * f) - h * (a * g - c * e) := by ring
      _ = 0 := by simp [hLeft, hRight]
    have haZero : a = 0 := (mul_eq_zero.mp ha).resolve_right hSecond
    have hcZero : c = 0 := (mul_eq_zero.mp hc).resolve_right hSecond
    exact hFirst (by simp [haZero, hcZero])
  · exact Or.inl hLeft
