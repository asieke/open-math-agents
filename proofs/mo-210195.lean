import OMAStatements.S_mo_210195

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨hcurve, hx, hy⟩
    have hcoeff : (100 : ℝ) ≠ 0 := by norm_num
    have hx0 : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left hcoeff)
    have hy0 : y = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left hcoeff)
    exact ⟨hx0, hy0, by simpa [hx0, hy0] using hcurve⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp
