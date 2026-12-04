import OMAStatements.S_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  have hx : 0 < x := half_pos hε
  let a : ℝ := 2 / (3 * x)
  have ha : 3 * a * x = 2 := by
    dsimp only [a]
    field_simp [hx.ne']
  have hfirst (z : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 2 - a * t ^ 3) (2 * z - 3 * a * z ^ 2) z := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    have hcube : HasDerivAt (fun t : ℝ => t ^ 3) (3 * z ^ 2) z := by
      simpa using hasDerivAt_pow 3 z
    rw [show 2 * z - 3 * a * z ^ 2 = 2 * z - a * (3 * z ^ 2) by ring]
    exact hsq.fun_sub (hcube.const_mul a)
  have hcrit : 2 * x - 3 * a * x ^ 2 = 0 := by
    calc
      _ = (2 - 3 * a * x) * x := by ring
      _ = 0 := by rw [ha, sub_self, zero_mul]
  refine ⟨a, x, hx, ?_, ?_, ?_, ?_⟩
  · exact half_lt_self hε
  · simpa using hfirst 0
  · simpa only [hcrit] using hfirst x
  · have hid := hasDerivAt_id' (0 : ℝ)
    simpa using (hid.const_mul (2 : ℝ)).fun_sub ((hid.fun_pow 2).const_mul (3 * a))
