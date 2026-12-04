import OMAStatements.S_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c hd₁ hd₂
  dsimp only
  have hsum : d₁ + d₂ ≠ 0 := ne_of_gt (add_pos hd₁ hd₂)
  have hquadratic (x y : ℝ) :
      HasDerivAt (fun t => c * (t ^ 2 + y ^ 2 - 1) / (2 * (d₁ + d₂)))
        (c * x / (d₁ + d₂)) x := by
    have hsquare : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    have hcoeff : c * (2 * x) / (2 * (d₁ + d₂)) = c * x / (d₁ + d₂) := by
      field_simp [hsum]
    rw [← hcoeff]
    exact (((hsquare.add_const (y ^ 2)).sub_const 1).const_mul c).div_const
      (2 * (d₁ + d₂))
  have hlinear (x : ℝ) :
      HasDerivAt (fun t => c * t / (d₁ + d₂)) (c / (d₁ + d₂)) x := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul c).div_const (d₁ + d₂)
  have hforcing : d₁ * (c / (d₁ + d₂)) + d₂ * (c / (d₁ + d₂)) = c := by
    field_simp [hsum]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact ⟨hquadratic x y, by simpa only [add_comm] using hquadratic y x⟩
  · intro x y
    exact ⟨hforcing, hlinear x, hlinear y⟩
  · intro x y hcircle
    rw [hcircle, sub_self, mul_zero, zero_div]
