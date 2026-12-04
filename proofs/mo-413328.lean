import OMAStatements.S_mo_413328

open OMA.S_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t x y
    calc
      (flow t x y).1 ^ 2 + (flow t x y).2 ^ 2 =
          (x ^ 2 + y ^ 2) * (Real.sin (2 * Real.pi * t) ^ 2 +
            Real.cos (2 * Real.pi * t) ^ 2) := by
        simp only [flow]
        ring
      _ = x ^ 2 + y ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · intro x y
    simp [flow, Real.sin_two_pi, Real.cos_two_pi]
  · have h : HasDerivAt (fun t : ℝ => (2 * Real.pi) * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi)
    simpa [flow] using h.sin
  · exact ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
