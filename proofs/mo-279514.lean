import OMAStatements.S_mo_279514

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  have hslice (v : ℂ) : OMA.S_mo_279514.F a v y 0 = 2 * v - 3 * y - 1 := by
    simp only [OMA.S_mo_279514.F, pow_two, mul_zero, zero_mul, add_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_279514.F
    ring
  · rw [hslice, sub_eq_zero]
  · have h : HasDerivAt (fun v : ℂ => 2 * v - 3 * y - 1) 2 x :=
      ((hasDerivAt_const_mul (x := x) (2 : ℂ)).sub_const (3 * y)).sub_const 1
    simpa only [hslice] using h.deriv
