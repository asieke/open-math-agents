import OMAStatements.S_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have first : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    have cosh_ne_zero : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have quotient := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) cosh_ne_zero
    have slope :
        (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
          1 - (Real.sinh x / Real.cosh x) ^ 2 := by
      rw [← pow_two, ← pow_two, div_pow, sub_div, div_self (pow_ne_zero _ cosh_ne_zero)]
    rw [slope] at quotient
    have tanh_eq : Real.tanh = (fun y => Real.sinh y / Real.cosh y) :=
      funext Real.tanh_eq_sinh_div_cosh
    simpa only [tanh_eq] using quotient
  refine ⟨first, ?_⟩
  simpa only [Nat.reduceSub, Nat.cast_ofNat, pow_one] using (first.fun_pow 2).const_sub (1 : ℝ)
