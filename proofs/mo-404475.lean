import OMAStatements.S_mo_404475

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have hinterval : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hinterval, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  simp only [Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul]
  have hfirst : 2 * (Real.pi : ℂ) * Complex.I * (1 / (2 * 2)) =
      (Real.pi : ℂ) / 2 * Complex.I := by ring
  have hsecond : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (2 * 2)) =
      2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [hfirst, hsecond, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, mul_one]
