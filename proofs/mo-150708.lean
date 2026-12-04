import OMAStatements.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have firstDerivative : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      simpa only [Nat.cast_ofNat] using (deriv_pow_field (x := w) 4)
    rw [firstDerivative, deriv_const_mul_field, deriv_pow_field]
    norm_num [← mul_assoc]
  · intro x
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const]
