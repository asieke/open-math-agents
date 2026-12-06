import OMAStatements.S_mo_295150

open MvPolynomial OMA.S_mo_295150

lemma OMA.pderiv_two_mo295150 (k : Fin 7) : pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    simp only [act, Fin.sum_univ_seven, fields, invariants, Matrix.cons_val]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      OMA.pderiv_two_mo295150, pderiv_X]
    simp only [Pi.single_apply, Fin.reduceEq, if_true, if_false, Nat.add_one_sub_one, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    try ring
