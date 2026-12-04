import OMAStatements.S_mo_368982

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      using congrArg (MvPolynomial.coeff m) h
  · intro h
    apply MvPolynomial.ext
    intro m
    simpa only [MvPolynomial.coeff_add, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
      using h m
