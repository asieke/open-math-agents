import OMAStatements.S_mo_338454

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have hs_add : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    positivity
  have hneg : (-s).re < 0 := by
    simpa only [Complex.neg_re, neg_lt_zero] using hs
  have hneg_add : (-(s + 1)).re < 0 := by
    simpa only [Complex.neg_re, neg_lt_zero] using hs_add
  have expand_integrand (t : ℝ) :
      Complex.exp (-s * t) * (1 - Complex.exp (-(t : ℂ))) =
        Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have exponent : -s * (t : ℂ) + -(t : ℂ) = -(s + 1) * t := by ring
    rw [exponent]
  simp_rw [expand_integrand]
  rw [integral_sub (integrableOn_exp_mul_complex_Ioi hneg 0)
      (integrableOn_exp_mul_complex_Ioi hneg_add 0),
    integral_exp_mul_complex_Ioi hneg 0, integral_exp_mul_complex_Ioi hneg_add 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hs_ne : s ≠ 0 := fun h => (ne_of_gt hs) (congrArg Complex.re h)
  have hs_add_ne : s + 1 ≠ 0 := fun h => (ne_of_gt hs_add) (congrArg Complex.re h)
  field_simp [hs_ne, hs_add_ne]
  ring
