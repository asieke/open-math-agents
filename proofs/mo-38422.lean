import OMAStatements.S_mo_38422

open MeasureTheory in
lemma OMA.sample_eq_coeff (T : ℝ) [Fact (0 < T)] (a : ℝ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    OMA.S_mo_38422.signal a f (n / T) = fourierCoeff (f : AddCircle T → ℂ) (-n) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ a, OMA.S_mo_38422.signal]
  have hT : (T : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < T).ne'
  simp only [neg_neg, smul_eq_mul, one_div, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [fourier_coe_apply]
  congr 2
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T hT a f g h x
  have hc : ∀ n : ℤ, fourierCoeff (f : AddCircle T → ℂ) n = fourierCoeff (g : AddCircle T → ℂ) n := by
    intro n
    have := h (-n)
    rw [OMA.sample_eq_coeff, OMA.sample_eq_coeff, neg_neg] at this
    exact this
  have : f = g := by
    apply fourierBasis.repr.injective
    ext n
    rw [fourierBasis_repr, fourierBasis_repr]
    exact hc n
  rw [this]
