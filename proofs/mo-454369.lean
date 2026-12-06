import OMAStatements.S_mo_454369

/-- The `n`-th term of `theta4 (exp (-pi))` is the `n`-th term of `jacobiTheta₂ (1/2) I`. -/
lemma OMA.mo454369_term4 (n : ℤ) :
    (((-1 : ℝ) ^ n * Real.exp (-Real.pi) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ)
      = jacobiTheta₂_term n (1 / 2) Complex.I := by
  rw [← Real.exp_mul]
  unfold jacobiTheta₂_term
  have h1 : (2 * Real.pi * Complex.I * n * (1 / 2) + Real.pi * Complex.I * n ^ 2 * Complex.I : ℂ)
      = (n : ℂ) * (Real.pi * Complex.I) + ((-Real.pi * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (Real.pi * (n : ℂ) ^ 2 : ℂ) * Complex.I_sq
  rw [h1, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

/-- The `(-n)`-th term of `theta2 (exp (-pi))` is `exp (-pi/4)` times the `n`-th term of
`jacobiTheta₂ (-I/2) I`. -/
lemma OMA.mo454369_term2 (n : ℤ) :
    ((Real.exp (-Real.pi) ^ ((((-n : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)
      = Complex.exp (-Real.pi / 4) * jacobiTheta₂_term n (-Complex.I / 2) Complex.I := by
  rw [← Real.exp_mul]
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (-Real.pi * (n : ℂ) ^ 2 + Real.pi * (n : ℂ) : ℂ) * Complex.I_sq

/-- The modular transformation `tau -> -1/tau` of the Jacobi theta function at the fixed point
`tau = I`, with `z = 1/2`. -/
lemma OMA.mo454369_fe : jacobiTheta₂ (1 / 2) Complex.I
    = Complex.exp (-Real.pi / 4) * jacobiTheta₂ (-Complex.I / 2) Complex.I := by
  rw [jacobiTheta₂_functional_equation (1 / 2) Complex.I]
  have h1 : (-Complex.I * Complex.I : ℂ) = 1 := by simp
  have h2 : (-1 / Complex.I : ℂ) = Complex.I := by simp [div_eq_mul_inv]
  have h3 : ((1 / 2 : ℂ) / Complex.I) = -Complex.I / 2 := by
    simp [div_eq_mul_inv]; ring
  have h4 : (-Real.pi * Complex.I * (1 / 2 : ℂ) ^ 2 / Complex.I : ℂ) = -Real.pi / 4 := by
    field_simp
    ring
  rw [h1, h2, h3, h4]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have hI : 0 < Complex.I.im := by simp
  have hq : Real.exp (-Real.pi * Real.sqrt 1) = Real.exp (-Real.pi) := by simp
  rw [hq]
  -- summability of the series defining theta2
  have hs2 : Summable (fun n : ℤ => Real.exp (-Real.pi) ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    have h := (hasSum_jacobiTheta₂_term (-Complex.I / 2) hI).summable.mul_left
      (Complex.exp (-Real.pi / 4))
    have h' : Summable (fun n : ℤ =>
        ((Real.exp (-Real.pi) ^ ((((-n : ℤ) : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)) := by
      refine h.congr fun n => ?_
      exact (OMA.mo454369_term2 n).symm
    have h'' := Complex.summable_ofReal.mp h'
    have := (Equiv.neg ℤ).summable_iff.mpr h''
    refine this.congr fun n => ?_
    simp
  have hpos : 0 < OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) := by
    unfold OMA.S_mo_454369.theta2
    exact hs2.tsum_pos (fun n => by positivity) 0 (by positivity)
  have heq : OMA.S_mo_454369.theta4 (Real.exp (-Real.pi))
      = OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) := by
    apply Complex.ofReal_injective
    have e4 : ((OMA.S_mo_454369.theta4 (Real.exp (-Real.pi)) : ℝ) : ℂ)
        = jacobiTheta₂ (1 / 2) Complex.I := by
      unfold OMA.S_mo_454369.theta4 jacobiTheta₂
      rw [Complex.ofReal_tsum]
      exact tsum_congr OMA.mo454369_term4
    have e2 : ((OMA.S_mo_454369.theta2 (Real.exp (-Real.pi)) : ℝ) : ℂ)
        = Complex.exp (-Real.pi / 4) * jacobiTheta₂ (-Complex.I / 2) Complex.I := by
      unfold OMA.S_mo_454369.theta2 jacobiTheta₂
      rw [Complex.ofReal_tsum, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n => ?_
      rw [← OMA.mo454369_term2 n]
      simp
    rw [e4, e2, OMA.mo454369_fe]
  rw [heq, div_self hpos.ne', sub_self]
