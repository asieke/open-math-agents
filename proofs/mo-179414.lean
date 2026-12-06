import OMAStatements.S_mo_179414

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  open OMA.S_mo_179414 in
  intro b c d h
  have h0 : (q b c d).re = 0 := rfl
  have h1 : (q b c d).imI = b := rfl
  have h2 : (q b c d).imJ = c := rfl
  have h3 : (q b c d).imK = d := rfl
  have p0 : ∀ z : ℂ, (φ b c d z).re = z.re := by
    intro z; simp only [φ, Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, h0]; simp
  have p1 : ∀ z : ℂ, (φ b c d z).imI = z.im * b := by
    intro z; simp only [φ, Quaternion.imI_add, Quaternion.imI_coe, Quaternion.imI_smul, h1]; simp
  have p2 : ∀ z : ℂ, (φ b c d z).imJ = z.im * c := by
    intro z; simp only [φ, Quaternion.imJ_add, Quaternion.imJ_coe, Quaternion.imJ_smul, h2]; simp
  have p3 : ∀ z : ℂ, (φ b c d z).imK = z.im * d := by
    intro z; simp only [φ, Quaternion.imK_add, Quaternion.imK_coe, Quaternion.imK_smul, h3]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Quaternion.ext_iff]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h0, h1, h2, h3,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · intro z w
    rw [Quaternion.ext_iff]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, p0, p1, p2, p3,
      Complex.mul_re, Complex.mul_im]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (z.im * w.im) * h
    all_goals ring
  · rw [Quaternion.ext_iff]
    simp only [p0, p1, p2, p3, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      Complex.one_re, Complex.one_im]
    simp
  · intro z hz
    have h1' : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      nlinarith
    rw [Quaternion.normSq_def']
    simp only [p0, p1, p2, p3]
    nlinarith
