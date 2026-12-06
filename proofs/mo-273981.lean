import OMAStatements.S_mo_273981
open Matrix Polynomial MvPolynomial OMA.S_mo_273981

lemma eq11 : involutionEq 1 1 0 0 =
    Polynomial.C (MvPolynomial.X (0,0,0) ^ 2 - 1) - Polynomial.C (MvPolynomial.X (0,0,1) ^ 2) * Polynomial.X ^ 2 := by
  simp [involutionEq, genericMatrix, Fin.sum_univ_two, Matrix.mul_apply, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

lemma hc (p q : MvPolynomial (CoeffIdx 1 1) ℂ) (d : ℕ) :
    (Polynomial.C p - Polynomial.C q * Polynomial.X ^ 2).coeff d =
      (if d = 0 then p else 0) - (if d = 2 then q else 0) := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : d = 2 <;> simp [h]

lemma eval_zero (φ : MvPolynomial (CoeffIdx 1 1) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ)
    (ha : φ (MvPolynomial.X (0,0,0)) = 1) (hb : φ (MvPolynomial.X (0,0,1)) = TrivSqZeroExt.inr 1) :
    involutionIdeal 1 1 ≤ RingHom.ker φ := by
  unfold involutionIdeal
  rw [Ideal.span_le]
  rintro z ⟨i, j, d, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [SetLike.mem_coe, RingHom.mem_ker, eq11]
  have h2 : (TrivSqZeroExt.inr (1:ℂ) : TrivSqZeroExt ℂ ℂ) ^ 2 = 0 := by
    rw [sq]; ext <;> simp
  rw [hc]
  have hA : φ (MvPolynomial.X (0,0,0) ^ 2 - 1) = 0 := by simp [ha]
  have hB : φ (MvPolynomial.X (0,0,1) ^ 2) = 0 := by simp [hb, h2]
  by_cases h0 : d = 0
  · by_cases h' : d = 2
    · omega
    · simp [h0, hA]
  · by_cases h' : d = 2
    · simp [h0, h', hB]
    · simp [h0, h']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  have hred := h 1 1
  set I := involutionIdeal 1 1 with hI
  have hb2 : (MvPolynomial.X (0,0,1) : MvPolynomial (CoeffIdx 1 1) ℂ) ^ 2 ∈ I := by
    have : Polynomial.coeff (involutionEq 1 1 0 0) 2 ∈ I := Ideal.subset_span ⟨0, 0, 2, rfl⟩
    rw [eq11, hc] at this
    simpa using this
  have hnil : IsNilpotent (Ideal.Quotient.mk I (MvPolynomial.X (0,0,1))) :=
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hb2⟩
  have h0 := hnil.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  let φ : MvPolynomial (CoeffIdx 1 1) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
    MvPolynomial.aeval (fun p => if p.2.2 = 0 then 1 else TrivSqZeroExt.inr 1)
  have hφ : φ (MvPolynomial.X (0,0,1)) = TrivSqZeroExt.inr 1 := by simp [φ]
  have hk := eval_zero φ (by simp [φ]) hφ h0
  rw [RingHom.mem_ker, hφ] at hk
  have h3 := congrArg TrivSqZeroExt.snd hk
  simp at h3
