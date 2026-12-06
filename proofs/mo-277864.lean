import OMAStatements.S_mo_277864

lemma oma_norm_exp_sub_one_sq (t : ℝ) :
    ‖Complex.exp ((2 * t : ℝ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have := Real.sin_sq_add_cos_sq t
  nlinarith [this]

theorem OMA.solution : type_of% @OMA.S_mo_277864.main := by
  intro n k ℓ hk hkn
  have hn : (0:ℝ) < n := by exact_mod_cast lt_trans hk hkn
  set θ : ℝ := Real.pi * k / n with hθ
  have hθpos : 0 < θ := by positivity
  have hθlt : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hn]
    have : (k:ℝ) < n := by exact_mod_cast hkn
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  set x : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I) with hx
  have hpow : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k) = x ^ j := by
    intro j
    rw [hx, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    rw [hθ]
    push_cast
    field_simp
  simp_rw [hpow]
  have hxl : x ^ ℓ = Complex.exp ((2 * (ℓ * θ) : ℝ) * Complex.I) := by
    rw [hx, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hne : ‖x - 1‖ ^ 2 ≠ 0 := by
    rw [hx, oma_norm_exp_sub_one_sq]
    positivity
  have hgeom : (∑ j ∈ Finset.range ℓ, x ^ j) * (x - 1) = x ^ ℓ - 1 := geom_sum_mul x ℓ
  have h2 : ‖∑ j ∈ Finset.range ℓ, x ^ j‖ ^ 2 * ‖x - 1‖ ^ 2 = ‖x ^ ℓ - 1‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, hgeom]
  rw [hxl, oma_norm_exp_sub_one_sq] at h2
  rw [hx, oma_norm_exp_sub_one_sq] at h2
  have e : Real.pi * ℓ * k / n = ℓ * θ := by rw [hθ]; ring
  rw [e, div_pow, eq_div_iff (by positivity)]
  linarith [h2]
