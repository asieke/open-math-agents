import OMAStatements.S_mo_203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  unfold OMA.S_mo_203891.stretch
  have h1 : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have h2 : deriv (fun _ : ℂ => t) s = 0 := by simp
  have h3 : deriv (id : ℂ → ℂ) s = 1 := by simp
  simp only [h1, h2, h3, id]
  have e1 : s ^ 2 * 0 - t * (2 * s) = -(2 * (t * s)) := by ring
  have e2 : s ^ 2 * 1 - s * (2 * s) = -(s ^ 2) := by ring
  have e3 : t * 1 - s * 0 = t := by ring
  rw [e1, e2, e3, norm_neg, norm_neg, norm_mul, norm_mul, norm_pow]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2]
  set a := ‖s‖ with ha
  set c := ‖t‖ with hc
  have a0 : 0 ≤ a := norm_nonneg _
  have c0 : 0 < c := norm_pos_iff.mpr ht0
  have hden : 0 < (a ^ 2) ^ 2 + c ^ 2 + a ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hA : a ^ 2 ≤ 1 := by nlinarith
  have hB : c ^ 2 ≤ 1 := by nlinarith
  set A := a ^ 2 with hAdef
  set B := c ^ 2 with hBdef
  have A0 : 0 ≤ A := by positivity
  have B0 : 0 ≤ B := by positivity
  have : (A ^ 2 + B + A) ^ 2 ≤ 9 * (1 + A) ^ 2 * (A ^ 2 + 4 * A * B + B) := by
    nlinarith [mul_nonneg A0 B0, mul_nonneg (mul_nonneg A0 B0) A0, mul_nonneg (sub_nonneg.2 hA) A0,
      mul_nonneg (sub_nonneg.2 hB) B0, mul_nonneg (mul_nonneg A0 A0) A0, sq_nonneg (1 + A)]
  nlinarith [this]
