import OMAStatements.S_mo_368214

theorem comm_pow {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) (c : ℂ)
    (h : A * B - B * A = c • 1) (n : ℕ) :
    A * B ^ (n + 1) - B ^ (n + 1) * A = ((n + 1 : ℕ) * c) • B ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : A * B ^ (n + 2) - B ^ (n + 2) * A
        = (A * B ^ (n + 1) - B ^ (n + 1) * A) * B + B ^ (n + 1) * (A * B - B * A) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]; abel
    rw [e, ih, h]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ, ← add_smul]
    congr 1; push_cast; ring

theorem no_ccr {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [Nontrivial R] (A B : R) (c : ℂ)
    (hc : c ≠ 0) (h : A * B - B * A = c • 1) : False := by
  have hne : ∀ n : ℕ, B ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have := comm_pow A B c h n
      rw [h0, mul_zero, zero_mul, sub_zero] at this
      have := this.symm
      rw [smul_eq_zero] at this
      rcases this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · norm_cast at h2
        · exact hc h2
      · exact ih h1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖A‖ * ‖B‖ / ‖c‖)
  have key := comm_pow A B c h n
  have hpos : 0 < ‖B ^ n‖ := norm_pos_iff.mpr (hne n)
  have h1 : ‖A * B ^ (n + 1) - B ^ (n + 1) * A‖ ≤ 2 * ‖A‖ * ‖B‖ * ‖B ^ n‖ := by
    calc ‖A * B ^ (n + 1) - B ^ (n + 1) * A‖
        ≤ ‖A * B ^ (n + 1)‖ + ‖B ^ (n + 1) * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * (‖B ^ n‖ * ‖B‖) + (‖B ^ n‖ * ‖B‖) * ‖A‖ := by
          gcongr
          · exact (norm_mul_le _ _).trans (by gcongr; rw [pow_succ]; exact norm_mul_le _ _)
          · exact (norm_mul_le _ _).trans (by gcongr; rw [pow_succ]; exact norm_mul_le _ _)
      _ = 2 * ‖A‖ * ‖B‖ * ‖B ^ n‖ := by ring
  rw [key, norm_smul, norm_mul] at h1
  simp only [Complex.norm_natCast] at h1
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [div_lt_iff₀ hcpos] at hn
  have : ((n + 1 : ℕ) : ℝ) * ‖c‖ ≤ 2 * ‖A‖ * ‖B‖ := le_of_mul_le_mul_right (by nlinarith) hpos
  push_cast at this
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  exact no_ccr Q P Complex.I Complex.I_ne_zero h
