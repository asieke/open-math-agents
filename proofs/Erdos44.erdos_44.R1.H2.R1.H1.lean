import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

/-! Squared cardinality bounds give a square-root bound for every positive real loss. -/

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hmpos : 0 < (m : ℝ) := lt_trans (one_div_pos.mpr hδ) hm
  have hmnat : 1 ≤ m := by exact_mod_cast hmpos
  have hloss : (m : ℝ) * (1 - δ) ≤ (m : ℝ) - 1 := by
    linarith [(div_lt_iff₀ hδ).mp hm]
  obtain ⟨M, hM, S, hS, hsq⟩ := hP m hmnat L
  refine ⟨M, hM, S, hS, ?_⟩
  have hreal : ((m - 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) ≤ ((m : ℝ) * S.card) ^ 2 := by
    exact_mod_cast hsq
  rw [Nat.cast_sub hmnat, Nat.cast_one] at hreal
  have hroot : ((m : ℝ) - 1) * Real.sqrt M ≤ (m : ℝ) * S.card := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ hmpos
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hloss (Real.sqrt_nonneg _)).trans hroot
