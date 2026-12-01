import OMAReductions.R_oeis_a355187_R1

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  intro bounds
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := bounds k
  refine ⟨N, fun n hn => lt_trans ?_ hk⟩
  have h : ((k : ℝ) + 1) *
      |16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n| <
      16 * (10 : ℝ) ^ n := by
    exact_mod_cast hN n hn
  have hd : 0 < 16 * (10 : ℝ) ^ n := by positivity
  have heq : (OMA.S_oeis_a355187.a n : ℝ) / (10 : ℝ) ^ n - 15 / 16 =
      (16 * (OMA.S_oeis_a355187.a n : ℝ) - 15 * (10 : ℝ) ^ n) /
        (16 * (10 : ℝ) ^ n) := by
    field_simp
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hd]
  apply (div_lt_div_iff₀ hd (by positivity)).mpr
  simpa only [one_mul, mul_comm] using h
