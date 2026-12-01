import OMAReductions.R_oeis_a294647_R1

theorem OMA.solution : OMA.R_oeis_a294647_R1.H1 := by
  intro bounds a ha
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := bounds a ha k
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn₀ : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  let c := ((Finset.Icc 1 n).filter (fun i => a i = 1)).card
  have hZ : ((k : ℤ) + 1) * |2 * (c : ℤ) - n| < 2 * (n : ℤ) := by
    simpa only [one_mul] using hN n ((le_max_left N 1).trans hn)
  have hR : ((k : ℝ) + 1) * |2 * (c : ℝ) - n| < 2 * (n : ℝ) := by
    exact_mod_cast hZ
  refine lt_trans ?_ hk
  rw [Real.dist_eq]
  change |(c : ℝ) / n - 1 / 2| < 1 / ((k : ℝ) + 1)
  have heq : (c : ℝ) / n - 1 / 2 = (2 * (c : ℝ) - n) / (2 * n) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (show 0 < 2 * (n : ℝ) by positivity)]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul, mul_comm _ ((k : ℝ) + 1)] using hR
