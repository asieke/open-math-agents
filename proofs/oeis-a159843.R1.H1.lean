import OMAReductions.R_oeis_a159843_R1

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hint := hN₀ N ((le_max_left _ _).trans hN)
  set C := OMA.S_oeis_a159843.countSumTwoRatCubes N with hC
  have hreal : ((k : ℝ) + 1) * |2 * (C : ℝ) - (N : ℝ)| < 2 * (N : ℝ) := by
    simp only [one_mul] at hint
    exact_mod_cast hint
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist : |(C : ℝ) / (N : ℝ) - 1 / 2| =
      |2 * (C : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * N), ← abs_div]
    congr 1
    field_simp
  have hlt : |2 * (C : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ)) hkpos]
    nlinarith [hreal]
  rw [Real.dist_eq, hdist]
  exact lt_trans hlt hk
