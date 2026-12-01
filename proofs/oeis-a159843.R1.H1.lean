import OMAReductions.R_oeis_a159843_R1

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNN : N ≥ N₀ := le_trans (le_max_left N₀ 1) hN
  have hint := hN₀ N hNN
  set C := OMA.S_oeis_a159843.countSumTwoRatCubes N with hC
  have hreal : ((k : ℝ) + 1) * |2 * (C : ℝ) - (N : ℝ)| < 2 * (N : ℝ) := by
    have h2 : (((((k : ℤ) + 1) * |2 * ((C : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| : ℤ) : ℝ)) <
        ((2 * ((N : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at h2
    simpa using h2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist : |(C : ℝ) / (N : ℝ) - 1 / 2| =
      |2 * (C : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) := by
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    rw [show |(C : ℝ) / (N : ℝ) - 1 / 2| =
        |(2 * (C : ℝ) - (N : ℝ)) / (2 * (N : ℝ))| by congr 1; field_simp]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  have hlt : |2 * (C : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ)) hkpos]
    nlinarith [hreal]
  rw [Real.dist_eq, hdist]
  exact lt_trans hlt hk
