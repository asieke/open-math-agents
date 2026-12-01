import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk, hA, bound⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  refine ⟨1 / (k : ℝ), A, one_div_pos.mpr hp, (div_le_one hp).mpr hk', by exact_mod_cast hA, ?_⟩
  intro n m G S hn hc hi hd hf
  have exponent : (2 - 1 / (k : ℝ)) * k = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', Nat.cast_sub (by omega)]
    push_cast
    rfl
  apply le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), exponent, Real.rpow_natCast]
  exact_mod_cast bound n m G S hn hc hi hd hf
