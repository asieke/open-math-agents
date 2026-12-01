import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

/-! Taking the k-th root of the integer moment bound. -/

lemma aux_rpow_pow (k n : ℕ) (hk : 1 ≤ k) :
    ((n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k = (n : ℝ) ^ (2 * k - 1) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hexp : (2 - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
    have h1 : (2 - 1 / (k : ℝ)) * (k : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [sub_mul, one_div, inv_mul_cancel₀ hkR]
    have h2 : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [h1, h2]
  calc ((n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k
      = ((n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ ((k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
    _ = (n : ℝ) ^ ((2 - 1 / (k : ℝ)) * (k : ℝ)) := by
        rw [← Real.rpow_mul hn]
    _ = (n : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ)) := by
        rw [hexp]
    _ = (n : ℝ) ^ (2 * k - 1) := by
        rw [Real.rpow_natCast]

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  intro h
  obtain ⟨k, A, hk, hA, hbound⟩ := h
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), (A : ℝ), ?_, ?_, ?_, ?_⟩
  · exact one_div_pos.mpr hkpos
  · exact (div_le_one hkpos).mpr hk1
  · exact_mod_cast hA
  · intro n m G S hn hC hK hdeg hF
    have hnat := hbound n m G S hn hC hK hdeg hF
    have hreal : (S.card : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
      exact_mod_cast hnat
    have hynonneg : (0 : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg A)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) hynonneg
    rw [mul_pow, aux_rpow_pow k n hk]
    exact hreal
