import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

/-! The dyadic budget implies the real logarithmic bound on the number of distances. -/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity : 0 < 1 / ε) hk
  have hscale : 1 ≤ (k : ℝ) * ε := ((div_lt_iff₀ hε).mp hk).le
  refine ⟨k, by exact_mod_cast hkpos, ?_⟩
  intro n d hn hbudget
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog := Real.log_pos hn'
  have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hdyadic : Real.log n ≤ (Nat.log 2 n : ℝ) + 1 := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < n) hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    have htwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h.trans (mul_le_of_le_one_right (by positivity) htwo)
  have hbudget' : ((k : ℝ) * d) ^ 2 * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast hbudget
  have hroot : (k : ℝ) * d * (Real.log n).sqrt ≤ n := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hlog.le]
    exact (mul_le_mul_of_nonneg_left hdyadic (sq_nonneg _)).trans hbudget'
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hlog)).mpr
  calc
    (d : ℝ) * (Real.log n).sqrt ≤ (k * ε) * (d * (Real.log n).sqrt) :=
      le_mul_of_one_le_left (by positivity) hscale
    _ = ε * (k * d * (Real.log n).sqrt) := by ring
    _ ≤ ε * n := mul_le_mul_of_nonneg_left hroot hε.le
