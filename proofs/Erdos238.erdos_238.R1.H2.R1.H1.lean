import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

/-! Compare the logarithmic window with both bounds in the capped dyadic window. -/

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊, Nat.ceil_pos.mpr hA, ?_⟩
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left (4 * A)).def
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with x hx hbound
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have habs : |4 * A * (Real.log x)^2| ≤ x := by
    simpa only [Real.norm_eq_abs, id_eq, one_mul, abs_of_nonneg hx0.le] using hbound
  apply le_min
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    apply Nat.le_floor
    push_cast
    calc
      (⌊A * (Real.log x)^2⌋₊ : ℝ) * 4 ≤ (A * (Real.log x)^2) * 4 :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)
      _ = 4 * A * (Real.log x)^2 := by ring
      _ ≤ x := (le_abs_self _).trans habs
  · let k := Nat.log 2 (⌊x⌋₊ + 1) + 1
    have hpow : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ)^k := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) (⌊x⌋₊ + 1)).le
    have htwo : Real.log 2 ≤ 1 := calc
      Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
    have hlog : Real.log x ≤ (k : ℝ) := calc
      Real.log x ≤ Real.log ((2 : ℝ)^k) :=
        Real.log_le_log hx0 ((Nat.lt_floor_add_one x).le.trans hpow)
      _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k)
      _ = k := mul_one _
    apply Nat.floor_le_of_le
    change A * (Real.log x)^2 ≤ ((⌈A⌉₊ * k^2 : ℕ) : ℝ)
    push_cast
    exact mul_le_mul (Nat.le_ceil A) (pow_le_pow_left₀ (Real.log_nonneg hx) hlog 2)
      (sq_nonneg _) (Nat.cast_nonneg _)
