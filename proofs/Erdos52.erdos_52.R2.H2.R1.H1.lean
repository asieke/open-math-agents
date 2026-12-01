import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1

/-! Recover the real exponent bounds from the integer moment hypothesis. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro moments ε hε _
  obtain ⟨k, hk⟩ := exists_nat_ge (max (3 : ℝ) (2 / ε))
  have hk3 : 3 ≤ k := by
    exact_mod_cast (le_max_left (3 : ℝ) (2 / ε)).trans hk
  have hmoment : 2 ≤ (k : ℝ) * ε :=
    (div_le_iff₀ hε).mp ((le_max_right (3 : ℝ) (2 / ε)).trans hk)
  have hk0 : k ≠ 0 := by omega
  obtain ⟨K, M, hM, hA⟩ := moments k hk3
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨K, 1 / (M : ℝ), by positivity, ?_⟩
  intro A hcard hsmall
  have hone : 1 ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hpower (t : ℝ) (p : ℕ) (ht : t * (k : ℝ) ≤ (p : ℝ)) :
      ((A.card : ℝ) ^ t) ^ k ≤ (A.card : ℝ) ^ p := by
    simpa only [Real.rpow_mul (by positivity : 0 ≤ (A.card : ℝ)), Real.rpow_natCast]
      using Real.rpow_le_rpow_of_exponent_le hone ht
  have hin := hpower (2 - ε) (2*k-2) (by
    rw [Nat.cast_sub (by omega)]
    push_cast
    nlinarith)
  have hout := hpower (2 - ε / 2) (2*k-1) (by
    rw [Nat.cast_sub (by omega)]
    push_cast
    nlinarith)
  let s := max (A + A).card (A * A).card
  have hs : (s : ℝ) < 1 / (M : ℝ) * (A.card : ℝ) ^ (2 - ε) := by
    simpa [s] using hsmall
  have hscaled := mul_lt_mul_of_pos_left hs hMpos
  rw [one_div, ← mul_assoc, mul_inv_cancel₀ hMpos.ne', one_mul] at hscaled
  have hstrict := (pow_lt_pow_left₀ hscaled (by positivity) hk0).trans_le hin
  have hint : (M * s) ^ k < A.card ^ (2*k-2) := by exact_mod_cast hstrict
  obtain ⟨I, a, d, hd, hI, hsize⟩ := hA A hcard hint
  refine ⟨I, a, d, hd, hI, le_of_pow_le_pow_left₀ hk0 (by positivity) (hout.trans ?_)⟩
  exact_mod_cast hsize
