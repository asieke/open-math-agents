import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J h
  refine isBigO_iff.mpr ⟨((2 * C : ℕ) : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ J)] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  let j := Nat.log 2 x
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hx
  have upper := Nat.lt_pow_succ_log_self (b := 2) (by decide) x
  have sum_bound : ∑ i ∈ range (x + 1), a i ≤ C * 2 ^ (j + 1) :=
    (sum_le_sum_of_subset (range_subset_range.mpr (Nat.succ_le_succ upper.le))).trans
      (h _ (Nat.le_succ_of_le hj))
  have scale := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hxpos.ne')
  rw [pow_succ] at sum_bound
  have bound : ∑ i ∈ range (x + 1), a i ≤ (2 * C) * x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using sum_bound.trans (Nat.mul_le_mul_left C scale)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast bound
