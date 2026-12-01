import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

/-! An eventual bound for three iterated dyadic logarithms. -/

open Filter

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have half_le : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  have bound (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    calc
      (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
        simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb n 2
      _ ≤ 2 * Real.log n := by
        apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
        linarith only [mul_le_mul_of_nonneg_left half_le (Real.log_natCast_nonneg n)]
  have step (n : ℕ) (x : ℝ) (hx : 1 ≤ x) (hn : (n : ℝ) ≤ x * x) :
      (Nat.log 2 n : ℝ) ≤ 4 * Real.log x := by
    obtain rfl | hn₀ := eq_or_ne n 0
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.log_nonneg hx)
    have hx₀ : x ≠ 0 := by linarith
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)) hn
    rw [Real.log_mul hx₀ hx₀] at hlog
    linarith only [bound n, hlog]
  have h₁ : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h₁
  unfold OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1
  filter_upwards [h₁.eventually_ge_atTop 2, h₂.eventually_ge_atTop 4] with k hk hk'
  change 2 ≤ Real.log (k : ℝ) at hk
  change 4 ≤ Real.log (Real.log (k : ℝ)) at hk'
  have second := step (Nat.log 2 k) (Real.log k) (by linarith)
    ((bound k).trans (mul_le_mul_of_nonneg_right hk (by linarith)))
  apply step (Nat.log 2 (Nat.log 2 k)) (Real.log (Real.log k)) (by linarith)
  exact second.trans (mul_le_mul_of_nonneg_right hk' (by linarith))
