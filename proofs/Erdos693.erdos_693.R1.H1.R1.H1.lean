import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A product in each prescribed block gives the required quotient crossing. -/

open Filter

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  obtain ⟨B, hB, hwidth, hgrid⟩ := hn
  refine ⟨B, hB, ?_, ?_⟩
  · have hthree : 1 ≤ Real.log 3 :=
      (Real.le_log_iff_exp_le (by norm_num)).2 Real.exp_one_lt_three.le
    have hlog : (Nat.log 3 n : ℝ) ≤ Real.log n := calc
      (Nat.log 3 n : ℝ) ≤ Real.logb 3 n := Real.natLog_le_logb n 3
      _ ≤ Real.log n := div_le_self (Real.log_nonneg (by exact_mod_cast hn₁)) hthree
    calc
      (B : ℝ) ≤ (Nat.log 3 n : ℝ) ^ C := by exact_mod_cast hwidth
      _ ≤ (Real.log n) ^ C := pow_le_pow_left₀ (by positivity) hlog C
  · rintro m ⟨t, rfl⟩ hquot htop
    have hbot : (B + 1) * (n + 1) ≤ B * t :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp (Nat.succ_le_of_lt hquot)
    obtain ⟨q, d, hq, hqn, hnd, hd, hlo, hhi⟩ := hgrid t hbot htop
    refine ⟨q, hq, hqn, lt_of_lt_of_le (max_lt hnd ?_) (le_min hd ?_)⟩
    · exact (Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm q d] using hlo)
    · exact (Nat.le_div_iff_mul_le hq).2 (by simpa [Nat.mul_comm q d] using hhi)
