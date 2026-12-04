import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  dsimp
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro y
    calc
      2 * (0 : ℝ) ^ 2 = 0 := by norm_num
      _ ≤ 2 * y ^ 2 := mul_nonneg (by norm_num) (sq_nonneg y)
  · have hd (z : ℝ) : deriv (fun t : ℝ => 2 * t ^ 2) z = 4 * z := by
      convert (((hasDerivAt_id z).pow 2).const_mul (2 : ℝ)).deriv using 1 <;>
        norm_num [← mul_assoc]
    intro n
    rw [hd, pow_succ]
    ring
  · have hpow (n : ℕ) : (n : ℝ) + 1 ≤ (3 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    intro C hC
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
    have harg : 0 < (n : ℝ) + 1 := by positivity
    have hroot : C < Real.sqrt ((n : ℝ) + 1) :=
      (Real.lt_sqrt hC.le).2 (by linarith)
    refine ⟨n, ?_⟩
    rw [abs_pow, show |(-3 : ℝ)| = 3 by norm_num]
    calc
      C * Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 1) ^ 2 := by
        rw [pow_two]
        exact mul_lt_mul_of_pos_right hroot (Real.sqrt_pos.2 harg)
      _ = (n : ℝ) + 1 := Real.sq_sqrt harg.le
      _ ≤ (3 : ℝ) ^ n := hpow n
