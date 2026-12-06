import OMAStatements.S_oeis_a218851

lemma oma_A_diff (n : ℕ) :
    ((n : ℝ) + 2 + Real.sin ((n : ℝ) + 2) / (2 * Real.sin (1 / 2)))
      - ((n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)))
      = 2 + 2 * Real.cos ((n : ℝ) + 1) * Real.cos (1 / 2) := by
  have hs : 0 < Real.sin (1 / 2 : ℝ) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.pi_gt_three])
  have h1 : Real.sin ((n : ℝ) + 2) - Real.sin (n : ℝ)
      = 2 * Real.cos ((n : ℝ) + 1) * Real.sin 1 := by
    have e1 : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
    have e2 : (n : ℝ) = ((n : ℝ) + 1) - 1 := by ring
    rw [e1]
    conv_lhs => rw [e2]
    rw [Real.sin_add, Real.sin_sub]; ring
  have h2 : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    have := Real.sin_two_mul (1 / 2 : ℝ)
    norm_num at this
    exact this
  have : Real.sin ((n : ℝ) + 2) = Real.sin (n : ℝ) + 2 * Real.cos ((n : ℝ) + 1) * Real.sin 1 := by
    linarith
  rw [this, h2]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro h
  have hc : Real.cos (1 / 2) < 1 := by
    rw [← Real.cos_zero]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi_div_two <;> norm_num [Real.pi_gt_three] <;>
      linarith [Real.pi_gt_three]
  set c : ℝ := 2 - 2 * Real.cos (1 / 2) with hcdef
  have cpos : 0 < c := by rw [hcdef]; linarith
  have hs : 0 < Real.sin (1 / 2 : ℝ) := Real.sin_pos_of_pos_of_lt_pi (by norm_num)
    (by linarith [Real.pi_gt_three])
  have hs2 : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 < Real.sin (1 / 2) :=
    Real.sin_gt_sub_cube (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ≤ N ∧ Real.exp (3 / c) < N := by
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (3 / c))
    exact ⟨max M 2, le_max_right _ _, lt_of_lt_of_le hM (by exact_mod_cast le_max_left _ _)⟩
  have key := h 2 ![1, 2] (by norm_num) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) (by
    intro i; fin_cases i <;> simp)
  apply key
  apply Set.Finite.subset (Set.finite_lt_nat N)
  rintro n ⟨hn1, hn⟩
  by_contra hnN
  have hnN : N ≤ n := not_lt.mp hnN
  have h2 := hn ⟨1, by norm_num⟩
  simp only [OMA.S_oeis_a218851.sequence] at h2
  simp at h2
  simp only [inv_eq_one_div] at h2
  have hd := oma_A_diff n
  have hcos : 0 < Real.cos (1 / 2 : ℝ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hcn := Real.neg_one_le_cos ((n : ℝ) + 1)
  have hsn := Real.neg_one_le_sin (n : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans hN.1 hnN
  have hA0 : 0 ≤ (n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)) := by
    have : -2 ≤ Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)) := by
      rw [le_div_iff₀ (by positivity)]
      norm_num at hs2
      nlinarith
    linarith
  have hdc : c ≤ ((n : ℝ) + 2 + Real.sin ((n : ℝ) + 2) / (2 * Real.sin (1 / 2)))
      - ((n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2))) := by
    rw [hd, hcdef]; nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hL02 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log hn0 (by linarith)
  have hL3 : 3 / c < Real.log ((n : ℝ) + 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have : (N : ℝ) ≤ n := by exact_mod_cast hnN
    linarith [hN.2]
  have hL3' : 3 < Real.log ((n : ℝ) + 2) * c := (div_lt_iff₀ cpos).mp hL3
  have hL2pos : 0 < Real.log ((n : ℝ) + 2) := by
    have : 0 < 3 / c := by positivity
    linarith
  generalize hA0d : (n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)) = A0 at *
  generalize hA2d : (n : ℝ) + 2 + Real.sin ((n : ℝ) + 2) / (2 * Real.sin (1 / 2)) = A2 at *
  generalize Real.log (n : ℝ) = L0 at *
  generalize Real.log ((n : ℝ) + 2) = L2 at *
  have hfl : ⌊A2 * L2⌋ = ⌊A0 * L0⌋ + 2 := by omega
  have hfl' : (⌊A2 * L2⌋ : ℝ) = (⌊A0 * L0⌋ : ℝ) + 2 := by exact_mod_cast hfl
  have h3 := Int.lt_floor_add_one (A2 * L2)
  have h4 := Int.floor_le (A0 * L0)
  have m1 : 0 ≤ (A2 - A0 - c) * L2 := mul_nonneg (by linarith) hL2pos.le
  have m2 : 0 ≤ A0 * (L2 - L0) := mul_nonneg hA0 (by linarith)
  nlinarith
