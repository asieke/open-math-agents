import OMAReductions.R_oeis_a379061_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have bound := ((div_lt_iff₀ hmpos).mp hm).le
    filter_upwards [h1 m, eventually_ge_atTop (1 : ℕ)] with n hnInt hn1
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hnInt
    rw [div_le_iff₀ hn]
    apply (mul_le_mul_iff_of_pos_left hmpos).mp
    nlinarith only [hR, mul_le_mul_of_nonneg_left bound hn.le]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have bound := ((div_lt_iff₀ hmpos).mp hm).le
    refine ((h2 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    intro n hn
    obtain ⟨hnInt, hn1⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    have hR : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hnInt
    rw [le_div_iff₀ hnR]
    apply (mul_le_mul_iff_of_pos_left hmpos).mp
    nlinarith only [hR, mul_le_mul_of_nonneg_left bound hnR.le]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have bound := ((div_lt_iff₀ hmpos).mp hm).le
    filter_upwards [h3 m, eventually_ge_atTop (1 : ℕ)] with n hnInt hn1
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    have hR : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hnInt
    rw [le_div_iff₀ hn]
    apply (mul_le_mul_iff_of_pos_left hmpos).mp
    nlinarith only [hR, mul_le_mul_of_nonneg_left bound hn.le]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have bound := ((div_lt_iff₀ hmpos).mp hm).le
    refine ((h4 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    intro n hn
    obtain ⟨hnInt, hn1⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n from hn1)
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hnInt
    rw [div_le_iff₀ hnR]
    apply (mul_le_mul_iff_of_pos_left hmpos).mp
    nlinarith only [hR, mul_le_mul_of_nonneg_left bound hnR.le]
