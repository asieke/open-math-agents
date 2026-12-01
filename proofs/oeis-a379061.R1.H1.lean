import OMAReductions.R_oeis_a379061_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a379061_R1.H1 := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hme : (1 : ℝ) ≤ ε * ((m : ℝ) + 1) := by
      have hlt : (1 : ℝ) < ε * ((m : ℝ) + 1) := (div_lt_iff₀ hmpos).mp hm
      exact hlt.le
    filter_upwards [h1 m, eventually_ge_atTop (1 : ℕ)] with n hnInt hn1
    have hn : (0 : ℝ) < (n : ℝ) := by
      have hnpos : 0 < n := hn1
      exact_mod_cast hnpos
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ ((m : ℝ) + 2) * (n : ℝ) := by
      exact_mod_cast hnInt
    rw [div_le_iff₀ hn]
    have hprod : (0 : ℝ) ≤ (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) :=
      mul_nonneg hn.le (by linarith [hme])
    have heq : ((m : ℝ) + 1) * ((1 + ε) * (n : ℝ) - (OMA.S_oeis_a379061.a n : ℝ)) =
        (((m : ℝ) + 2) * (n : ℝ) - ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ)) +
          (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) := by ring
    have hmul : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((1 + ε) * (n : ℝ) - (OMA.S_oeis_a379061.a n : ℝ)) := by
      rw [heq]
      exact add_nonneg (by linarith [hR]) hprod
    have hnonneg := nonneg_of_mul_nonneg_right hmul hmpos
    linarith [hnonneg]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hme : (1 : ℝ) ≤ ε * ((m : ℝ) + 1) := by
      have hlt : (1 : ℝ) < ε * ((m : ℝ) + 1) := (div_lt_iff₀ hmpos).mp hm
      exact hlt.le
    refine ((h2 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    intro n hn
    obtain ⟨hnInt, hn1⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by
      have hnpos : 0 < n := hn1
      exact_mod_cast hnpos
    have hR : (m : ℝ) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hnInt
    rw [le_div_iff₀ hnR]
    have hprod : (0 : ℝ) ≤ (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) :=
      mul_nonneg hnR.le (by linarith [hme])
    have heq : ((m : ℝ) + 1) * ((OMA.S_oeis_a379061.a n : ℝ) - (1 - ε) * (n : ℝ)) =
        (((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) - (m : ℝ) * (n : ℝ)) +
          (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) := by ring
    have hmul : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((OMA.S_oeis_a379061.a n : ℝ) - (1 - ε) * (n : ℝ)) := by
      rw [heq]
      exact add_nonneg (by linarith [hR]) hprod
    have hnonneg := nonneg_of_mul_nonneg_right hmul hmpos
    linarith [hnonneg]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hme : (1 : ℝ) ≤ ε * ((m : ℝ) + 1) := by
      have hlt : (1 : ℝ) < ε * ((m : ℝ) + 1) := (div_lt_iff₀ hmpos).mp hm
      exact hlt.le
    filter_upwards [h3 m, eventually_ge_atTop (1 : ℕ)] with n hnInt hn1
    have hn : (0 : ℝ) < (n : ℝ) := by
      have hnpos : 0 < n := hn1
      exact_mod_cast hnpos
    have hR : -(((m : ℝ) + 2) * (n : ℝ)) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) := by
      exact_mod_cast hnInt
    rw [le_div_iff₀ hn]
    have hprod : (0 : ℝ) ≤ (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) :=
      mul_nonneg hn.le (by linarith [hme])
    have heq : ((m : ℝ) + 1) * ((OMA.S_oeis_a379061.a n : ℝ) - (-1 - ε) * (n : ℝ)) =
        (((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) - (-(((m : ℝ) + 2) * (n : ℝ)))) +
          (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) := by ring
    have hmul : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((OMA.S_oeis_a379061.a n : ℝ) - (-1 - ε) * (n : ℝ)) := by
      rw [heq]
      exact add_nonneg (by linarith [hR]) hprod
    have hnonneg := nonneg_of_mul_nonneg_right hmul hmpos
    linarith [hnonneg]
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hme : (1 : ℝ) ≤ ε * ((m : ℝ) + 1) := by
      have hlt : (1 : ℝ) < ε * ((m : ℝ) + 1) := (div_lt_iff₀ hmpos).mp hm
      exact hlt.le
    refine ((h4 m).and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    intro n hn
    obtain ⟨hnInt, hn1⟩ := hn
    have hnR : (0 : ℝ) < (n : ℝ) := by
      have hnpos : 0 < n := hn1
      exact_mod_cast hnpos
    have hR : ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ) ≤ -((m : ℝ) * (n : ℝ)) := by
      exact_mod_cast hnInt
    rw [div_le_iff₀ hnR]
    have hprod : (0 : ℝ) ≤ (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) :=
      mul_nonneg hnR.le (by linarith [hme])
    have heq : ((m : ℝ) + 1) * ((-1 + ε) * (n : ℝ) - (OMA.S_oeis_a379061.a n : ℝ)) =
        (-((m : ℝ) * (n : ℝ)) - ((m : ℝ) + 1) * (OMA.S_oeis_a379061.a n : ℝ)) +
          (n : ℝ) * (ε * ((m : ℝ) + 1) - 1) := by ring
    have hmul : (0 : ℝ) ≤ ((m : ℝ) + 1) * ((-1 + ε) * (n : ℝ) - (OMA.S_oeis_a379061.a n : ℝ)) := by
      rw [heq]
      exact add_nonneg (by linarith [hR]) hprod
    have hnonneg := nonneg_of_mul_nonneg_right hmul hmpos
    linarith [hnonneg]
