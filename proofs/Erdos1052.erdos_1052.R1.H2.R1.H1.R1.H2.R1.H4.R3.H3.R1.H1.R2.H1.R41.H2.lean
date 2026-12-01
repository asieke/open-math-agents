import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hexp
  obtain ⟨hp_prime, _, hn_ne_zero⟩ := Nat.mem_primeFactors.mp hp
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    simpa only [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hexp, pow_one,
      Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hr_dvd, j, hj⟩
  · exact hpow
  · have hr_ne_two : r ≠ 2 := by omega
    have hr_not_dvd_two : ¬ r ∣ 2 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      have := hr.two_le
      omega
    have hr_dvd_n := (hr.dvd_mul.mp (hr_dvd.trans hdvd)).resolve_left hr_not_dvd_two
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hr_dvd_n, hn_ne_zero⟩) hr_ne_two
    obtain ⟨k, hk⟩ := hp_prime.eq_two_or_odd'.resolve_left hp_ne_two
    rw [show p + 1 = 2 * (k + 1) by omega] at hr_dvd
    have hr_half := (hr.dvd_mul.mp hr_dvd).resolve_left hr_not_dvd_two
    have := Nat.le_of_dvd (Nat.succ_pos k) hr_half
    have := hp_prime.two_le
    omega
