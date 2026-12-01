import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41

/-! The largest prime factor of a unitary perfect number divides one of the prime-power
contributions to its unitary divisor sum. An odd prime occurring once contributes an even
number whose half is smaller than the largest prime factor. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hd : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← hsum] at hd
  have hprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, hfactor⟩ := hprime.prime.exists_mem_finset_dvd hd
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hfactor
  · right
    refine ⟨r, hr, hr2, ?_, hfactor⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have he := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hsplit : 1 + r = 2 * (k + 1) := by omega
    change P ∣ 1 + r ^ n.factorization r at hfactor
    rw [hone, pow_one, hsplit] at hfactor
    have hrle := hmax r hr
    have hrlower := hrprime.two_le
    rcases hprime.dvd_mul.mp hfactor with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
