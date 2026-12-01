import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41

/-! The largest prime factor of a unitary perfect number divides one plus its
power of two or one plus an odd prime power of exponent at least two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hd
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hepos := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    change P ∣ 1 + r ^ n.factorization r at hd
    rw [he, pow_one] at hd
    have hrle := hmax r hr
    by_cases heq : r = P
    · subst r
      exact hprime.not_dvd_one (Nat.dvd_add_self_right.mp hd)
    · have hrOdd := hrprime.eq_two_or_odd.resolve_left hr2
      have hP2 : P ≠ 2 := by
        have := hrprime.two_le
        omega
      have hPOdd := hprime.eq_two_or_odd.resolve_left hP2
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + r) hd
      omega
