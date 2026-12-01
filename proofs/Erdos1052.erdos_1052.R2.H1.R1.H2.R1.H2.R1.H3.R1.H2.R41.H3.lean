import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R41

/-! The largest prime factor of a unitary perfect number divides one plus its power of two
or one plus a repeated odd prime power in its factorization. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hd : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← hsum, hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨r, hr, hdiv⟩ := hd
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdiv
  · right
    refine ⟨r, hr, hr2, ?_, hdiv⟩
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hdiv
    by_cases heq : r = P
    · subst r
      exact hp.not_dvd_one (Nat.dvd_add_self_right.mp hdiv)
    · have hle := hmax r hr
      have hbound := Nat.le_of_dvd (by omega : 0 < 1 + r) hdiv
      have hodd := hrp.eq_two_or_odd.resolve_left hr2
      have hpar := hp.eq_two_or_odd
      have hrmin := hrp.two_le
      omega
