import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides one plus either
the power of two in its factorization or a repeated odd prime power. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hd
  · right
    refine ⟨r, hr, hr2, ?_, hd⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hd
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hmul : P ∣ 2 * (k + 1) := by rwa [show 2 * (k + 1) = 1 + r by omega]
    have hrP := hmax r hr
    have hrge := hrprime.two_le
    rcases hprime.dvd_mul.mp hmul with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
