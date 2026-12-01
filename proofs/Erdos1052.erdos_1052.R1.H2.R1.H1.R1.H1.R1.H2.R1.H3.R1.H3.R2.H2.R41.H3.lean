import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H2_R41

/-! The largest prime factor of a unitary perfect number divides the factor supplied by
the power of two or by an odd prime with exponent at least two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R2_H2_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have he := hrprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hd
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hle := hmax r hr
    have hrmin := hrprime.two_le
    have hnot : ¬ P ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have heq : 1 + r = 2 * (k + 1) := by omega
    rw [heq] at hd
    have hhalf := (hprime.dvd_mul.mp hd).resolve_left hnot
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega
