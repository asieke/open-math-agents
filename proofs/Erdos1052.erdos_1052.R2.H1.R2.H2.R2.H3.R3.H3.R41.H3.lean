import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41

/-! The largest prime factor of a unitary perfect number divides a term of its
unitary divisor product coming from 2 or from a repeated odd prime factor. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have hdiv : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  have hprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] using hd
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have he := hrprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hd
    have hrP := hmax r hr
    have hrge := hrprime.two_le
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hdouble : 1 + r = 2 * (k + 1) := by omega
    rw [hdouble] at hd
    rcases hprime.dvd_mul.mp hd with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
