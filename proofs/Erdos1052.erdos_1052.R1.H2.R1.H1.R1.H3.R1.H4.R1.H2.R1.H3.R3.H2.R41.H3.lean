import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41

/-! The largest prime factor of a unitary perfect number divides one plus its
exact power of two or one plus a repeated odd prime power. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hd : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← prod_eq_two_mul hn] at hd
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
  change P ∣ 1 + r ^ n.factorization r at hdiv
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [fact2_eq, Nat.add_comm] using hdiv
  right
  refine ⟨r, hr, hr2, ?_, hdiv⟩
  by_contra hsmall
  have hpos := fact_pos hr
  have he : n.factorization r = 1 := by omega
  rw [he, pow_one] at hdiv
  have hrprime := Nat.prime_of_mem_primeFactors hr
  have hrle := hmax r hr
  have hrlower := hrprime.two_le
  have hP2 : P ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hrprime.eq_two_or_odd'.resolve_left hr2
  have hdouble : 1 + r = 2 * (k + 1) := by omega
  rw [hdouble] at hdiv
  have hhalf := (cop2 hprime hP2).dvd_of_dvd_mul_left hdiv
  have hle := Nat.le_of_dvd (Nat.zero_lt_succ k) hhalf
  omega
