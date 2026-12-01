import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41

/-! The largest prime factor of a unitary perfect number divides one of the factors
in its unitary divisor sum. An odd prime of exponent one cannot supply that factor. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos fact2_eq cop2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [fact2_eq, Nat.add_comm] using hd)
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    by_contra hsmall
    have he := fact_pos hr
    rw [show n.factorization r = 1 by omega, pow_one] at hd
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hcop := cop2 hprime (by omega)
    rw [show 1 + r = 2 * (k + 1) by omega] at hd
    have hle := Nat.le_of_dvd (Nat.succ_pos k) (hcop.dvd_of_dvd_mul_left hd)
    omega
