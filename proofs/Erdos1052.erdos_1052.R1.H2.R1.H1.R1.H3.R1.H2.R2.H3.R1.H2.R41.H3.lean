import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41

/-! A factor of the unitary divisor sum supplying the largest prime divisor. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R41.H3 := by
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
    have hone : n.factorization r = 1 := by omega
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrlower := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    have hd' : P ∣ r + 1 := by simpa only [hone, pow_one, Nat.add_comm] using hd
    have := two_mul_le hprime hP2 hrprime hr2 hd'
    omega
