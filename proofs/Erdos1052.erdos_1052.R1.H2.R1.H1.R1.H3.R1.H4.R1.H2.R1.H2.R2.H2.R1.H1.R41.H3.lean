import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides one plus its power of two
or one plus a repeated odd prime power. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hd : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hdiv⟩ := hprime.prime.exists_mem_finset_dvd hd
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [fact2_eq, Nat.add_comm] using hdiv)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdiv⟩
    have he := fact_pos hr
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    change P ∣ 1 + r ^ n.factorization r at hdiv
    rw [hone, pow_one] at hdiv
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hrle := hmax r hr
    have hrlow := hrprime.two_le
    have hP2 : P ≠ 2 := by omega
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    have hsum : 1 + r = 2 * (k + 1) := by omega
    rw [hsum] at hdiv
    have hkdiv := (cop2 hprime hP2).dvd_of_dvd_mul_left hdiv
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hkdiv
    omega
