import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41

/-! Proof that the largest prime factor of a unitary perfect number divides
the factor for two or for a repeated odd prime power. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hP) (dvd_mul_left n 2)
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at hPdvd
  obtain ⟨r, hr, hdiv⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hdiv
    rwa [add_comm] at hdiv
  · have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r := by
      have hmem : r ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact hr
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    by_cases he : 2 ≤ n.factorization r
    · exact Or.inr ⟨r, hr, hr2, he, hdiv⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hdiv
      have hrle : r ≤ P := hmax r hr
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      obtain ⟨k, hk⟩ := hrodd
      have hkpos : 1 ≤ k := by
        have h2le := hrprime.two_le
        omega
      have hrew : 1 + r = 2 * (k + 1) := by omega
      rw [hrew] at hdiv
      rcases (hPprime.dvd_mul).mp hdiv with hP2 | hPk
      · have hle := Nat.le_of_dvd (by norm_num) hP2
        omega
      · have hle := Nat.le_of_dvd (by omega) hPk
        omega
