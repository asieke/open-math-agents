import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41

/-!
Largest prime factor of a unitary perfect number
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R2_H3_R41.H3 := by
  intro n P hn hP htop
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne']
    exact hsum
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hPr⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hPdvd
  by_cases hr2 : r = 2
  · subst hr2
    left
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac] at hPr
    rwa [add_comm] at hPr
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_cases he : 2 ≤ n.factorization r
    · exact ⟨r, hr, hr2, he, hPr⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hPr
      have hrle : r ≤ P := htop r hr
      have hrge : 3 ≤ r := by
        have h2le := hrprime.two_le
        omega
      obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
      have hPdvd2 : P ∣ 2 * (k + 1) := by
        have hform : 1 + r = 2 * (k + 1) := by omega
        rwa [hform] at hPr
      rcases hPprime.dvd_mul.mp hPdvd2 with hP2 | hPk
      · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) hP2
        omega
      · have hle : P ≤ k + 1 := Nat.le_of_dvd (by omega) hPk
        omega
