import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_trans (Nat.dvd_of_mem_primeFactors hP) (dvd_mul_left n 2)
  obtain ⟨r, hr, hPr⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hpad : padicValNat 2 n = n.factorization 2 :=
      (Nat.factorization_def n Nat.prime_two).symm
    rw [hpad, add_comm]
    exact hPr
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have he_pos : 0 < n.factorization r := by
      have hsupp : r ∈ n.factorization.support := by
        rw [Nat.support_factorization]
        exact hr
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
    by_cases he : 2 ≤ n.factorization r
    · exact ⟨r, hr, hr2, he, hPr⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hPr
      have hrle : r ≤ P := hmax r hr
      have hr3 : 3 ≤ r := by
        have h2 := hrprime.two_le
        omega
      have hPne2 : P ≠ 2 := by omega
      obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
      have hPr2 : P ∣ 2 * (k + 1) := by
        have heq : 1 + r = 2 * (k + 1) := by omega
        rwa [heq] at hPr
      have hPk : P ∣ k + 1 := by
        rcases (Nat.Prime.dvd_mul hPprime).mp hPr2 with h | h
        · exfalso
          have hle2 := Nat.le_of_dvd (by norm_num) h
          have hge2 := hPprime.two_le
          omega
        · exact h
      have hle := Nat.le_of_dvd (by omega : 0 < k + 1) hPk
      omega
