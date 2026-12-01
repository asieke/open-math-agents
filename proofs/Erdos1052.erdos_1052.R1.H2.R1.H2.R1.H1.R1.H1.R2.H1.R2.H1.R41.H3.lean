import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : P ∣ 2 * n := (Nat.dvd_of_mem_primeFactors hP).trans (dvd_mul_left n 2)
  have hprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact hdvd
  obtain ⟨r, hr, hrP⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two, add_comm] at hrP
    exact hrP
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_cases he : 2 ≤ n.factorization r
    · exact ⟨r, hr, hr2, he, hrP⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hrP
      have hrle : r ≤ P := hmax r hr
      have hrge : 3 ≤ r := by
        have h2le := hrprime.two_le
        omega
      have hPge : 3 ≤ P := by omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      have h2dvd : 2 ∣ 1 + r := by
        rw [add_comm, ← even_iff_two_dvd]
        exact hrodd.add_one
      have hcop : Nat.Coprime P 2 := by
        rw [hPprime.coprime_iff_not_dvd]
        intro hdiv
        have hle2 := Nat.le_of_dvd (by norm_num) hdiv
        omega
      have hdivhalf : P ∣ (1 + r) / 2 := by
        apply hcop.dvd_of_dvd_mul_left
        rw [Nat.mul_div_cancel' h2dvd]
        exact hrP
      have hposhalf : 0 < (1 + r) / 2 := Nat.div_pos (by omega) (by norm_num)
      have hle := Nat.le_of_dvd hposhalf hdivhalf
      omega
