import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.prod_eq_two_mul_up hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hrmem, hrdvd⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [add_comm]
    rw [← hfac]
    exact hrdvd
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hrdvd_n : r ∣ n := Nat.dvd_of_mem_primeFactors hrmem
    have hepos : 0 < n.factorization r := hrprime.factorization_pos_of_dvd hn0 hrdvd_n
    have hr_le_P : r ≤ P := hmax r hrmem
    have hr_ge : 3 ≤ r := by
      have h2le := hrprime.two_le
      omega
    have hege : 2 ≤ n.factorization r := by
      by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      have hPdvd_r1 : P ∣ r + 1 := by
        have h := hrdvd
        rw [he1, pow_one] at h
        rwa [add_comm] at h
      have hPle : P ≤ r + 1 := Nat.le_of_dvd (by omega) hPdvd_r1
      have hcases : P = r ∨ P = r + 1 := by omega
      rcases hcases with hPr | hPr1
      · subst hPr
        have h1 : P ∣ 1 := by
          have hsub : P ∣ (P + 1) - P := Nat.dvd_sub hPdvd_r1 (dvd_refl P)
          simpa using hsub
        have hle1 := Nat.le_of_dvd (by norm_num) h1
        omega
      · have hrodd : Odd r := hrprime.odd_of_ne_two hr2
        have hPeven : Even P := by
          rw [hPr1]
          exact hrodd.add_one
        have hPeq2 : P = 2 := (hPprime.even_iff).mp hPeven
        omega
    exact ⟨r, hrmem, hr2, hege, hrdvd⟩
