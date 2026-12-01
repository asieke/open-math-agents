import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hP).2.2
  have hPdvd : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hPdvd
  obtain ⟨r, hr, hrdvd⟩ := (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac, add_comm] at hrdvd
    exact hrdvd
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have he2 : 2 ≤ n.factorization r := by
      by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hrdvd
      have hrge3 : 3 ≤ r := by
        have h2le := hrprime.two_le
        omega
      have hrleP : r ≤ P := hmax r hr
      obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
      have hsplit : 1 + r = 2 * (k + 1) := by omega
      rw [hsplit] at hrdvd
      rcases (hPprime.dvd_mul).mp hrdvd with hP2 | hPk
      · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) hP2
        omega
      · have hlek : P ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hPk
        omega
    exact ⟨r, hr, hr2, he2, hrdvd⟩
