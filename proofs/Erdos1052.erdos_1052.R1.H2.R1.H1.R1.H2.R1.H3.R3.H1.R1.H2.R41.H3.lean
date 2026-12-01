import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R41

/-! Proof of the largest-prime-factor statement. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hPdvd : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left 2
  obtain ⟨r, hr, hrdvd⟩ := (hPprime.prime.dvd_finsetProd_iff _).mp hPdvd
  by_cases hr2 : r = 2
  · left
    subst hr2
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    rw [hfac] at hrdvd
    rwa [add_comm] at hrdvd
  · right
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_cases he2 : 2 ≤ n.factorization r
    · exact ⟨r, hr, hr2, he2, hrdvd⟩
    · exfalso
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hrdvd
      have hrle : r ≤ P := hmax r hr
      have hrge : 2 ≤ r := hrprime.two_le
      have hPge : 2 ≤ P := hPprime.two_le
      have hPne2 : P ≠ 2 := by
        rintro rfl
        apply hr2
        omega
      have hPndvd : ¬ P ∣ 2 := by
        intro h
        have hle := Nat.le_of_dvd (by norm_num) h
        omega
      have hrodd : Odd r := hrprime.odd_of_ne_two hr2
      obtain ⟨k, hk⟩ := hrodd
      have hfactor : 1 + r = 2 * (k + 1) := by omega
      rw [hfactor] at hrdvd
      rcases hPprime.dvd_mul.mp hrdvd with h | h
      · exact hPndvd h
      · have hle : P ≤ k + 1 := Nat.le_of_dvd (by omega) h
        omega
