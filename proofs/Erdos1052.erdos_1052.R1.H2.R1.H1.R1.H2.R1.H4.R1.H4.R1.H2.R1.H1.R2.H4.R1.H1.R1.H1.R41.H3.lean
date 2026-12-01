import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hPprime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPdvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hPdvdprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hPdvd 2
  obtain ⟨r, hrmem, hrdvd⟩ :=
    (Prime.dvd_finsetProd_iff hPprime.prime _).mp hPdvdprod
  by_cases hr2 : r = 2
  · left
    subst hr2
    rw [Nat.factorization_def n Nat.prime_two] at hrdvd
    have hcomm : (1 : ℕ) + 2 ^ padicValNat 2 n = 2 ^ padicValNat 2 n + 1 := add_comm _ _
    rwa [hcomm] at hrdvd
  · right
    refine ⟨r, hrmem, hr2, ?_, hrdvd⟩
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrmem
    have hrdvdn : r ∣ n := Nat.dvd_of_mem_primeFactors hrmem
    have hepos : 0 < n.factorization r :=
      hrprime.factorization_pos_of_dvd hn0 hrdvdn
    by_contra hlt
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one] at hrdvd
    have hrle : r ≤ P := hmax r hrmem
    have hrge : 2 ≤ r := hrprime.two_le
    have hPge : 2 ≤ P := hPprime.two_le
    have hP2 : P ≠ 2 := by
      intro h
      omega
    have hrodd : Odd r := hrprime.odd_of_ne_two hr2
    obtain ⟨t, ht⟩ := hrodd
    have hform : (1 : ℕ) + r = 2 * (t + 1) := by omega
    rw [hform] at hrdvd
    rcases (hPprime.dvd_mul.mp hrdvd) with h | h
    · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) h
      omega
    · have hle : P ≤ t + 1 := Nat.le_of_dvd (by omega) h
      omega
