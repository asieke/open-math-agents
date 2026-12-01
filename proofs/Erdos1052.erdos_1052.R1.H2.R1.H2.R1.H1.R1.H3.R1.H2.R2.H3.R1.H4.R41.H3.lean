import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H4_R41.H3 := by
  intro n P hn hP hmax
  have hn0 : n ≠ 0 := hn.2.ne'
  have hPp : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hPd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hprod : P ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hPd 2
  obtain ⟨r, hrm, hrd⟩ := (Prime.dvd_finsetProd_iff hPp.prime _).mp hprod
  by_cases hr2 : r = 2
  · left
    rw [hr2, Nat.factorization_def n Nat.prime_two, add_comm] at hrd
    exact hrd
  · right
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
    have hepos : 0 < n.factorization r :=
      hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hrm)
    refine ⟨r, hrm, hr2, ?_, hrd⟩
    by_contra hlt
    have he1 : n.factorization r = 1 := by omega
    rw [he1, pow_one] at hrd
    obtain ⟨t, ht⟩ := hrp.odd_of_ne_two hr2
    have hrle : r ≤ P := hmax r hrm
    have htpos : 0 < t := by
      have h2le := hrp.two_le
      omega
    have hdvd : P ∣ 2 * (t + 1) := by
      have hsum : 1 + r = 2 * (t + 1) := by omega
      rwa [hsum] at hrd
    rcases hPp.dvd_mul.mp hdvd with h2 | hk
    · have hle2 : P ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    · have hle : P ≤ t + 1 := Nat.le_of_dvd (by omega) hk
      omega
