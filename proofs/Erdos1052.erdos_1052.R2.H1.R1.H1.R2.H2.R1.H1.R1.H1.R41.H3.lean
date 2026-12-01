import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides a term in its unitary divisor sum product. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hd : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← hprod] at hd
  obtain ⟨r, hr, hfactor⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  change P ∣ 1 + r ^ n.factorization r at hfactor
  by_cases hr2 : r = 2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hfactor
  · refine Or.inr ⟨r, hr, hr2, ?_, hfactor⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hepos := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have he : n.factorization r = 1 := by omega
    rw [he, pow_one] at hfactor
    obtain ⟨k, hk⟩ := hrprime.odd_of_ne_two hr2
    rw [show 1 + r = 2 * (k + 1) by omega] at hfactor
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    rcases hprime.dvd_mul.mp hfactor with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
