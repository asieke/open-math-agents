import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R1_H3_R41

/-! The largest prime factor of a unitary perfect number divides a shifted prime power.
For an odd prime of exponent one, half its successor is already too small. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R1_H3_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hdiv : P ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  rw [← hprod] at hdiv
  have hprime := Nat.prime_of_mem_primeFactors hP
  obtain ⟨r, hr, hdr⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hdr)
  · refine Or.inr ⟨r, hr, hr2, ?_, hdr⟩
    have hrprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hrprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    simp only [hone, pow_one] at hdr
    have hrP := hmax r hr
    have hrge := hrprime.two_le
    have hodd := hrprime.eq_two_or_odd.resolve_left hr2
    have hsplit : 1 + r = 2 * ((1 + r) / 2) := by omega
    rw [hsplit] at hdr
    rcases hprime.dvd_mul.mp hdr with ht | hh
    · have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    · have := Nat.le_of_dvd (by omega : 0 < (1 + r) / 2) hh
      omega
