import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H2_R41

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if it occurs once. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hshift : p + 1 ∣ 2 * n := by
    rw [← hprod]
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  obtain hpow | ⟨r, hr, hrshift, hrodd⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1)
  · exact hpow
  · obtain ⟨j, hj⟩ := hrodd
    have hr2 : 2 < r := by have := hr.two_le; omega
    have hrnd : ¬ r ∣ 2 := fun hd => (Nat.not_le.mpr hr2) (Nat.le_of_dvd (by decide) hd)
    have hrn := (hr.dvd_mul.mp (hrshift.trans hshift)).resolve_left hrnd
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩) (ne_of_gt hr2)
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    have hhalf : r ∣ k + 1 := by
      rw [show p + 1 = 2 * (k + 1) by omega] at hrshift
      exact (hr.dvd_mul.mp hrshift).resolve_left hrnd
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    omega
