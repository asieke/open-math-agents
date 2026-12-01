import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs exactly once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← hsum]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · have hrn : r ∣ n := hodd.coprime_two_right.dvd_of_dvd_mul_left (hrd.trans hdiv)
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd (2 : ℕ)) hodd
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩) hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.eq_two_or_odd'.resolve_left hp2
    have hhalf : r ∣ k + 1 := by
      apply hodd.coprime_two_right.dvd_of_dvd_mul_left
      rwa [show 2 * (k + 1) = p + 1 by omega]
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have := hprime.two_le
    omega
