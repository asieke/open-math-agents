import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs exactly once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hsucc : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hnot : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hsucc)).resolve_left hnot
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    rw [show p + 1 = 2 * (k + 1) by omega] at hd
    have hsmall := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hd).resolve_left hnot)
    have htwo := hprime.two_le
    omega
