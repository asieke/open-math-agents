import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hshift : p + 1 ∣ 2 * n := by
    rw [← hprod]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrp, hodd⟩
  · exact hpow
  · exfalso
    have hr2 : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hnd : ¬ r ∣ 2 := fun hd => hr2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hr.ne_one)
    have hrn := (hr.dvd_mul.mp (hrp.trans hshift)).resolve_left hnd
    have hle := hmin r (hr.mem_primeFactors hrn hnpos.ne') hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hrp
    have hbound := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrp).resolve_left hnd)
    have := hprime.two_le
    omega
