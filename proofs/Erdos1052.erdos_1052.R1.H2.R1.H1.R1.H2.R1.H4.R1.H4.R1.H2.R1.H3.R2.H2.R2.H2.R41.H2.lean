import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R2_H2_R2_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hdiv : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · have hr2 : r ≠ 2 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hrn : r ∣ n := by
      apply (hr.dvd_mul.mp (hrd.trans hdiv)).resolve_left
      exact fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have heven := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).add_one.two_dvd
    have hboth := Nat.Prime.dvd_mul_of_dvd_ne hr2.symm Nat.prime_two hr heven hrd
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) hboth
    have := hr.two_le
    omega
