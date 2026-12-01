import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hpPrime, _, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hfactor : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using hd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp h)
    have hrn := (hr.dvd_mul.mp (hd.trans hfactor)).resolve_left hnd
    have hpr := hmin r (hr.mem_primeFactors hrn hn0) hr2
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hd
    have hrle := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hd).resolve_left hnd)
    have hpLower := hpPrime.two_le
    omega
