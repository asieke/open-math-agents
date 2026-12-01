import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41

/-! The least odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hdiv : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · obtain ⟨t, ht⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn := (hr.dvd_mul.mp (hrd.trans hdiv)).resolve_left hnd
    obtain ⟨hpp, _, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hp2
    have hsucc : p + 1 = 2 * (k + 1) := by omega
    rw [hsucc] at hrd
    have hrk := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hrd).resolve_left hnd)
    have hpbound := hpp.two_le
    omega
