import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41

/-! The smallest odd prime factor of a unitary perfect number is a Mersenne prime
if its exponent is one. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3_H3_R41.H2 := by
  intro n p hn hp hp2 hmin he
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hfactor := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hd : p + 1 ∣ 2 * n := by
    simpa only [hsum, he, pow_one, Nat.add_comm 1 p] using hfactor
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hrp, hodd⟩
  · exact h
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hnot : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn := (hr.dvd_mul.mp (hrp.trans hd)).resolve_left hnot
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩) hr2
    have hprime := (Nat.mem_primeFactors.mp hp).1
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    rw [show p + 1 = 2 * (k + 1) by omega] at hrp
    have hhalf := (hr.dvd_mul.mp hrp).resolve_left hnot
    have := Nat.le_of_dvd (by omega : 0 < k + 1) hhalf
    have := hprime.two_le
    omega
