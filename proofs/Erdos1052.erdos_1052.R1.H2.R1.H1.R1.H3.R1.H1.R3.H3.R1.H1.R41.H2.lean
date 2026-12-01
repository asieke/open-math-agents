import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hcop := cop2 hr hr2
    have hrn : r ∣ n := dvd_of_dvd_two_mul hcop (dvd_two_mul_of_src hn hp (by
      simpa [hexp, Nat.add_comm] using hd))
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hd
    have hbound := Nat.le_of_dvd (Nat.succ_pos k) (dvd_of_dvd_two_mul hcop hd)
    have := hprime.two_le
    omega
