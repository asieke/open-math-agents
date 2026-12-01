import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41

/-! The least odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R2_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hcop := cop2 hr (by omega)
    have hsrc : r ∣ 1 + p ^ n.factorization p := by
      simpa only [hexp, pow_one, Nat.add_comm 1 p] using hd
    have hrn := dvd_of_dvd_two_mul hcop (dvd_two_mul_of_src hn hp hsrc)
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) (by omega)
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.eq_two_or_odd'.resolve_left hp2
    have hhalf : r ∣ k + 1 := by
      apply dvd_of_dvd_two_mul hcop
      rwa [show 2 * (k + 1) = p + 1 by omega]
    have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have := hprime.two_le
    omega
