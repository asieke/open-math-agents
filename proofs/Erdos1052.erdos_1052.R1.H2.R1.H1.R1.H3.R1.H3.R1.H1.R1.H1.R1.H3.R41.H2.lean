import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R41

/-! An odd prime dividing `p + 1` would divide both `n` and `(p + 1) / 2`,
contradicting the minimality of `p` among the odd prime factors of `n`. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · obtain ⟨hprime, _, hn0⟩ := Nat.mem_primeFactors.mp hp
    have hrn : r ∣ n := by
      apply hodd.coprime_two_right.dvd_of_dvd_mul_left
      apply dvd_two_mul_of_src hn hp
      simpa only [hexp, pow_one, Nat.add_comm 1 p] using hd
    have hr2 : r ≠ 2 := by
      have := Nat.odd_iff.mp hodd
      omega
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    rw [show p + 1 = 2 * (k + 1) by omega] at hd
    have hle := Nat.le_of_dvd (Nat.succ_pos k) (hodd.coprime_two_right.dvd_of_dvd_mul_left hd)
    have := hprime.two_le
    omega
