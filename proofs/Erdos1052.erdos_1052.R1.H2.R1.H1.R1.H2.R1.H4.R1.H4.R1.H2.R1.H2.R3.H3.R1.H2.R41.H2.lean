import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
then its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hsucc : p + 1 ∣ 2 * n := by
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R1.single_dvd hn hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · have hr2 : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hsucc)).resolve_left hrnd
    have hpr := hmin r (hr.mem_primeFactors hrn hn.2.ne') hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have hdouble : p + 1 = 2 * (k + 1) := by omega
    rw [hdouble] at hrd
    have hhalf : r ∣ k + 1 := (hr.dvd_mul.mp hrd).resolve_left hrnd
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have hp_le := hprime.two_le
    omega
