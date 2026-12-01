import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R41

/-! The least odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hp' := (Nat.mem_primeFactors.mp hp).1
  have hsucc : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at hd
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using hd
  apply (Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1)).resolve_right
  rintro ⟨r, hr, hrd, ⟨j, hj⟩⟩
  have hr2 : r ≠ 2 := by omega
  have hnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hrn := (hr.dvd_mul.mp (hrd.trans hsucc)).resolve_left hnd
  have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, (Nat.mem_primeFactors.mp hp).2.2⟩) hr2
  obtain ⟨k, hk⟩ := hp'.odd_of_ne_two hp2
  have hsplit : p + 1 = 2 * (k + 1) := by omega
  rw [hsplit] at hrd
  have hrk := (hr.dvd_mul.mp hrd).resolve_left hnd
  have hle := Nat.le_of_dvd (Nat.succ_pos k) hrk
  have hp_le := hp'.two_le
  omega
