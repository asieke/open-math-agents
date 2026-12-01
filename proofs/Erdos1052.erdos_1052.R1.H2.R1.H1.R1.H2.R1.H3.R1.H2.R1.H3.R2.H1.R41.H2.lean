import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H1_R41

/-! The least odd prime factor of a unitary perfect number is a Mersenne prime
when its exponent is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hprod := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at hprod
  have hsucc : p + 1 ∣ 2 * n := by simpa [hfac, Nat.add_comm] using hprod
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hdiv, hodd⟩
  · exact hpow
  · obtain ⟨pprime, _, hn0⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨k, hk⟩ := pprime.odd_of_ne_two hp2
    have hr2 : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hnot : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hdiv.trans hsucc)).resolve_left hnot
    have hlower := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2
    rw [show p + 1 = 2 * (k + 1) by omega] at hdiv
    have hhalf : r ∣ k + 1 := (hr.dvd_mul.mp hdiv).resolve_left hnot
    have hupper := Nat.le_of_dvd (Nat.succ_pos k) hhalf
    have hpmin := pprime.two_le
    omega
