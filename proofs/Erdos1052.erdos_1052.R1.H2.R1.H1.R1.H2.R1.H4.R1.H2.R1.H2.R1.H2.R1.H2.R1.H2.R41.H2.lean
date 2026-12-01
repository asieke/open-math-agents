import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hsucc : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
    simpa only [hfac, pow_one, Nat.add_comm 1 p] using hd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hd, hodd⟩
  · exact hpow
  · have hrmod := Nat.odd_iff.mp hodd
    have hr2 : r ≠ 2 := by omega
    have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hsucc)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hdouble : 2 * r ∣ p + 1 :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.two_mul_dvd_of_odd
        (Nat.prime_of_mem_primeFactors hp) hp2 hrmod hd
    have hbound := Nat.le_of_dvd (Nat.succ_pos p) hdouble
    have := hr.two_le
    omega
