import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
then its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : 2 < r := by
      have := hr.two_le
      omega
    have hnot : ¬ r ∣ 2 := fun h => (Nat.not_le_of_gt hr2) (Nat.le_of_dvd (by decide) h)
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hdiv)).resolve_left hnot
    have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, (Nat.mem_primeFactors.mp hp).2.2⟩)
      (Nat.ne_of_gt hr2)
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hrd
    have hrk := (hr.dvd_mul.mp hrd).resolve_left hnot
    have hle := Nat.le_of_dvd (Nat.succ_pos k) hrk
    omega
