import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R41

/-! If the smallest odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hdiv : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hrd, hodd⟩
  · exact hpow
  · have hr2 : r ≠ 2 := by
      obtain ⟨b, hb⟩ := hodd
      omega
    have hrnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    have hrn : r ∣ n := (hr.dvd_or_dvd (hrd.trans hdiv)).resolve_left hrnd
    have hpr := hmin r (hr.mem_primeFactors hrn hn.2.ne') hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨a, ha⟩ := hprime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (a + 1) := by omega
    rw [heq] at hrd
    have hsmall := Nat.le_of_dvd (Nat.succ_pos a) ((hr.dvd_or_dvd hrd).resolve_left hrnd)
    have hpgt := hprime.one_lt
    omega
