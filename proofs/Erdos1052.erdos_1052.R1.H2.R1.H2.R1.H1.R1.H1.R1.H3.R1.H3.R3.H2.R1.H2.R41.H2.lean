import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R3_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hexp
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hdvd := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  change 1 + p ^ n.factorization p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) at hdvd
  rw [hprod, hexp, pow_one, Nat.add_comm 1 p] at hdvd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hrd, hodd⟩
  · exact h
  · have hr₂ : r ≠ 2 := by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hdvd)).resolve_left
      (fun h => hr₂ ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr₂
    have hpprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hpprime.odd_of_ne_two hp₂
    have htwo : 2 ∣ p + 1 := ⟨k + 1, by omega⟩
    have hbound := Nat.le_of_dvd (Nat.succ_pos p)
      (Nat.Prime.dvd_mul_of_dvd_ne hr₂.symm Nat.prime_two hr htwo hrd)
    have := hpprime.two_le
    omega
