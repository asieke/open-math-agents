import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H3_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hfactor := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn, hexp, pow_one,
    Nat.add_comm 1 p] at hfactor
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hdiv, hodd⟩
  · exact h
  · obtain ⟨j, hj⟩ := hodd
    have hr2 : r ≠ 2 := by omega
    have hnd : ¬ r ∣ 2 := fun hd =>
      ((Nat.dvd_prime Nat.prime_two).mp hd).elim hr.ne_one hr2
    have hrn := (hr.dvd_mul.mp (hdiv.trans hfactor)).resolve_left hnd
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hprime := (Nat.mem_primeFactors.mp hp).1
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    have heq : p + 1 = 2 * (k + 1) := by omega
    rw [heq] at hdiv
    have hsmall := Nat.le_of_dvd (Nat.succ_pos k) ((hr.dvd_mul.mp hdiv).resolve_left hnd)
    have := hprime.two_le
    omega
