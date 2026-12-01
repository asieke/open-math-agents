import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3_H3_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hshift : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    simpa only [hexp, pow_one, hprod, Nat.add_comm 1 p] using h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hd, k, hk⟩
  · exact h
  · have hrge := hr.two_le
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hrn := (hr.dvd_mul.mp (hd.trans hshift)).resolve_left hr2
    have hpr := hmin r (hr.mem_primeFactors hrn hnpos.ne') (by omega)
    obtain ⟨a, ha⟩ := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hp2
    have hd' : r ∣ 2 * (a + 1) := by
      rwa [show 2 * (a + 1) = p + 1 by omega]
    have hle := Nat.le_of_dvd (Nat.succ_pos a) ((hr.dvd_mul.mp hd').resolve_left hr2)
    omega
