import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41

/-! For a smallest odd prime factor occurring once, half its successor divides the unitary
perfect number. Any odd prime dividing this half would contradict minimality. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hsucc : p + 1 ∣ 2 * n := by
    rw [← hprod]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
  have hhalf : p + 1 = 2 * (k + 1) := by omega
  rw [hhalf, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hsucc
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (k + 1) with
    ⟨c, hc⟩ | ⟨r, hr, hdiv, hodd⟩
  · exact ⟨c + 1, by rw [hhalf, hc, pow_succ, Nat.mul_comm]⟩
  · have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hdiv.trans hsucc, hnpos.ne'⟩
    obtain ⟨j, hj⟩ := hodd
    have hlow := hmin r hrmem (by omega)
    have hupp := Nat.le_of_dvd (Nat.succ_pos k) hdiv
    have hpbound := hprime.two_le
    omega
