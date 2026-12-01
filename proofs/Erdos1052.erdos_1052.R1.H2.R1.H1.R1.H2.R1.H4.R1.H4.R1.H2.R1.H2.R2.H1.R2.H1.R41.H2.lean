import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hodd_p : Odd p := hpP.odd_of_ne_two hp2
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hdvd_factor : (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hp
  have hdvd : p + 1 ∣ 2 * n := by
    rw [hfac, pow_one] at hdvd_factor
    have hcomm : 1 + p = p + 1 := by ring
    rwa [hcomm] at hdvd_factor
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrP, hr_dvd, hr_odd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      intro h
      obtain ⟨k, hk⟩ := hr_odd
      omega
    have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd hdvd
    have hr_n : r ∣ n := by
      rcases hrP.dvd_mul.mp hr_2n with h2 | hn1
      · exfalso
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp h2)
      · exact hn1
    have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_n, hn0⟩
    have hple : p ≤ r := hmin r hr_mem hr2
    have hr_lt : r < p := by
      obtain ⟨k, hk⟩ := hodd_p
      have hp1 : p + 1 = 2 * (k + 1) := by omega
      have hr_dvd2 : r ∣ 2 * (k + 1) := hp1 ▸ hr_dvd
      have hr_k : r ∣ k + 1 := by
        rcases hrP.dvd_mul.mp hr_dvd2 with h2 | hk1
        · exfalso
          exact hr2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp h2)
        · exact hk1
      have hr_le : r ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) hr_k
      have hp2le : 2 ≤ p := hpP.two_le
      omega
    omega
