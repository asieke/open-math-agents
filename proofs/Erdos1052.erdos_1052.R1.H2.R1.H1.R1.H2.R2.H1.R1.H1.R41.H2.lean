import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have h1 := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rw [hprod, hfac, pow_one] at h1
    have hcomm : (1 : ℕ) + p = p + 1 := Nat.add_comm 1 p
    rwa [hcomm] at h1
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨q, hqprime, hqdvd, hqodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hq2 : q ≠ 2 := by
      obtain ⟨k, hk⟩ := hqodd
      omega
    have hqdvdn : q ∣ n := by
      have hqdvd2n : q ∣ 2 * n := hqdvd.trans hdvd
      rcases hqprime.dvd_mul.mp hqdvd2n with h | h
      · have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) h
        have hge : 2 ≤ q := hqprime.two_le
        omega
      · exact h
    have hqmem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqprime, hqdvdn, hn.2.ne'⟩
    have hpleq : p ≤ q := hmin q hqmem hq2
    have hqlt : q < p := by
      have h2dvd : 2 ∣ p + 1 := by
        have hodd : Odd p := hpprime.odd_of_ne_two hp2
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      have hcop : Nat.Coprime 2 q :=
        (Nat.coprime_primes Nat.prime_two hqprime).mpr (fun h => hq2 h.symm)
      have h2q : 2 * q ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd hqdvd
      have hle : 2 * q ≤ p + 1 := Nat.le_of_dvd (by omega) h2q
      have hpge : 2 ≤ p := hpprime.two_le
      omega
    omega
