import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hnpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hprod, hfac, pow_one] at h
    rwa [add_comm] at h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrP, hrd, hro⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hro
      omega
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hrP Nat.prime_two).mpr hr2
    have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (hrd.trans hdvd)
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrn, hnpos.ne'⟩
    have hple : p ≤ r := hmin r hrmem hr2
    have hpOdd : Odd p := hpP.odd_of_ne_two hp2
    obtain ⟨t, ht⟩ := hpOdd
    have hrle : r ≤ t + 1 := by
      have h1 : r ∣ 2 * (t + 1) := by
        have h2 : p + 1 = 2 * (t + 1) := by omega
        rwa [h2] at hrd
      have h3 : r ∣ t + 1 := hcop.dvd_of_dvd_mul_left h1
      exact Nat.le_of_dvd (by omega) h3
    have hple2 : 2 ≤ p := hpP.two_le
    omega
