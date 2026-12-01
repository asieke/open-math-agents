import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hp
  rw [hfac, pow_one] at hdvd
  have hdvd1 : p + 1 ∣ 2 * n := by rwa [add_comm] at hdvd
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨k, hk⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨k, hk⟩
  · exfalso
    obtain ⟨b, hb⟩ := hrodd
    have hr2 : r ≠ 2 := by omega
    have hr2n : r ∣ 2 * n := dvd_trans hrdvd hdvd1
    have hrn : r ∣ n := by
      rcases (hrp.dvd_mul).mp hr2n with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact absurd h1 hrp.ne_one
        · exact absurd h2 hr2
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
    have hle : p ≤ r := hmin r hrmem hr2
    have hrle : r ≤ p + 1 := Nat.le_of_dvd (by omega) hrdvd
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨a, ha⟩ := hpodd
    have hne1 : r ≠ p + 1 := by omega
    have hnep : r ≠ p := by
      intro h
      rw [h] at hrdvd
      have h1 : p ∣ 1 := by
        have hsub : p ∣ p + 1 - p := Nat.dvd_sub hrdvd (dvd_refl p)
        have hpp1 : p + 1 - p = 1 := by omega
        rwa [hpp1] at hsub
      exact hpp.not_dvd_one h1
    omega
