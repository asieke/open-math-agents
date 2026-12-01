import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41

/-!
Proof of the terminal prime step.

The smallest odd prime factor, when it occurs once, is a Mersenne prime.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := hpp.odd_of_ne_two hp2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [hprod, hfac, pow_one, add_comm 1 p] at h
    exact h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      intro hr
      obtain ⟨k, hk⟩ := hrodd
      omega
    have hr_not_dvd_two : ¬ r ∣ 2 := by
      intro h
      have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hge : 2 ≤ r := hrp.two_le
      exact hr2 (by omega)
    have hr_dvd_n : r ∣ n := by
      have h2n : r ∣ 2 * n := hrdvd.trans hdvd
      rcases hrp.dvd_mul.mp h2n with h | h
      · exact absurd h hr_not_dvd_two
      · exact h
    have hr_mem : r ∈ n.primeFactors := hrp.mem_primeFactors hr_dvd_n hn0
    have hle_min : p ≤ r := hmin r hr_mem hr2
    obtain ⟨t, ht⟩ := hpodd
    have hr_dvd_succ : r ∣ t + 1 := by
      have h1 : r ∣ 2 * (t + 1) := by
        have h := hrdvd
        rw [ht] at h
        have heq : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
        rwa [heq] at h
      rcases hrp.dvd_mul.mp h1 with h | h
      · exact absurd h hr_not_dvd_two
      · exact h
    have hr_le : r ≤ t + 1 := Nat.le_of_dvd (by omega) hr_dvd_succ
    have hp_ge : 2 ≤ p := hpp.two_le
    omega
