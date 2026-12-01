import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41

/-!
The smallest odd prime factor of a unitary perfect number, when it occurs to
the first power only, is one less than a power of two: its shifted value
divides twice the number, and any odd prime divisor of it would be a smaller
odd prime factor.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    have hmem : (1 + p ^ n.factorization p) ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.dvd_prod_of_mem _ hp
    rw [hfac, pow_one, hprod] at hmem
    rwa [add_comm] at hmem
  rcases (p + 1).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hrodd
    have hrdvd2n : r ∣ 2 * n := hrdvd.trans hdvd
    have hrdvdn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hrp).mp hrdvd2n with h | h
      · exfalso
        have hr2eq : r = 2 := by
          rcases Nat.prime_two.eq_one_or_self_of_dvd r h with h1 | h1
          · exact absurd h1 hrp.ne_one
          · exact h1
        exact hr2 hr2eq
      · exact h
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrdvdn, hn0⟩
    have hple : p ≤ r := hmin r hrmem hr2
    obtain ⟨k, hk⟩ := hrdvd
    have hpodd : Odd p := hprime.odd_of_ne_two hp2
    have hkeven : Even k := by
      have hev : Even (r * k) := hk ▸ hpodd.add_one
      rcases Nat.even_mul.mp hev with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hrodd)
      · exact h
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨t, ht⟩ := hkeven
    have hkge : 2 ≤ k := by omega
    have h2r : 2 * r ≤ p + 1 := by
      calc 2 * r = r * 2 := by ring
        _ ≤ r * k := Nat.mul_le_mul_left r hkge
        _ = p + 1 := hk.symm
    have hpge : 2 ≤ p := hprime.two_le
    omega
