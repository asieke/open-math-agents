import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41

/-!
The smallest odd prime factor of a unitary perfect number, when it divides the
number exactly once, is one less than a power of two.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : (1 + p ^ n.factorization p) ∣ 2 * n := hsum ▸ Finset.dvd_prod_of_mem _ hp
  rw [hfac, pow_one] at hdvd
  have hdvd' : p + 1 ∣ 2 * n := by
    rw [add_comm] at hdvd
    exact hdvd
  obtain (⟨c, hc⟩ | ⟨r, hrp, hrdvd, hrodd⟩) :=
    Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1)
  · exact ⟨c, hc⟩
  · exfalso
    have hpodd : Odd p := hpp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hpodd
    have hr2 : r ≠ 2 := by
      intro h
      rw [h] at hrodd
      exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hrodd
    have hrn : r ∣ n := by
      have h : r ∣ 2 * n := dvd_trans hrdvd hdvd'
      rcases (hrp.dvd_mul.mp h) with h2 | hn'
      · have hle := Nat.le_of_dvd (by norm_num) h2
        have hge := hrp.two_le
        omega
      · exact hn'
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hnpos.ne'⟩
    have hple : p ≤ r := hmin r hrmem hr2
    have hrhalf : r ∣ k + 1 := by
      have h : r ∣ 2 * (k + 1) := by
        have h2 : p + 1 = 2 * (k + 1) := by omega
        rw [h2] at hrdvd
        exact hrdvd
      rcases (hrp.dvd_mul.mp h) with h2 | hk1
      · have hle := Nat.le_of_dvd (by norm_num) h2
        have hge := hrp.two_le
        omega
      · exact hk1
    have hrle : r ≤ k + 1 := Nat.le_of_dvd (by omega) hrhalf
    have hp2le : 2 ≤ p := hpp.two_le
    omega
