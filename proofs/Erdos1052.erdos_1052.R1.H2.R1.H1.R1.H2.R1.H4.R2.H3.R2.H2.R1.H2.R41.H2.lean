import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpge : 2 ≤ p := hpprime.two_le
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd_factor : (1 + p ^ n.factorization p) ∣
      ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
    Finset.dvd_prod_of_mem _ hp
  rw [hprod, hfac, pow_one] at hdvd_factor
  have hdvd : p + 1 ∣ 2 * n := by
    rw [add_comm p 1]
    exact hdvd_factor
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with
    ⟨c, hc⟩ | ⟨r, hrprime, hrdvd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hrge : 2 ≤ r := hrprime.two_le
    have hr_ne2 : r ≠ 2 := by
      obtain ⟨k, hk⟩ := hrodd
      omega
    have hr2n : r ∣ 2 * n := hrdvd.trans hdvd
    have hrn : r ∣ n := by
      rcases hrprime.dvd_mul.mp hr2n with h | h
      · have hrle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
        omega
      · exact h
    have hr_mem : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrprime, hrn, hn0⟩
    have hple : p ≤ r := hmin r hr_mem hr_ne2
    have hpodd : Odd p := hpprime.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hpodd
    have hr_dvd2 : r ∣ 2 * (k + 1) := by
      have hpp : p + 1 = 2 * (k + 1) := by omega
      rwa [hpp] at hrdvd
    have hr_dvd_k : r ∣ k + 1 := by
      rcases hrprime.dvd_mul.mp hr_dvd2 with h | h
      · have hrle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
        omega
      · exact h
    have hr_le_k : r ≤ k + 1 := Nat.le_of_dvd (by omega) hr_dvd_k
    omega
