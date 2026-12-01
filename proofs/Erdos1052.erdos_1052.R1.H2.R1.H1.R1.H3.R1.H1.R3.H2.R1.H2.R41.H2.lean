import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hp3 : 3 ≤ p := by
    have h2 := hprime.two_le
    omega
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have hdvd : (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hp
  rw [hfac, pow_one] at hdvd
  have hdvd2 : p + 1 ∣ 2 * n := by
    rwa [add_comm] at hdvd
  obtain ⟨c, hc⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    (M := p + 1) (fun r hr hr2 hrdvd => by
      have hr2n : r ∣ 2 * n := hrdvd.trans hdvd2
      have hrn : r ∣ n := by
        rcases (Nat.Prime.dvd_mul hr).mp hr2n with h | h
        · have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
          have hge : 2 ≤ r := hr.two_le
          omega
        · exact h
      have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
      have hple : p ≤ r := hmin r hrmem hr2
      have hodd : Odd p := Nat.Prime.odd_of_ne_two hprime hp2
      obtain ⟨k, hk⟩ := hodd
      have h2dvd : 2 ∣ p + 1 := ⟨k + 1, by omega⟩
      obtain ⟨m, hm⟩ := h2dvd
      have hrm : r ∣ m := by
        have hrm2 : r ∣ 2 * m := hm ▸ hrdvd
        rcases (Nat.Prime.dvd_mul hr).mp hrm2 with h | h
        · have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) h
          have hge : 2 ≤ r := hr.two_le
          omega
        · exact h
      have hmpos : 0 < m := by omega
      have hrle : r ≤ m := Nat.le_of_dvd hmpos hrm
      omega)
  exact ⟨c, hc⟩
