import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpod : Odd p := hpprime.odd_of_ne_two hp2
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨c, hc⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime (M := p + 1) (by
    intro r hrprime hr2 hrdvd
    have hsrc : r ∣ 1 + p ^ n.factorization p := by
      rw [hfac, pow_one]
      rwa [add_comm]
    have h2n : r ∣ 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hp hsrc
    have hrn : r ∣ n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hrprime hr2) h2n
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrprime, hrn, hn0⟩
    have hle : p ≤ r := hmin r hrmem hr2
    have hrodd : Odd r := hrprime.odd_of_ne_two hr2
    obtain ⟨k, hk⟩ := hrdvd
    have hk2 : 2 ≤ k := by
      obtain ⟨a, ha⟩ := hpod
      obtain ⟨b, hb⟩ := hrodd
      rcases k with _ | _ | k
      · simp at hk
      · simp at hk
        omega
      · omega
    have h2r : r * 2 ≤ r * k := Nat.mul_le_mul_left r hk2
    have hr2le : 2 ≤ r := hrprime.two_le
    omega)
  exact ⟨c, hc⟩
