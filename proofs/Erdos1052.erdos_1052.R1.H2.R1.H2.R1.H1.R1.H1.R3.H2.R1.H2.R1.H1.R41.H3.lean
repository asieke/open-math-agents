import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41

/-! The largest prime factor of a unitary perfect number divides one plus its power of two
or one plus a repeated odd prime power. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  have hprime := Nat.prime_of_mem_primeFactors hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
  obtain ⟨r, hr, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  change P ∣ 1 + r ^ n.factorization r at hd
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd)
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    obtain ⟨hrprime, hrdvd, hn0⟩ := Nat.mem_primeFactors.mp hr
    have he := hrprime.factorization_pos_of_dvd hn0 hrdvd
    by_contra hsmall
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hd
    have hrle := hmax r hr
    have hrge := hrprime.two_le
    have hodd := hrprime.eq_two_or_odd.resolve_left hr2
    have hsplit : 1 + r = 2 * ((1 + r) / 2) := by omega
    rw [hsplit] at hd
    rcases hprime.dvd_mul.mp hd with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (by omega : 0 < (1 + r) / 2) hhalf
      omega
