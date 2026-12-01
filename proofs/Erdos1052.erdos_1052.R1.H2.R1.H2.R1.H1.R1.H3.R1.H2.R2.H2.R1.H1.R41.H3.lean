import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41

/-! An odd prime occurring once contributes an even factor whose half is smaller than
the largest prime factor of the unitary perfect number. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1_H1_R41.H3 := by
  intro n P hn hP hmax
  obtain ⟨hp, hPn, hn0⟩ := Nat.mem_primeFactors.mp hP
  have hprod : P ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hPn 2
  obtain ⟨r, hr, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
  by_cases hr2 : r = 2
  · subst r
    exact Or.inl (by simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using hd)
  · refine Or.inr ⟨r, hr, hr2, ?_, hd⟩
    obtain ⟨hrp, hrn, _⟩ := Nat.mem_primeFactors.mp hr
    have he := hrp.factorization_pos_of_dvd hn0 hrn
    by_contra h
    have hone : n.factorization r = 1 := by omega
    rw [hone, pow_one] at hd
    obtain ⟨k, hk⟩ := hrp.odd_of_ne_two hr2
    have hrle := hmax r hr
    have hrlb := hrp.two_le
    have hmul : P ∣ 2 * (k + 1) := by
      rwa [show 2 * (k + 1) = 1 + r by omega]
    rcases hp.dvd_mul.mp hmul with htwo | hhalf
    · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos k) hhalf
      omega
