import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41

/-! If the smallest odd prime factor `p` of a unitary perfect number occurs once,
then `p + 1` is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hodd := hprime.eq_two_or_odd.resolve_left hp2
  have hprod : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    simpa only [hexp, pow_one, Nat.add_comm p 1] using
      Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  have heven : p + 1 = 2 * ((p + 1) / 2) := by omega
  refine ⟨(p + 1).factorization 2, Nat.eq_pow_of_factorization_eq_single (by omega) ?_⟩
  ext q
  by_cases hq2 : q = 2
  · subst q
    simp
  · rw [Finsupp.single_eq_of_ne hq2]
    by_contra hnonzero
    have hmem : q ∈ (p + 1).primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hnonzero
    obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hnot : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    have hqn := (hq.dvd_mul.mp (hd.trans hprod)).resolve_left hnot
    have hle := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, (Nat.mem_primeFactors.mp hp).2.2⟩) hq2
    rw [heven] at hd
    have hhalf := (hq.dvd_mul.mp hd).resolve_left hnot
    have hpge := hprime.two_le
    have := Nat.le_of_dvd (by omega : 0 < (p + 1) / 2) hhalf
    omega
