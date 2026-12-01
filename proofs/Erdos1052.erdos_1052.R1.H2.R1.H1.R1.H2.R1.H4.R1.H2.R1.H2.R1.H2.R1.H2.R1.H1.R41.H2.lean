import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hfactor : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [hexp, pow_one, Nat.add_comm 1 p] using
      Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with hpow | ⟨r, hr, hdiv, hodd⟩
  · exact hpow
  · have hr2 : r ≠ 2 := by
      rintro rfl
      norm_num at hodd
    have hnot : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm
    have hrn : r ∣ n := (hr.dvd_mul.mp (hdiv.trans hfactor)).resolve_left hnot
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hprime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := (hprime.odd_of_ne_two hp2).add_one
    rw [← two_mul] at hk
    rw [hk] at hdiv
    have hrk : r ∣ k := (hr.dvd_mul.mp hdiv).resolve_left hnot
    have hbound := Nat.le_of_dvd (by omega : 0 < k) hrk
    have := hprime.two_le
    omega
