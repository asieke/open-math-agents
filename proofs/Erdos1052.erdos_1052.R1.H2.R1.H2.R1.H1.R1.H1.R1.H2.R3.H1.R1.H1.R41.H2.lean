import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once, its successor
is a power of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  have hprod := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hexp, pow_one, add_comm 1 p] at hprod
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hnot : ¬ r ∣ 2 := fun h => hr2 ((Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp h)
  have hrn := (hr.dvd_mul.mp (hrd.trans hprod)).resolve_left hnot
  have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
  have hpprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := hpprime.odd_of_ne_two hp2
  rw [show p + 1 = 2 * (k + 1) by omega] at hrd
  have hrk := (hr.dvd_mul.mp hrd).resolve_left hnot
  have := Nat.le_of_dvd (Nat.succ_pos k) hrk
  have := hpprime.two_le
  omega
