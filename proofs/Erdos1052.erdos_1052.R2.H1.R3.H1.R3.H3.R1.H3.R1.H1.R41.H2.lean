import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41

/-! If the least odd prime factor of a unitary perfect number occurs once,
its successor is a power of two. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H1_R41.H2 := by
  intro n p hn hp hp2 hmin hexp
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hfactor : p + 1 ∣ 2 * n := by
    have hd := Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q ^ n.factorization q) hp
    rwa [hprod, hexp, pow_one, Nat.add_comm 1 p] at hd
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro r hr hdiv
  by_contra hr2
  have hrn : r ∣ n := by
    apply (hr.dvd_mul.mp (hdiv.trans hfactor)).resolve_left
    intro hd
    exact hr2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hr.two_le)
  have hpr := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hnpos.ne'⟩) hr2
  have hrle := Nat.le_of_dvd (Nat.succ_pos p) hdiv
  have hrodd := hr.eq_two_or_odd.resolve_left hr2
  have hpodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left hp2
  have heq : r = p := by omega
  subst r
  exact hr.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr hdiv)
