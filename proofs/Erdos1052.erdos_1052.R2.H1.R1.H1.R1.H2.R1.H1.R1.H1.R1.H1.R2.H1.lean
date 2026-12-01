import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-! The unitary divisor sum factor at two divides the odd part of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro n hn
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have htwo : 2 ∣ n := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> omega
  have ha := Nat.prime_two.factorization_pos_of_dvd hnpos.ne' htwo
  let t := 2 ^ n.factorization 2
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hnpos.ne'⟩
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hprod : 1 + t ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  have hct : Nat.Coprime (1 + t) t := by simp
  have hc : Nat.Coprime (1 + t) 2 := (Nat.coprime_pow_right_iff ha _ _).mp hct
  have hd := hc.dvd_of_dvd_mul_left hprod
  have hquot : 1 + t ∣ n / t := by
    apply hct.dvd_of_dvd_mul_left
    rw [show t * (n / t) = n from Nat.ordProj_mul_ordCompl_eq_self n 2]
    exact hd
  refine ⟨hquot, ?_⟩
  intro r hr hrdiv
  refine Finset.mem_erase.mpr ⟨?_, Nat.mem_primeFactors.mpr ⟨hr, hrdiv.trans hd, hnpos.ne'⟩⟩
  rintro rfl
  exact Nat.prime_two.coprime_iff_not_dvd.mp hc.symm hrdiv
