import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

/-! The exponent of two in the unitary divisor product bounds the number of odd prime factors. -/

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn
  have ha : 1 ≤ n.factorization 2 := by
    by_cases h : n.factorization 2 < 5
    · apply (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp
      rcases small_two_exponent hn h with rfl | rfl | rfl <;> decide
    · omega
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  let v := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have htotal : (∑ p ∈ n.primeFactors, v p) = n.factorization 2 + 1 := by
    change (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2) = _
    rw [← Nat.factorization_prod_apply (fun p hp => by positivity), hbal,
      Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hm : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hv : v 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hd := dvd_pow_self 2 (show n.factorization 2 ≠ 0 by omega)
    omega
  have hsum : (∑ p ∈ n.primeFactors.erase 2, v p) = n.factorization 2 + 1 := by
    simpa only [← Finset.sum_erase_add _ v hm, hv, add_zero] using htotal
  refine ⟨ha, hsum, ?_⟩
  rw [← hsum]
  calc
    (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, v p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have ho := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
      apply (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
      rw [← even_iff_two_dvd, add_comm]
      exact (ho.pow).add_one
