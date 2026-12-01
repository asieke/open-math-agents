import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1

/-! Rational product bounds for the prime powers of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro n hn
  constructor
  · obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hsum
    have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
      exact_mod_cast hsum
    have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self hpos.ne'
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    calc
      _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) /
          ((p : ℚ) ^ n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
        rw [add_div, one_div, div_self (pow_ne_zero _ hpq), add_comm]
      _ = 2 := by rw [Finset.prod_div_distrib, hnum, hden, mul_div_cancel_right₀ _ hnq]
  · let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
    have htail := odd_square_tail T 3 le_rfl (fun p hp => by
      obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hm
      have := hprime.two_le
      exact ⟨by omega, hprime.odd_of_ne_two hne⟩)
    calc
      _ ≤ ∏ p ∈ T, (1 + ((p : ℚ) ^ 2)⁻¹) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        obtain ⟨hm, _, he⟩ := Finset.mem_filter.mp hp
        have hbase : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hm).one_lt.le
        gcongr
      _ ≤ 4 / 3 := by
        norm_num at htail ⊢
        exact htail
