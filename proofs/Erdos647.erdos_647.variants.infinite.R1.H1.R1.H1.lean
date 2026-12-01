import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

/-! We bound the divisor count by splitting the prime factors at the given cutoff. -/

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h K
  obtain ⟨t, ht, hprime, hbound⟩ := h K
  refine ⟨t, ht, hprime, ?_⟩
  intro j hj hjK hjexc
  obtain ⟨B, hB⟩ := hbound j hj hjK hjexc
  let m := 2520 * t - j
  have hm : m ≠ 0 := by dsimp [m]; omega
  change m.divisors.card ≤ j + 2
  refine le_trans ?_ hB
  rw [Nat.card_divisors hm,
    ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ B) (m.factorization · + 1)]
  simp only [not_le]
  apply Nat.mul_le_mul_left
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun p _ => (m.factorization p).lt_two_pow_self
