import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2

/-! The unitary divisor product bounds the primes occurring to the first power. -/

open Finset OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := n.primeFactors \ S
  have htwo : 2 ∈ n.primeFactors := by
    by_cases ha : n.factorization 2 = 0
    · rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> decide +kernel
    · rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have ht : 2 ∈ T := mem_sdiff.mpr ⟨htwo, by simp [S]⟩
  have herase : T.erase 2 = R := by
    ext p
    simp [T, S, R]
    tauto
  have splitT (f : ℕ → ℕ) : f 2 * (∏ p ∈ R, f p) = ∏ p ∈ T, f p := by
    rw [← herase, mul_prod_erase T f ht]
  have hs : S ⊆ n.primeFactors := filter_subset _ _
  have hsimple : (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, p :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
  have hself : (2 ^ n.factorization 2 * ∏ q ∈ R, q ^ n.factorization q) *
      (∏ p ∈ S, p) = n := by
    rw [splitT (fun p => p ^ n.factorization p), ← hsimple, prod_sdiff hs]
    exact prod_primeFactors_pow_self hn.2.ne'
  let u := (1 + 2 ^ n.factorization 2) * ∏ q ∈ R, (1 + q ^ n.factorization q)
  have hbal : u * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ n.factorization 2 * ∏ q ∈ R, q ^ n.factorization q)) * ∏ p ∈ S, p := by
    rw [Nat.mul_assoc 2, hself]
    dsimp only [u]
    rw [splitT (fun p => 1 + p ^ n.factorization p)]
    simpa only [Nat.add_comm 1] using
      R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.separated_product hn
  refine ⟨(decompose hn).1, hbal, support_bound ?_ ?_ hbal⟩
  · exact Nat.mul_pos (by positivity) (prod_pos fun _ _ => by positivity)
  · intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors (hs hp), (mem_filter.mp hp).2.1⟩
