import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2

/-! Splitting the unitary divisor product bounds the odd primes of exponent one. -/

open Finset OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R2.H3 := by
  classical
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := n.primeFactors \ S
  have htwo : 2 ∈ n.primeFactors := by
    by_contra h
    have hzero : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp (by
      rwa [Nat.support_factorization])
    rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;>
      exact h (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩)
  have hT : 2 ∈ T := mem_sdiff.mpr ⟨htwo, by simp [S]⟩
  have herase : T.erase 2 = R := by
    ext p
    simp only [T, S, R, mem_erase, mem_sdiff, mem_filter]
    tauto
  have splitProd (f : ℕ → ℕ) :
      (f 2 * ∏ p ∈ R, f p) * (∏ p ∈ S, f p) = ∏ p ∈ n.primeFactors, f p := by
    rw [← herase, mul_prod_erase T f hT]
    exact prod_sdiff (filter_subset _ _)
  let F := fun p : ℕ => p ^ n.factorization p
  have hsimple (p : ℕ) (hp : p ∈ S) : F p = p := by
    simp only [F, (mem_filter.mp hp).2.2, pow_one]
  have hprod : (F 2 * ∏ p ∈ R, F p) * (∏ p ∈ S, p) = n := by
    simpa only [prod_congr rfl hsimple] using
      (splitProd F).trans (prod_primeFactors_pow_self hn.2.ne')
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  let U := (1 + F 2) * ∏ p ∈ R, (1 + F p)
  have hsumSimple : (∏ p ∈ S, (1 + F p)) = ∏ p ∈ S, (1 + p) :=
    prod_congr rfl fun p hp => congrArg (1 + ·) (hsimple p hp)
  have balance : U * (∏ p ∈ S, (1 + p)) =
      (2 * (F 2 * ∏ p ∈ R, F p)) * (∏ p ∈ S, p) := by
    rw [mul_assoc 2, hprod, ← hsumSimple]
    exact (splitProd (fun p => 1 + F p)).trans hsum
  refine ⟨(decompose hn).1, balance, support_bound ?_ ?_ balance⟩
  · exact Nat.mul_pos (by positivity) (prod_pos fun p _ => by positivity)
  · intro p hp
    obtain ⟨hm, hne, _⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, hne⟩
