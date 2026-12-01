import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1

/-! Prime divisors of the binary component and the valuation of the product at three. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R3_H2_R1.H3 := by
  intro n hn ha
  let f (p : ℕ) := 1 + p ^ n.factorization p
  have balance : ∏ p ∈ n.primeFactors, f p = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have htwo : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ha)
  constructor
  · intro q hq hd
    let a := n.factorization 2
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    have hd' : q ∣ 2 ^ a + 1 := by simpa [a, Nat.add_comm] using hd
    have hq2 : q ≠ 2 :=
      (even_two.pow_of_ne_zero ha0).add_one.ne_two_of_dvd_nat hd'
    constructor
    · obtain ⟨b, hb⟩ : 2 ^ a.factorization 2 ∣ a := Nat.ordProj_dvd a 2
      have hdPow : q ∣ (2 ^ b) ^ (2 ^ a.factorization 2) + 1 := by
        rwa [← pow_mul, Nat.mul_comm b, ← hb]
      obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hdPow
      exact ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm k]⟩
    · have hdProd : q ∣ 2 * n := balance ▸ hd.trans (Finset.dvd_prod_of_mem f htwo)
      have hqn : q ∣ n := (hq.dvd_mul.mp hdProd).resolve_left
        (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
      exact Finset.mem_erase.mpr ⟨hq2, hq.mem_primeFactors hqn hn.2.ne'⟩
  · let v (p : ℕ) := (f p).factorization 3
    have total : (∑ p ∈ n.primeFactors, v p) = n.factorization 3 := calc
      _ = (∏ p ∈ n.primeFactors, f p).factorization 3 :=
        (Nat.factorization_prod_apply (fun p _ => by dsimp [f]; positivity)).symm
      _ = n.factorization 3 := by
        rw [balance, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
    let S := (n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    have contrib (p : ℕ) (hp : p ∈ S) : 1 ≤ v p := by
      obtain ⟨hmod, hodd⟩ := (Finset.mem_filter.mp hp).2
      have h3 : 3 ∣ 1 + p := by omega
      have hpow : 1 + p ∣ f p := by
        simpa [f] using hodd.nat_add_dvd_pow_add_pow 1 p
      exact Nat.prime_three.factorization_pos_of_dvd (by dsimp [f]; positivity) (h3.trans hpow)
    have count : S.card ≤ ∑ p ∈ n.primeFactors.erase 2, v p := calc
      S.card = ∑ _p ∈ S, 1 := S.card_eq_sum_ones
      _ ≤ ∑ p ∈ S, v p := Finset.sum_le_sum contrib
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact (Nat.add_le_add_right count (v 2)).trans_eq
      ((Finset.sum_erase_add _ v htwo).trans total)
