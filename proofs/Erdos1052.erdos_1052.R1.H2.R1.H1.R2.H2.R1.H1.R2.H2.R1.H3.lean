import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1

/-! Prime divisors of the binary factor and the valuation at three of the unitary divisor sum. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H3 := by
  intro n hn ha
  let a := n.factorization 2
  let shift (p : ℕ) := 1 + p ^ n.factorization p
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have hprod : n.primeFactors.prod shift = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  constructor
  · intro q hq hdiv
    have hplus : q ∣ 2 ^ a + 1 := by simpa only [Nat.add_comm 1] using hdiv
    have hne : q ≠ 2 :=
      (even_two.pow_of_ne_zero (show a ≠ 0 by omega)).add_one.ne_two_of_dvd_nat hplus
    constructor
    · obtain ⟨b, hb⟩ : 2 ^ a.factorization 2 ∣ a := Nat.ordProj_dvd a 2
      have hdiv' : q ∣ (2 ^ b) ^ (2 ^ a.factorization 2) + 1 := by
        rwa [← pow_mul, Nat.mul_comm b, ← hb]
      obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hne hdiv'
      exact ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩
    · have hqn : q ∣ 2 * n := hprod ▸ hdiv.trans (Finset.dvd_prod_of_mem shift htwo)
      have hnd : ¬q ∣ 2 := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
      exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
        ⟨hq, (hq.dvd_mul.mp hqn).resolve_left hnd, hn.2.ne'⟩⟩
  · let v (p : ℕ) := (shift p).factorization 3
    have hsum : n.primeFactors.sum v = n.factorization 3 := by
      calc
        n.primeFactors.sum v = (n.primeFactors.prod shift).factorization 3 :=
          (Nat.factorization_prod_apply (fun p _ => by dsimp [shift]; omega)).symm
        _ = n.factorization 3 := by
          rw [hprod, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_lt (by decide : 2 < 3), zero_add]
    rw [← hsum, ← Finset.sum_erase_add _ _ htwo, Finset.card_filter]
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro p _
    split
    · rename_i h
      apply Nat.prime_three.factorization_pos_of_dvd (by dsimp [shift]; omega)
      have hbase : 3 ∣ 1 + p := by omega
      exact hbase.trans (by simpa only [one_pow] using h.2.nat_add_dvd_pow_add_pow 1 p)
    · exact Nat.zero_le _
