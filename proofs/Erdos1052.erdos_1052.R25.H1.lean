import OMAReductions.R_Erdos1052_erdos_1052_R25

/-! Odd-prime valuations and donor counts in the unitary divisor product. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hn hprod
  have full (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) :
      n.factorization r =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    have hnd : ¬ r ∣ 2 := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
    calc
      n.factorization r = (2 * n).factorization r := by
        rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
      _ = _ := by
        rw [← hprod, Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
  constructor
  · intro r hr hr2
    refine ⟨?_, ?_, ?_⟩
    · rw [full r hr hr2]
      by_cases hm : r ∈ n.primeFactors
      · have he := hr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hm)
        have hpow : r ∣ r ^ n.factorization r := dvd_pow_self r he.ne'
        have hnd : ¬ r ∣ 1 + r ^ n.factorization r :=
          fun h => hr.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr h)
        simpa only [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero] using
          (Finset.sum_erase_add n.primeFactors
            (fun p => (1 + p ^ n.factorization p).factorization r) hm).symm
      · rw [Finset.erase_eq_of_notMem hm]
    · rw [Finset.card_filter, full r hr hr2]
      apply Finset.sum_le_sum
      intro p _
      split_ifs with hd
      · exact (hr.dvd_iff_one_le_factorization (by positivity)).mp hd
      · exact Nat.zero_le _
    · have hdvd : r ∣ n ↔ ∃ p ∈ n.primeFactors, r ∣ 1 + p ^ n.factorization p := by
        calc
          r ∣ n ↔ r ∣ 2 * n := by
            simp only [hr.dvd_mul, Nat.prime_dvd_prime_iff_eq hr Nat.prime_two, hr2, false_or]
          _ ↔ _ := by
            rw [← hprod]
            exact hr.prime.dvd_finsetProd_iff _
      have hres (a : ℕ) : r ∣ 1 + a ↔ a % r = r - 1 := by
        have hlt := Nat.mod_lt a hr.pos
        have htwo := hr.two_le
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_eq_ite,
          Nat.mod_eq_of_lt (show 1 < r by omega)]
        split <;> omega
      simp only [hdvd, hres, not_exists, not_and]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r hr =>
      full r (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) (Finset.mem_erase.mp hr).1
