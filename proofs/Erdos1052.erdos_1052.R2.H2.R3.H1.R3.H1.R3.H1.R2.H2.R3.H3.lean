import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3

/-! Counting factors of two in the product of the terms `1 + p` bounds the
number of primes in `S`, counting primes congruent to three modulo four twice. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3.H3 := by
  intro c a S hc ha hS heq
  have htwo : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hodd (p : ℕ) (hp : p ∈ S) : p % 2 = 1 := by
    apply (hS p hp).1.eq_two_or_odd.resolve_left
    rintro rfl
    exact (hS 2 hp).2 htwo
  have hcount : (S.filter (fun p => p % 4 = 3)).card + S.card ≤
      ∑ p ∈ S, (1 + p).factorization 2 := by
    calc
      _ = ∑ p ∈ S, ((if p % 4 = 3 then 1 else 0) + 1) := by
        simp [Finset.sum_add_distrib]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
        by_cases h : p % 4 = 3
        · simp only [if_pos h]
          change 4 ∣ 1 + p
          omega
        · simp only [if_neg h, zero_add, pow_one]
          have := hodd p hp
          omega
  have hcmod := Nat.odd_iff.mp hc
  have hc0 : c ≠ 0 := by omega
  have hp0 : ∀ p ∈ S, p ≠ 0 := fun p hp => (hS p hp).1.ne_zero
  have hprod0 := Finset.prod_ne_zero_iff.mpr hp0
  have hplus (p : ℕ) (_ : p ∈ S) : 1 + p ≠ 0 := by omega
  have hd : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← heq]
    exact dvd_mul_left _ _
  have hle := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hplus)
    (mul_ne_zero (by positivity) hprod0)).mpr hd 2
  have hv : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod_apply hp0]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    have := hodd p hp
    omega
  rw [Nat.factorization_prod_apply hplus,
    Nat.factorization_mul (by positivity) hprod0, Finsupp.add_apply, hv, add_zero,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ c)] at hle
  omega
