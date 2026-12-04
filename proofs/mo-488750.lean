import OMAStatements.S_mo_488750

open scoped BigOperators
open Finset

namespace OMA.Mo488750

lemma pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    (2 : ℕ) ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun p hp => ?_
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have := hprime.factorization_pos_of_dvd hn hdvd
  omega

lemma sum_card_divisors_le (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log N) := by
  have hcount : (∑ n ∈ Ioc 0 N, n.divisors.card) = ∑ n ∈ Ioc 0 N, N / n := by
    simpa only [ArithmeticFunction.sigma_zero_apply] using
      ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div N
  have hcast : (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)) =
      ∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hinterval : Icc (1 : ℕ) N = Ioc 0 N :=
    Finset.Icc_succ_left_eq_Ioc 0 N
  calc
    (∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ)) =
        ∑ n ∈ Ioc 0 N, ((N / n : ℕ) : ℝ) := hcast
    _ ≤ ∑ n ∈ Ioc 0 N, (N : ℝ) / (n : ℝ) :=
      Finset.sum_le_sum fun _ _ => Nat.cast_div_le
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        hinterval, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)

end OMA.Mo488750

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  let N := ⌊x⌋₊ + 2
  let primes := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  let shift : ℕ ↪ ℕ := ⟨fun p => p + 2, by
    intro a b h
    change a + 2 = b + 2 at h
    omega⟩
  change (∑ p ∈ primes,
    (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p) ≤
    Real.sqrt N * Real.log x * N * (1 + Real.log N)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpFloor (p : ℕ) (hp : p ∈ primes) : p ≤ ⌊x⌋₊ :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  have hsubset : primes.map shift ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    have h := hpFloor p hp
    apply mem_Ioc.mpr
    change 0 < p + 2 ∧ p + 2 ≤ N
    exact ⟨by omega, Nat.add_le_add_right h 2⟩
  calc
    (∑ p ∈ primes, (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p)
        ≤ ∑ p ∈ primes, Real.sqrt N * Real.log x * ((p + 2).divisors.card : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hprime := (mem_filter.mp hp).2
      have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      have hpx : (p : ℝ) ≤ x :=
        (Nat.cast_le.mpr (hpFloor p hp)).trans (Nat.floor_le (by linarith))
      have hsqrt : Real.sqrt (p + 2) ≤ Real.sqrt N := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.add_le_add_right (hpFloor p hp) 2
      have hpow : (2 : ℝ) ^ (p + 2).primeFactors.card ≤ ((p + 2).divisors.card : ℝ) := by
        exact_mod_cast OMA.Mo488750.pow_card_primeFactors_le_card_divisors
          (n := p + 2) (by omega)
      calc
        _ ≤ ((p + 2).divisors.card : ℝ) * Real.sqrt N * Real.log x :=
          mul_le_mul (mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
            (Real.log_le_log (by linarith) hpx) (Real.log_nonneg hpone) (by positivity)
        _ = _ := by ring
    _ = Real.sqrt N * Real.log x * ∑ n ∈ primes.map shift, (n.divisors.card : ℝ) := by
      rw [Finset.mul_sum]
      exact (Finset.sum_map primes shift
        (fun n => Real.sqrt N * Real.log x * (n.divisors.card : ℝ))).symm
    _ ≤ Real.sqrt N * Real.log x * ∑ n ∈ Ioc 0 N, (n.divisors.card : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ => Nat.cast_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) hlogx)
    _ ≤ Real.sqrt N * Real.log x * ((N : ℝ) * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (OMA.Mo488750.sum_card_divisors_le N)
        (mul_nonneg (Real.sqrt_nonneg _) hlogx)
    _ = _ := by ring
