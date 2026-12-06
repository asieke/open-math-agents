import OMAStatements.S_mo_480673
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real in
theorem mo480673_int (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ)) *
      Complex.exp (-(2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) = if m = n then 1 else 0 := by
  have h : ∀ x : ℝ, Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ m * x : ℝ) : ℂ)) *
      Complex.exp (-(2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) =
      Complex.exp ((((2:ℤ)^m - 2^n : ℤ) : ℂ) * (2 * π * Complex.I) * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [if_neg hmn]
    have hne : (((2:ℤ)^m - 2^n : ℤ) : ℂ) * (2 * π * Complex.I) ≠ 0 := by
      have : ((2:ℤ)^m - 2^n : ℤ) ≠ 0 := by
        intro h0
        have : (2:ℤ)^m = 2^n := by linarith
        exact hmn (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this))
      have h2 : (((2:ℤ)^m - 2^n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast this
      exact mul_ne_zero h2 (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    rw [integral_exp_mul_complex hne]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [Complex.exp_int_mul_two_pi_mul_I]
    simp

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  set f : ℕ → ℝ → ℂ := fun n x => Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ)) with hf
  have key : ∀ x : ℝ, (((‖∑ n ∈ Finset.range (N + 1), f n x‖ ^ 2 : ℝ)) : ℂ) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        f m x * Complex.exp (-(2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) := by
    intro x
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hf]
    simp only [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [map_ofNat]
    rw [mul_comm, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have h1 : (((∫ x in (0 : ℝ)..1, ‖∑ n ∈ Finset.range (N + 1), f n x‖ ^ 2 : ℝ)) : ℂ) = ((N + 1 : ℕ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [key]
    have hm : ∀ m ∈ Finset.range (N + 1), ∫ x in (0 : ℝ)..1, ∑ n ∈ Finset.range (N + 1),
        f m x * Complex.exp (-(2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))) = 1 := by
      intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [hf, mo480673_int]
        simp [Finset.mem_range.mp hm]
      · intro n _
        apply Continuous.intervalIntegrable
        simp only [hf]
        fun_prop
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_congr rfl hm]
      simp
    · intro m _
      apply Continuous.intervalIntegrable
      simp only [hf]
      fun_prop
  have h2 : (((∫ x in (0 : ℝ)..1, ‖∑ n ∈ Finset.range (N + 1), f n x‖ ^ 2 : ℝ)) : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) := by
    rw [h1]; push_cast; rfl
  exact Complex.ofReal_injective h2
