import OMAStatements.S_mo_344465
import Mathlib

namespace OMA.P_mo_344465

open Real

lemma icos (k : ℤ) :
    ∫ x in (0:ℝ)..(2 * π), Real.cos ((k:ℝ) * x) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk', integral_cos]
    have h : Real.sin ((k:ℝ) * (2 * π)) = 0 := by
      have := Real.sin_int_mul_pi (2 * k); push_cast at this; rw [← this]; ring_nf
    simp [h]

lemma isin (k : ℤ) : ∫ x in (0:ℝ)..(2 * π), Real.sin ((k:ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk', integral_sin]
    have h : Real.cos ((k:ℝ) * (2 * π)) = 1 := Real.cos_int_mul_two_pi k
    simp [h]

lemma iexp (k : ℤ) :
    ∫ x in (0:ℝ)..(2 * π), Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    rw [integral_exp_mul_complex hc]
    have h : Complex.exp (Complex.I * (k : ℂ) * (2 * (π : ℂ))) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; ring
    push_cast
    rw [h]
    simp

end OMA.P_mo_344465

open OMA.P_mo_344465 Real in
theorem OMA.solution : type_of% @OMA.S_mo_344465.main := by
  have cont : ∀ (c : ℝ), IntervalIntegrable (fun x : ℝ => Real.cos (c * x)) MeasureTheory.volume 0 (2 * π) :=
    fun c => (by fun_prop : Continuous fun x : ℝ => Real.cos (c * x)).intervalIntegrable _ _
  have conts : ∀ (c : ℝ), IntervalIntegrable (fun x : ℝ => Real.sin (c * x)) MeasureTheory.volume 0 (2 * π) :=
    fun c => (by fun_prop : Continuous fun x : ℝ => Real.sin (c * x)).intervalIntegrable _ _
  refine ⟨?_, ?_⟩
  · intro m n
    have e : ∀ x : ℝ, Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) *
        starRingEnd ℂ (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
        Complex.exp (Complex.I * (((m - n : ℤ)) : ℂ) * (x : ℂ)) := by
      intro x
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    simp_rw [e]
    rw [iexp]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases h : m = n
    · simp [h]; field_simp
    · have : m - n ≠ 0 := sub_ne_zero.mpr h
      simp [this, h]
  · intro m n hm hn
    have hmn : ((m : ℤ) + n) ≠ 0 := by omega
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have e1 : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
        (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * x) + Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * x)) / 2 := by
      intro x; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    have e2 : ∀ x : ℝ, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * x) - Real.cos ((((m : ℤ) + n : ℤ) : ℝ) * x)) / 2 := by
      intro x; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    have e3 : ∀ x : ℝ, Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
        (Real.sin ((((m : ℤ) + n : ℤ) : ℝ) * x) - Real.sin ((((m : ℤ) - n : ℤ) : ℝ) * x)) / 2 := by
      intro x; push_cast; rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
    have hiff : ((m : ℤ) - n = 0) ↔ m = n := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [e1]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (cont _) (cont _), icos, icos]
      by_cases h : m = n
      · simp [h, show n ≠ 0 by omega]
      · simp [h, hmn, hiff]
    · simp_rw [e2]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (cont _) (cont _), icos, icos]
      by_cases h : m = n
      · simp [h, show n ≠ 0 by omega]
      · simp [h, hmn, hiff]
    · simp_rw [e3]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (conts _) (conts _), isin, isin]
      simp
