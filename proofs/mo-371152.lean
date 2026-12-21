import OMAStatements.S_mo_371152
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_371152.main := by
  intro c hc
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1/2 : ℝ)) (r := c) (by norm_num) hc
  rw [Real.Gamma_one_half_eq] at key
  have h1 : ∀ t ∈ Set.Ioi (0:ℝ), Real.exp (-t * c) / Real.sqrt t = t ^ ((1/2:ℝ) - 1) * Real.exp (-(c * t)) := by
    intro t ht
    have ht' : (0:ℝ) < t := ht
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht'.le]
    norm_num
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi h1, key]
  rw [Real.sqrt_div' _ hc.le, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, div_eq_mul_inv, mul_comm]
