import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter

lemma log_pow_le_floor_aux (A x : ℕ) (hx : 1 ≤ x) :
    (Nat.log 3 x) ^ A ≤ ⌊Real.log x ^ A⌋₊ := by
  apply Nat.le_floor
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_three_gt_d9
    norm_num at h ⊢
    linarith
  have hlogx : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have h1 : ((Nat.log 3 x : ℕ) : ℝ) ≤ Real.logb 3 x := Real.natLog_le_logb x 3
  have h2 : Real.logb 3 x ≤ Real.log x := by
    rw [Real.logb]
    exact div_le_self hlogx hlog3
  have hle : ((Nat.log 3 x : ℕ) : ℝ) ≤ Real.log x := le_trans h1 h2
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle A

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  intro h
  obtain ⟨A, hA⟩ := h
  refine ⟨A, ?_⟩
  have hge : ∀ᶠ x : ℕ in atTop, 1 ≤ x :=
    Filter.eventually_atTop.2 ⟨1, fun x hx => hx⟩
  filter_upwards [hA, hge] with x hx hx1
  obtain ⟨j, s, hjpos, hjle, hspos, hsle, hdvd, hsq, hprime⟩ := hx
  have hb := log_pow_le_floor_aux A x hx1
  have hsp : s * ((x + j) / s) = x + j := Nat.mul_div_cancel' hdvd
  have hlt : s < (x + j) / s := by
    apply Nat.lt_of_mul_lt_mul_left (a := s)
    rw [hsp]
    have h2 : s * s = s ^ 2 := by ring
    rw [h2]
    exact hsq
  refine ⟨(x + j) / s, s, hprime, hspos, hlt, le_trans hsle hb, ?_, ?_⟩
  · rw [hsp]; omega
  · rw [hsp]
    exact Nat.add_le_add_left (le_trans hjle hb) x
