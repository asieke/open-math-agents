import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

/-! Dyadic interpolation for prefix sums. -/

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J h
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (C : ℝ), ?_⟩
  refine Filter.eventually_atTop.2 ⟨max 1 (2 ^ J), ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left 1 (2 ^ J)) hx
  have hxJ : 2 ^ J ≤ x := le_trans (le_max_right 1 (2 ^ J)) hx
  set j : ℕ := Nat.log 2 x + 1 with hjdef
  have hJlog : J ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hxJ
  have hJj : J ≤ j := by omega
  have hxlt : x < 2 ^ j := by
    have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
    simpa [hjdef, Nat.succ_eq_add_one] using hlt
  have hpowle : 2 ^ (Nat.log 2 x) ≤ x := Nat.pow_log_le_self 2 (by omega)
  have h2jle : 2 ^ j ≤ 2 * x := by
    have heq : 2 ^ j = 2 ^ (Nat.log 2 x) * 2 := by rw [hjdef, pow_succ]
    rw [heq]
    have hmul : 2 ^ (Nat.log 2 x) * 2 ≤ x * 2 := Nat.mul_le_mul_right 2 hpowle
    calc 2 ^ (Nat.log 2 x) * 2 ≤ x * 2 := hmul
      _ = 2 * x := Nat.mul_comm x 2
  have hsub : range (x + 1) ⊆ range (2 ^ j + 1) :=
    Finset.range_subset_range.2 (by omega)
  have hsumle : ∑ n ∈ range (x + 1), a n ≤ ∑ n ∈ range (2 ^ j + 1), a n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; exact Nat.zero_le _)
  have hbound : ∑ n ∈ range (2 ^ j + 1), a n ≤ C * 2 ^ j := h j hJj
  have hnat : ∑ n ∈ range (x + 1), a n ≤ C * (2 * x) := by
    have h1 : ∑ n ∈ range (x + 1), a n ≤ C * 2 ^ j := le_trans hsumle hbound
    have h2 : C * 2 ^ j ≤ C * (2 * x) := Nat.mul_le_mul_left C h2jle
    exact le_trans h1 h2
  have hnonneg : 0 ≤ ∑ n ∈ range (x + 1), (a n : ℝ) := by
    apply Finset.sum_nonneg
    intro n _
    exact Nat.cast_nonneg _
  have hreal : (∑ n ∈ range (x + 1), (a n : ℝ)) ≤ 2 * (C : ℝ) * (x : ℝ) := by
    calc (∑ n ∈ range (x + 1), (a n : ℝ))
        = ((∑ n ∈ range (x + 1), a n : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ((C * (2 * x) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 2 * (C : ℝ) * (x : ℝ) := by push_cast; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (Nat.cast_nonneg x)]
  exact hreal
