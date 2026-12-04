import OMAStatements.S_mo_401389

namespace OMA.S_mo_401389

lemma hermite_step (n : ℕ) (x : ℝ) :
    hermite (n + 2) x =
      2 * x * hermite (n + 1) x - 2 * ((n : ℝ) + 1) * hermite n x := by
  simp only [hermite, Nat.cast_add, Nat.cast_one]

lemma hermite_mul_pred (n : ℕ) (x : ℝ) :
    (n : ℝ) * hermite (n - 1) x = x * hermite n x - hermite (n + 1) x / 2 := by
  cases n with
  | zero => simp [hermite]
  | succ n =>
    rw [show n.succ - 1 = n by rfl, show n.succ + 1 = n + 2 by rfl,
      hermite_step, Nat.cast_succ]
    ring

lemma boundary_initial (x y : ℝ) : boundary 0 x y = 1 := by
  by_cases h : x = y
  · simp [boundary, h, hermite]
  · simp [boundary, h, hermite]
    field_simp [sub_ne_zero.mpr h]

lemma boundary_step (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y = boundary n x y +
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * (n + 1).factorial) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases h : x = y
  · subst y
    simp only [boundary, if_true, Nat.add_sub_cancel, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [hermite_mul_pred n x, hermite_step n x]
    field_simp [hfac, hn]
    ring
  · simp only [boundary, if_neg h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ, hermite_step]
    field_simp [hfac, hn, sub_ne_zero.mpr h]
    ring

end OMA.S_mo_401389

open OMA.S_mo_401389

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  induction N with
  | zero => simp [hermite, boundary_initial]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, boundary_step]
    rw [mul_assoc (t ^ (N + 1)), mul_div_assoc (t ^ (N + 1)), pow_succ t N]
    ring
