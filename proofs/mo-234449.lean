import OMAStatements.S_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by
  intro t ht ht₁
  dsimp only
  have hsub : 0 < 1 - t := sub_pos.mpr ht₁
  have hratio : 0 ≤ (1 - t) / t := div_nonneg hsub.le ht.le
  have hfirst : 0 ≤ 1 / (2 * t) := by positivity
  have hthird : 0 ≤ 2 * (1 - t) := by positivity
  have hproduct : ((1 - t) * t) * ((1 - t) / t) = (1 - t) * (1 - t) := by
    field_simp [ne_of_gt ht]
  have hsqrt : Real.sqrt ((1 - t) * t) * Real.sqrt ((1 - t) / t) = 1 - t := by
    rw [← Real.sqrt_mul (mul_nonneg hsub.le ht.le), hproduct,
      Real.sqrt_mul_self hsub.le]
  rw [Real.sqrt_sq hfirst, Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hthird,
    Real.sqrt_mul_self ht.le, Real.sqrt_mul_self hsub.le,
    div_self (ne_of_gt ht), div_self (ne_of_gt hsub), Real.sqrt_one]
  simp only [one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hden : 0 < 1 + 1 / (2 * t) := by positivity
    apply (eq_div_iff (ne_of_gt hden)).2
    field_simp [ne_of_gt ht]
    ring
  · rw [hsqrt, Real.mul_self_sqrt hratio]
    have hden : 0 < 1 + (1 - t) / t := by positivity
    apply (eq_div_iff (ne_of_gt hden)).2
    field_simp [ne_of_gt ht]
    ring
  · have hden : 0 < 1 + 2 * (1 - t) := by positivity
    apply (eq_div_iff (ne_of_gt hden)).2
    ring
