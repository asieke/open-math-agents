import OMAStatements.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX ha hC j
  have hbound (i : ℕ) : ‖a i j * X i‖ ≤ |a i j| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have hsum : Summable (fun i => a i j * X i) := (ha j).of_norm_bounded hbound
  rw [← Real.norm_eq_abs]
  exact (hsum.hasSum.norm_le_of_bounded (ha j).hasSum hbound).trans (hC j)
