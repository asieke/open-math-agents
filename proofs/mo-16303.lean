import OMAStatements.S_mo_16303

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  have hsum : (∑ i, ((k i)^2 + (k i + a i)^2)) =
      (1 / 2 : ℝ) * (∑ i, (a i)^2) + 2 * (∑ i, (k i + a i / 2)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← Real.exp_add]
  apply congrArg Real.exp
  rw [hsum]
  field_simp [hT]
  ring
