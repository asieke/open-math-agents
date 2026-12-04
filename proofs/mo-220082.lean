import OMAStatements.S_mo_220082

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have hnorm : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum a a s]
    simp [pow_two]
  apply (le_div_iff₀' hR).2
  rw [hnorm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi)
    (sq_nonneg (a i))).trans hE
