import OMAStatements.S_mo_181824

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hcomparison (x : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x := by
    rw [inner_sub_left, sub_pos]
  let v := a - b
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let x := ‖v‖⁻¹ • v
  have hnorm : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ (ne_of_gt hv)]
  have hinner : inner ℝ v x = ‖v‖ := by
    dsimp only [x]
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hv), one_mul]
  have hpositive : inner ℝ a x > inner ℝ b x := (hcomparison x).mpr (hinner ▸ hv)
  refine ⟨hcomparison, ⟨x, hnorm, hpositive⟩, ⟨-x, (norm_neg x).trans hnorm, ?_⟩⟩
  rw [inner_neg_right, inner_neg_right]
  exact neg_lt_neg hpositive
