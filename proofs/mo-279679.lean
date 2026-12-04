import OMAStatements.S_mo_279679

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  refine le_min ?_ ?_
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  · have h := (real_inner_le_norm (x - c) g).trans
      (mul_le_mul_of_nonneg_right hxc (norm_nonneg g))
    rw [inner_sub_left (𝕜 := ℝ)] at h
    simpa only [add_comm] using (sub_le_iff_le_add.mp h)
