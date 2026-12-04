import OMAStatements.S_mo_431828

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := hε.trans_le hεκ
  have hden : 0 < 1 + t * κ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hκ.le)
  unfold OMA.S_mo_431828.parallel
  constructor
  · have hlinear : HasDerivAt (fun x : ℝ => 1 + x * κ) κ t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const κ).const_add 1
    have hquot := (hasDerivAt_const t κ).fun_div hlinear hden.ne'
    simpa only [zero_mul, zero_sub, ← pow_two, div_pow, neg_div] using hquot
  · have hsum : t + 1 / κ = (1 + t * κ) / κ := by
      apply (eq_div_iff hκ.ne').2
      rw [add_mul, div_mul_cancel₀ _ hκ.ne', add_comm]
    have horder : t + 1 / κ ≤ t + 1 / ε :=
      add_le_add_right (one_div_le_one_div_of_le hε hεκ) t
    have hpos : 0 < t + 1 / κ := add_pos_of_nonneg_of_pos ht (one_div_pos.mpr hκ)
    have hparallel : (t + 1 / κ)⁻¹ = κ / (1 + t * κ) := by
      rw [hsum, inv_div]
    rw [← hparallel]
    exact (inv_le_inv₀ (hpos.trans_le horder) hpos).2 horder
