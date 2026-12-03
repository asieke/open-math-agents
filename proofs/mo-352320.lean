import OMAStatements.S_mo_352320

open OMA.S_mo_352320 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  constructor
  · simp [fiber]
  · intro s hs
    apply (Ideal.eq_top_iff_one (fiber s)).2
    have hx : (X : ℚ[X]) ∈ fiber s := by
      exact Ideal.subset_span (by simp)
    have hxs : X + C s ∈ fiber s := by
      exact Ideal.subset_span (by simp)
    have hc : C s ∈ fiber s := by
      simpa only [add_sub_cancel_left] using (fiber s).sub_mem hxs hx
    simpa only [← C_mul, inv_mul_cancel₀ hs, C_1] using
      (fiber s).mul_mem_left (C (s⁻¹)) hc
