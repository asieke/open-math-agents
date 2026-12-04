import OMAStatements.S_arxiv_2504_00688

open MeasureTheory OMA.S_arxiv_2504_00688

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ henergy hincrement
  rw [← integral_add henergy hincrement]
  apply congrArg (integral μ : (Ω → ℝ) → ℝ)
  funext x
  simp only [step, kinetic, smul_eq_mul, inner_add_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hτ)]
  field_simp [ne_of_gt hτ]
  rw [real_inner_comm (v₁ x) (v₀ x), norm_sub_sq_real]
  ring
