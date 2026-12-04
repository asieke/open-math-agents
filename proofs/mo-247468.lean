import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ hμ_one
  have hendpoint : 0 ≤ (1 - μ) / s :=
    div_nonneg (sub_nonneg.mpr hμ_one) hs.le
  constructor
  · rw [div_mul_cancel₀ _ hs.ne', show 1 - μ - 1 = -μ by ring, abs_neg,
      abs_of_nonneg hμ]
  · intro w hw
    have hprod : 1 - μ ≤ w * s := by
      linarith [(abs_le.mp hw).1]
    have hle : (1 - μ) / s ≤ w := (div_le_iff₀ hs).2 hprod
    rw [abs_of_nonneg hendpoint]
    exact hle.trans (le_abs_self w)
