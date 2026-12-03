import OMAStatements.S_mo_299405

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)
  have hlog (t : ℝ) :
      Real.log (OMA.S_mo_299405.density t) =
        -(t ^ 2) / 2 - Real.log (Real.sqrt (2 * Real.pi)) := by
    unfold OMA.S_mo_299405.density
    rw [Real.log_div (Real.exp_pos _).ne' hsqrt.ne', Real.log_exp]
  simp only [hlog, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
