import OMAStatements.S_mo_406510

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  let : MeasureTheory.IsProbabilityMeasure μ := hμ
  have htrace : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    let A : Matrix (Fin 1) (Fin 1) ℂ := U
    have hunitary : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
    have hentry : A 0 0 * star (A 0 0) = 1 := by
      simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply,
        Matrix.one_apply_eq] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hunitary
    have hnorm : ‖A 0 0‖ = 1 := by
      apply (mul_self_inj_of_nonneg (norm_nonneg _) zero_le_one).mp
      simpa only [norm_mul, norm_star, norm_one, one_mul] using
        congrArg (fun z : ℂ => ‖z‖) hentry
    change ‖Matrix.trace A‖ = 1
    simpa only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply] using hnorm
  exact MeasureTheory.integral_eq_const (Filter.Eventually.of_forall htrace)
