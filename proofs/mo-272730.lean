import OMAStatements.S_mo_272730

open OMA.S_mo_272730

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply (0 : Fin 4)).abs
    all_goals exact continuous_const
  · intro h
    let line : ℝ → Fin 4 → ℝ := fun t => Fin.cons t 0
    have hline : DifferentiableAt ℝ line 0 := by
      apply differentiableAt_pi.mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact differentiableAt_id
      · exact differentiableAt_const (0 : ℝ)
    have hline_zero : line 0 = 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have hfirst := differentiableAt_pi.mp h (0 : Fin 4)
    rw [← hline_zero] at hfirst
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := hfirst.comp 0 hline
    exact not_differentiableAt_abs_zero habs
  · intro x hx
    have hd : DifferentiableAt ℝ cusp x := by
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i
      · exact (differentiableAt_apply (0 : Fin 4) x).abs hx
      all_goals exact differentiableAt_const (0 : ℝ)
    refine ⟨hd, Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 4) ?_⟩
    intro j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    change ((ContinuousLinearMap.proj (1 : Fin 4)).comp (fderiv ℝ cusp x))
      (Pi.basisFun ℝ (Fin 4) j) = 0
    have hzero : fderiv ℝ (fun y => cusp y (1 : Fin 4)) x = 0 :=
      fderiv_const_apply (0 : ℝ)
    simp only [← fderiv_apply hd, hzero, zero_apply]
