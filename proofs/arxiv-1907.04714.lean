import OMAStatements.S_arxiv_1907_04714

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_04714.main := by
  intro E F _ _ _ _ _ _ a b ha hb hab
  have key : ContinuousLinearMap.adjoint a = b := by
    ext y
    have hy : a (b y) = y := by
      have := congrArg (fun f => f y) hab
      simpa using this
    have h2 : ‖ContinuousLinearMap.adjoint a‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact ha
    have h1 : ‖ContinuousLinearMap.adjoint a y‖ ≤ ‖y‖ := by
      calc ‖ContinuousLinearMap.adjoint a y‖
          ≤ ‖ContinuousLinearMap.adjoint a‖ * ‖y‖ := (ContinuousLinearMap.adjoint a).le_opNorm y
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
    have h3 : ‖b y‖ ≤ ‖y‖ := by
      calc ‖b y‖ ≤ ‖b‖ * ‖y‖ := b.le_opNorm y
        _ ≤ 1 * ‖y‖ := by gcongr
        _ = ‖y‖ := one_mul _
    have h4 : inner ℂ (ContinuousLinearMap.adjoint a y) (b y) = inner ℂ y y := by
      rw [ContinuousLinearMap.adjoint_inner_left, hy]
    have h5 : ‖ContinuousLinearMap.adjoint a y - b y‖ ^ 2 ≤ 0 := by
      rw [@norm_sub_sq ℂ, h4, inner_self_eq_norm_sq]
      have e1 : ‖ContinuousLinearMap.adjoint a y‖ ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have e2 : ‖b y‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      linarith
    have h6 : ‖ContinuousLinearMap.adjoint a y - b y‖ = 0 := by
      have := norm_nonneg (ContinuousLinearMap.adjoint a y - b y)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h6)
  have key2 : a = ContinuousLinearMap.adjoint b := by
    rw [← key, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨?_, key2⟩
  rw [← key2]; exact hab
