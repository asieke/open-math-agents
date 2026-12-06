import OMAStatements.S_mo_381048

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hsurj hpair
  let J : Y ≃L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := Y))
      hsurj).toContinuousLinearEquiv
  let A : StrongDual ℝ X ≃L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    ContinuousLinearEquiv.arrowCongr T (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨J.trans A.symm, ?_⟩
  ext y
  have h1 : A (S y) = J y := by
    ext f
    show S y (T.symm f) = f y
    rw [← hpair]
    simp
  have h2 : A.symm (J y) = S y := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact h1.symm
  rename_i x
  exact congrArg (fun g => g x) h2
