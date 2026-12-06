import OMAStatements.S_mo_404604

theorem OMA.solution : type_of% @OMA.S_mo_404604.main := by
  intro n m z X Y
  have hXs : ∀ (i : Fin m) (x : ℝ), X (Pi.single i x) = x • z i.castSucc := by
    intro i x
    simp [X, LinearMap.sum_apply, Pi.single_apply]
  have hYs : ∀ (i : Fin m) (x : ℝ), Y (Pi.single i x) = x • z i.succ := by
    intro i x
    simp [Y, LinearMap.sum_apply, Pi.single_apply]
  have key : ∀ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ i : Fin m, A (z i.castSucc) = z i.succ) → A.comp X = Y := by
    intro A hA
    refine LinearMap.pi_ext (fun i x => ?_)
    rw [LinearMap.comp_apply, hXs, hYs, map_smul, hA]
  refine ⟨⟨fun ⟨A, hA⟩ => ?_, fun h => ?_⟩, ?_⟩
  · intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← key A hA, LinearMap.comp_apply, hc, map_zero]
  · let f : LinearMap.range X →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (X.ker.liftQ Y h).comp X.quotKerEquivRange.symm.toLinearMap
    obtain ⟨A, hA⟩ := LinearMap.exists_extend f
    refine ⟨A, fun i => ?_⟩
    have h1 : A (X (Pi.single i 1)) = Y (Pi.single i 1) := by
      have := congrArg (fun g => g ⟨X (Pi.single i 1), LinearMap.mem_range_self _ _⟩) hA
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
      rw [this]
      simp [f, LinearMap.quotKerEquivRange_symm_apply_image]
    simpa [hXs, hYs] using h1
  · intro A P G hA hXG hPP hP
    have hYG : Y.comp G = A.comp P := by
      rw [← key A hA, LinearMap.comp_assoc, hXG]
    refine ⟨hYG, fun ε hε => ⟨fun H u hu => ?_, fun H u => ?_⟩⟩
    · have := H u
      rw [LinearMap.mem_ker] at hu
      simpa [hYG, hu] using this
    · rw [hYG, LinearMap.comp_apply, ← map_sub]
      have hk : u - P u ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have := congrArg (fun g => g u) hPP
        simp only [LinearMap.comp_apply] at this
        rw [this, sub_self]
      calc ‖A (u - P u)‖ ≤ ε * ‖u - P u‖ := H _ hk
        _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_left (hP u) hε
