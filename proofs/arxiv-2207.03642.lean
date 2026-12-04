import OMAStatements.S_arxiv_2207_03642

open OMA.S_arxiv_2207_03642

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hσ_cont, hσ_mul⟩ := hσ
  have hproduct (g h : M) :
      (τ g * twist (fun g => action g) σ g (τ h)) * σ (g * h) =
        (τ g * σ g) * action g (τ h * σ h) := by
    change (τ g * (σ g * action g (τ h) * (σ g)⁻¹)) * σ (g * h) =
      (τ g * σ g) * action g (τ h * σ h)
    rw [hσ_mul g h, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]
  constructor
  · constructor
    · rintro ⟨hτ_cont, hτ_mul⟩
      refine ⟨hτ_cont.mul hσ_cont, ?_⟩
      intro g h
      exact (congrArg (· * σ (g * h)) (hτ_mul g h)).trans (hproduct g h)
    · rintro ⟨hτ_cont, hτ_mul⟩
      have hcontinuous : Continuous (fun g => (τ g * σ g) * (σ g)⁻¹) :=
        hτ_cont.mul hσ_cont.inv
      refine ⟨?_, ?_⟩
      · simpa only [mul_inv_cancel_right] using hcontinuous
      · intro g h
        exact mul_right_cancel ((hτ_mul g h).trans (hproduct g h).symm)
  · funext g x
    change τ g * (σ g * action g x * (σ g)⁻¹) * (τ g)⁻¹ =
      (τ g * σ g) * action g x * (τ g * σ g)⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]
