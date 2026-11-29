import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1 := by
  intro U f δ γ x₀ q M hγ hU hq hlow hx hF
  obtain ⟨F, hsmooth, hgood, hmajor, hupper⟩ := hF
  refine ⟨F, ⟨hsmooth, hgood⟩, ?_, (hupper x₀).trans (add_le_add_left hx _)⟩
  have hcomp : Continuous (F ∘ γ) := hsmooth.continuousOn.comp_continuous hγ hU
  have hinner : Continuous (fun t : ℝ => ∫ θ in (0:ℝ)..(2 * Real.pi), F (γ (t, θ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ => F (γ (t, θ))) hcomp _ _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul hq).intervalIntegrable _ _) (hinner.intervalIntegrable _ _)
  intro t ht
  have hslice : Continuous (fun θ : ℝ => F (γ (t, θ))) :=
    hcomp.comp (continuous_const.prodMk continuous_id)
  calc
    (2 * Real.pi) * q t = ∫ _ in (0:ℝ)..(2 * Real.pi), q t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ _ := intervalIntegral.integral_mono_on (by positivity)
      (continuous_const.intervalIntegrable _ _) (hslice.intervalIntegrable _ _)
      (fun θ _ => (hlow t ht θ).trans (hmajor _ (hU (t, θ))))
