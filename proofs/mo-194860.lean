import OMAStatements.S_mo_194860

open OMA.S_mo_194860 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro h
  have hlag : ∀ T : Submodule ℝ Plane, lag 1 T ↔ lag 2 T := by
    intro T
    simp [lag, omega]
  obtain ⟨f, g, hbij, -, -, -, hf, -, hω⟩ :=
    h (Metric.ball (0 : Plane) 1) Metric.isOpen_ball 1 2 one_pos two_pos hlag
  set U : Set Plane := Metric.ball (0 : Plane) 1 with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hdet : ∀ x ∈ U, (fderiv ℝ f x).det = 1 / 2 := by
    intro x hx
    have h1 := hω x hx (Pi.single 0 1) (Pi.single 1 1)
    have h2 : (fderiv ℝ f x).det
        = (fderiv ℝ f x (Pi.single 0 1)) 0 * (fderiv ℝ f x (Pi.single 1 1)) 1
          - (fderiv ℝ f x (Pi.single 1 1)) 0 * (fderiv ℝ f x (Pi.single 0 1)) 1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp [LinearMap.toMatrix'_apply]
    simp [omega] at h1
    rw [h2]
    linarith
  have hderiv : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := by
    intro x hx
    have hd : DifferentiableAt ℝ f x :=
      ((hf.differentiableOn (by simp)) x hx).differentiableAt (hUo.mem_nhds hx)
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have key := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume)
    hUo.measurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at key
  have hconst : ∫⁻ x in U, ENNReal.ofReal |(fderiv ℝ f x).det| ∂volume
      = ENNReal.ofReal (1 / 2) * volume U := by
    rw [setLIntegral_congr_fun hUo.measurableSet
      (g := fun _ => ENNReal.ofReal (1 / 2))]
    · simp
    · intro x hx
      simp only
      rw [hdet x hx, abs_of_pos (by norm_num)]
  rw [hconst] at key
  have hpos : volume U ≠ 0 := (Metric.measure_ball_pos volume (0 : Plane) one_pos).ne'
  have hfin : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have hhalf : ENNReal.ofReal (1 / 2) ≠ 1 := by
    intro h3
    have := (ENNReal.ofReal_eq_one).1 h3
    norm_num at this
  apply hhalf
  have : ENNReal.ofReal (1 / 2) * volume U = 1 * volume U := by rw [key, one_mul]
  exact (ENNReal.mul_left_inj hpos hfin).1 this
