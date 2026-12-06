import OMAStatements.S_mo_235223

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  have hsub : Set.pi Set.univ (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      ⊆ OMA.S_mo_235223.config n d := by
    intro x hx
    have h : ∀ i, ‖x i‖ < 1 / 2 := fun i => by
      have := hx i (Set.mem_univ i)
      simpa using this
    refine ⟨fun i => by linarith [h i], fun i j => ?_⟩
    calc ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 := by linarith [h i, h j]
  have hvol : MeasureTheory.volume (Set.pi Set.univ
      (fun _ : Fin n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
      = MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  have hball : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
      = (1 / 2 : ENNReal) ^ d * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [MeasureTheory.Measure.addHaar_ball_of_pos _ _ (by norm_num)]
    simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.inv_pow]
  constructor
  · rw [← hvol]; exact MeasureTheory.measure_mono hsub
  · calc (1 / 2 : ENNReal) ^ (n * d) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n
        = MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ^ n := by
          rw [hball, mul_pow, ← pow_mul, mul_comm d n]
      _ ≤ _ := by rw [← hvol]; exact MeasureTheory.measure_mono hsub
