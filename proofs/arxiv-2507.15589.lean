import OMAStatements.S_arxiv_2507_15589

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hmeas h01 hp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  -- the event of interest
  have hAmeas : MeasurableSet {w | r * N ≤ ∑ i, X i w} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _ => hmeas i))
  have hSmeas : ∀ i, MeasurableSet {w | X i w = 1} := fun i =>
    (hmeas i) (measurableSet_singleton 1)
  -- each X i is the indicator of {X i = 1}
  have hXeq : ∀ i w, X i w = Set.indicator {w | X i w = 1} (fun _ => (1:ℝ)) w := by
    intro i w
    by_cases h : X i w = 1
    · simp [Set.indicator, h]
    · have h0 := (h01 i w).resolve_right h
      simp [Set.indicator, h0]
  have hint : ∀ i, Integrable (fun w => X i w) μ := by
    intro i
    have : (fun w => X i w) = Set.indicator {w | X i w = 1} (fun _ => (1:ℝ)) := by
      funext w; exact hXeq i w
    rw [this]
    exact (integrable_const (1:ℝ)).indicator (hSmeas i)
  have hintX : ∀ i, ∫ w, X i w ∂μ = μ.real {w | X i w = 1} := by
    intro i
    have : (fun w => X i w) = Set.indicator {w | X i w = 1} (fun _ => (1:ℝ)) := by
      funext w; exact hXeq i w
    rw [this, integral_indicator (hSmeas i)]
    simp
  -- pointwise bound on the sum
  have hpt : ∀ w, ∑ i, X i w ≤
      (N:ℝ) * Set.indicator {w | r * N ≤ ∑ i, X i w} (fun _ => (1:ℝ)) w + r * N := by
    intro w
    by_cases hw : r * N ≤ ∑ i, X i w
    · have hle : ∑ i, X i w ≤ ∑ _i : Fin N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rcases h01 i w with h | h <;> simp [h]
      have hmem : w ∈ {w | r * N ≤ ∑ i, X i w} := hw
      rw [Set.indicator_of_mem hmem]
      simp at hle
      have : 0 ≤ r * N := mul_nonneg hr hN'.le
      linarith
    · have hnmem : w ∉ {w | r * N ≤ ∑ i, X i w} := hw
      rw [Set.indicator_of_notMem hnmem]
      rw [not_le] at hw
      linarith
  have hintR : Integrable
      (fun w => (N:ℝ) * Set.indicator {w | r * N ≤ ∑ i, X i w} (fun _ => (1:ℝ)) w + r * N) μ :=
    (((integrable_const (1:ℝ)).indicator hAmeas).const_mul (N:ℝ)).add (integrable_const _)
  have key : ∫ w, ∑ i, X i w ∂μ ≤
      ∫ w, ((N:ℝ) * Set.indicator {w | r * N ≤ ∑ i, X i w} (fun _ => (1:ℝ)) w + r * N) ∂μ :=
    integral_mono (integrable_finsetSum _ (fun i _ => hint i)) hintR hpt
  have hL : ∫ w, ∑ i, X i w ∂μ = ∑ i, μ.real {w | X i w = 1} := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_congr rfl (fun i _ => hintX i)
  have hR : ∫ w, ((N:ℝ) * Set.indicator {w | r * N ≤ ∑ i, X i w} (fun _ => (1:ℝ)) w + r * N) ∂μ
      = (N:ℝ) * μ.real {w | r * N ≤ ∑ i, X i w} + r * N := by
    rw [integral_add (((integrable_const (1:ℝ)).indicator hAmeas).const_mul (N:ℝ))
      (integrable_const _), integral_const_mul, integral_indicator hAmeas]
    simp
  have hsum : (N:ℝ) * p ≤ ∑ i, μ.real {w | X i w = 1} := by
    have : ∑ _i : Fin N, p ≤ ∑ i, μ.real {w | X i w = 1} :=
      Finset.sum_le_sum (fun i _ => hp i)
    simpa using this
  rw [hL, hR] at key
  have hfin : (N:ℝ) * (p - r) ≤ (N:ℝ) * μ.real {w | r * N ≤ ∑ i, X i w} := by
    nlinarith
  exact le_of_mul_le_mul_left hfin hN'
