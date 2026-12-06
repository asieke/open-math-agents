import OMAStatements.S_mo_266357
open OMA.S_mo_266357 Filter Topology

lemma keyA (a p q r s : ℝ) (ha : 1 < a) (hd : p * s - q * r = 0)
    (h : (a - p)^2 + q^2 + r^2 + (1 - s)^2 ≤ 1) : p = a := by
  have h1 : q^2 + r^2 ≥ 2 * (p*s) := by nlinarith [sq_nonneg (q - r)]
  have h2 : q^2 + r^2 ≥ -2 * (p*s) := by nlinarith [sq_nonneg (q + r)]
  rcases le_total s 0 with hs | hs
  · have : (p - s - a)^2 - 2*(a+1)*s ≤ 0 := by nlinarith
    have hs0 : s = 0 := by nlinarith [sq_nonneg (p - s - a)]
    subst hs0
    nlinarith [sq_nonneg (p - a)]
  · have : (p + s - a)^2 + 2*(a-1)*s ≤ 0 := by nlinarith
    have hs0 : s = 0 := by nlinarith [sq_nonneg (p + s - a)]
    subst hs0
    nlinarith [sq_nonneg (p - a)]

lemma keyB (a p q r s : ℝ) (ha : 0 < a) (ha1 : a < 1) (hd : p * s - q * r = 0)
    (h : (a - p)^2 + q^2 + r^2 + (1 - s)^2 ≤ a^2) : p = 0 := by
  have h1 : q^2 + r^2 ≥ 2 * (p*s) := by nlinarith [sq_nonneg (q - r)]
  have h2 : q^2 + r^2 ≥ -2 * (p*s) := by nlinarith [sq_nonneg (q + r)]
  rcases le_total p 0 with hp | hp
  · have : (s - p - 1)^2 - 2*(1+a)*p ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (s - p - 1)]
  · have : (p + s - 1)^2 + 2*(1-a)*p ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (p + s - 1)]

theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hdiff
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → Mat, Y = fun t => 1 + t • Matrix.single 0 0 1 := ⟨_, rfl⟩
  have hYc : Continuous Y := hY ▸ continuous_const.add (continuous_id.smul continuous_const)
  have hY0 : Y 0 = 1 := by simp [hY]
  have hYe : ∀ t, Y t 0 0 = 1 + t ∧ Y t 0 1 = 0 ∧ Y t 1 0 = 0 ∧ Y t 1 1 = 1 := by
    intro t; simp [hY]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => F (Y t) 0 0 := ⟨_, rfl⟩
  have hgc : ContinuousAt g 0 := by
    have h1 : ContinuousAt F (Y 0) := hY0 ▸ hdiff.continuousAt
    have h2 : ContinuousAt (fun t => F (Y t)) 0 := h1.comp hYc.continuousAt
    rw [hg]
    exact ((continuous_apply 0).comp (continuous_apply 0)).continuousAt.comp h2
  have hpos : ∀ t, 0 < t → g t = 1 + t := by
    intro t ht
    obtain ⟨hd, hm⟩ := hF (Y t)
    have := hm !![1 + t, 0; 0, 0] (by simp [Matrix.det_fin_two])
    obtain ⟨e1, e2, e3, e4⟩ := hYe t
    simp only [errorSq, e1, e2, e3, e4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
    rw [Matrix.det_fin_two] at hd
    rw [hg]
    exact keyA (1 + t) _ _ _ _ (by linarith) hd (by simpa [errorSq, e1, e2, e3, e4] using this)
  have hneg : ∀ t, -1 < t → t < 0 → g t = 0 := by
    intro t ht ht'
    obtain ⟨hd, hm⟩ := hF (Y t)
    have := hm !![0, 0; 0, 1] (by simp [Matrix.det_fin_two])
    obtain ⟨e1, e2, e3, e4⟩ := hYe t
    simp only [errorSq, e1, e2, e3, e4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
    rw [Matrix.det_fin_two] at hd
    rw [hg]
    exact keyB (1 + t) _ _ _ _ (by linarith) (by linarith) hd (by simpa [errorSq, e1, e2, e3, e4] using this)
  have L1 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos t ht).symm
  have L2 : Tendsto g (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT (show (-1:ℝ) < 0 by norm_num)] with t ht ht2
    exact (hneg t ht2.1 ht).symm
  have E1 := tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds) L1
  have E2 := tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds) L2
  linarith
