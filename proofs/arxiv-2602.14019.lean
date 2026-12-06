import OMAStatements.S_arxiv_2602_14019

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_14019.main := by
  intro μ A B C D f hμ0 hμ1 hA hB hC hD hfc hf0 hf T hT
  -- extend the integrand continuously to all of ℝ
  set g : ℝ → ℝ := fun s => f (max s 0) / (1 + max s 0) ^ (1 / 2 - μ) with hg
  have hgc : Continuous g := by
    have h1 : Continuous (fun s : ℝ => f (max s 0)) :=
      hfc.comp_continuous (continuous_id.max continuous_const) (fun s => Set.mem_Ici.mpr (le_max_right _ _))
    have h2 : Continuous (fun s : ℝ => (1 + max s 0) ^ (1 / 2 - μ)) := by
      refine Continuous.rpow_const (by fun_prop) (fun s => Or.inl ?_)
      have : (0:ℝ) ≤ max s 0 := le_max_right _ _
      linarith
    refine h1.div h2 (fun s => ?_)
    have h3 : (0:ℝ) ≤ max s 0 := le_max_right _ _
    have h4 : (0:ℝ) < (1 + max s 0) ^ (1 / 2 - μ) := Real.rpow_pos_of_pos (by linarith) _
    exact h4.ne'
  have hint : ∀ t, 0 ≤ t →
      (∫ s in (0:ℝ)..t, f s / (1 + s) ^ (1 / 2 - μ)) = ∫ s in (0:ℝ)..t, g s := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only [hg, max_eq_left hs.1]
  set Φ : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, g s with hΦ
  have hΦd : ∀ t, HasDerivAt Φ (g t) t :=
    fun t => (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set K : ℝ := A + C * (1 + T) ^ D with hK
  set p : ℝ := μ + 1 / 2 with hp
  have hp0 : 0 < p := by rw [hp]; linarith
  set W : ℝ → ℝ := fun t => (1 + t) ^ p / p with hW
  have hWd : ∀ t, 0 ≤ t → HasDerivAt W ((1 + t) ^ (p - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have hne : (1:ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    have h2 := (h1.rpow_const (p := p) (Or.inl hne)).div_const p
    have h3 : (1:ℝ) * p * (1 + t) ^ (p - 1) / p = (1 + t) ^ (p - 1) := by
      field_simp
    rw [h3] at h2
    exact h2
  set H : ℝ → ℝ := fun t => (K + B * Φ t) * Real.exp (-(B * W t)) with hH
  have hHd : ∀ t, 0 ≤ t → HasDerivAt H (B * g t * Real.exp (-(B * W t)) +
      (K + B * Φ t) * (Real.exp (-(B * W t)) * (-(B * (1 + t) ^ (p - 1))))) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => K + B * Φ t) (B * g t) t :=
      ((hΦd t).const_mul B).const_add K
    have h2 : HasDerivAt (fun t => Real.exp (-(B * W t)))
        (Real.exp (-(B * W t)) * (-(B * (1 + t) ^ (p - 1)))) t :=
      (((hWd t ht).const_mul B).neg).exp
    exact h1.mul h2
  have hanti : AntitoneOn H (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hHd t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hHd t ht.1.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hHd t ht.1.le).deriv]
      have ht0 : 0 ≤ t := ht.1.le
      have hft := hf t ht0
      rw [hint t ht0] at hft
      have hmono : (1 + t) ^ D ≤ (1 + T) ^ D :=
        Real.rpow_le_rpow (by linarith) (by linarith [ht.2]) hD
      have hfK : f t ≤ K + B * Φ t := by
        have := mul_le_mul_of_nonneg_left hmono hC
        simp only [hK, hΦ]; linarith
      have hgt : g t = f t * (1 + t) ^ (p - 1) := by
        simp only [hg, max_eq_left ht0]
        rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
        congr 2
        rw [hp]; ring
      have hw : 0 ≤ (1 + t) ^ (p - 1) := Real.rpow_nonneg (by linarith) _
      have he : 0 < Real.exp (-(B * W t)) := Real.exp_pos _
      rw [hgt]
      have hring : B * (f t * (1 + t) ^ (p - 1)) * Real.exp (-(B * W t)) +
          (K + B * Φ t) * (Real.exp (-(B * W t)) * (-(B * (1 + t) ^ (p - 1)))) =
          B * (1 + t) ^ (p - 1) * Real.exp (-(B * W t)) * (f t - (K + B * Φ t)) := by ring
      rw [hring]
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith
  have hH0T := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (1 + T) ^ D := Real.rpow_nonneg (by linarith) _
    have := mul_nonneg hC this
    simp only [hK]; linarith
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hW0 : 0 ≤ W 0 := by
    simp only [hW]
    positivity
  have hH0 : H 0 ≤ K := by
    simp only [hH, hΦ0, mul_zero, add_zero]
    have : Real.exp (-(B * W 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hB.le hW0
      linarith
    calc K * Real.exp (-(B * W 0)) ≤ K * 1 := mul_le_mul_of_nonneg_left this hK0
      _ = K := mul_one K
  have hHT : (K + B * Φ T) * Real.exp (-(B * W T)) ≤ K := le_trans hH0T hH0
  have hmain : K + B * Φ T ≤ K * Real.exp (B * W T) := by
    have he : 0 < Real.exp (B * W T) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_right hHT he.le
    have h2 : (K + B * Φ T) * Real.exp (-(B * W T)) * Real.exp (B * W T) = K + B * Φ T := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    rw [h2] at h1
    exact h1
  have hfT := hf T hT
  rw [hint T hT] at hfT
  have hBW : B / p * (1 + T) ^ p = B * W T := by
    simp only [hW]
    field_simp
  rw [hBW]
  have : f T ≤ K + B * Φ T := by
    simp only [hK, hΦ]; linarith
  calc f T ≤ K + B * Φ T := this
    _ ≤ K * Real.exp (B * W T) := hmain
    _ = Real.exp (B * W T) * K := mul_comm _ _
