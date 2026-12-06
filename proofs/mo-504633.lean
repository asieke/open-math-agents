import OMAStatements.S_mo_504633

open MeasureTheory Metric
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hin hout
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hWc : IsCompact (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    hK.add (isCompact_closedBall 0 r)
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    hWc.measure_lt_top.ne
  have hrR : 0 ≤ r / R := div_nonneg hr hR.le
  have hrρ : 0 ≤ r / ρ := div_nonneg hr hρ.le
  -- lower inclusion
  have hlow : AffineMap.homothety d (1 + r / R) '' K ⊆ K + closedBall 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, hx, (r / R) • (x - d), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrR]
      have hxd : ‖x - d‖ ≤ R := by
        have := hout hx
        rwa [mem_closedBall, dist_eq_norm] at this
      calc r / R * ‖x - d‖ ≤ r / R * R := mul_le_mul_of_nonneg_left hxd hrR
        _ = r := div_mul_cancel₀ r hR.ne'
    · simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
  -- upper inclusion
  have hup : K + closedBall 0 r ⊆ AffineMap.homothety c (1 + r / ρ) '' K := by
    rintro _ ⟨x, hx, b, hb, rfl⟩
    rw [mem_closedBall_zero_iff] at hb
    have h1 : (0 : ℝ) < 1 + r / ρ := by linarith
    have hw : c + (ρ / r) • b ∈ K := by
      apply hin
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hρ.le hr)]
      rcases hr.eq_or_lt with h0 | h0
      · rw [← h0]; simp [hρ.le]
      · calc ρ / r * ‖b‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hb (div_nonneg hρ.le hr)
          _ = ρ := div_mul_cancel₀ ρ h0.ne'
    refine ⟨(1 / (1 + r / ρ)) • x + ((r / ρ) / (1 + r / ρ)) • (c + (ρ / r) • b), ?_, ?_⟩
    · refine hconv hx hw (by positivity) (by positivity) ?_
      field_simp
    · simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      rcases hr.eq_or_lt with h0 | h0
      · subst h0
        have hb0 : b = 0 := by simpa using hb
        subst hb0
        simp
      · have e1 : (1 + r / ρ) * (1 / (1 + r / ρ)) = 1 := by field_simp
        have e2 : (1 + r / ρ) * ((r / ρ) / (1 + r / ρ)) = r / ρ := by field_simp
        have e3 : (r / ρ) * (ρ / r) = 1 := by field_simp
        rw [smul_sub, smul_add, smul_smul, smul_smul, e1, e2, smul_add, smul_smul, e3]
        module
  have hvol1 : volume (AffineMap.homothety d (1 + r / R) '' K) =
      ENNReal.ofReal ((1 + r / R) ^ n) * volume K := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  have hvol2 : volume (AffineMap.homothety c (1 + r / ρ) '' K) =
      ENNReal.ofReal ((1 + r / ρ) ^ n) * volume K := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      abs_of_nonneg (by positivity)]
  have hL := measure_mono (μ := volume) hlow
  have hU := measure_mono (μ := volume) hup
  rw [hvol1] at hL
  rw [hvol2] at hU
  have hL' := ENNReal.toReal_mono hWfin hL
  have hU' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin) hU
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hL' hU'
  intro V W
  constructor
  · show ((1 + r / R) ^ n - 1) * (volume K).toReal ≤
      (volume (K + closedBall 0 r)).toReal - (volume K).toReal
    linarith
  · show (volume (K + closedBall 0 r)).toReal - (volume K).toReal ≤
      ((1 + r / ρ) ^ n - 1) * (volume K).toReal
    linarith
