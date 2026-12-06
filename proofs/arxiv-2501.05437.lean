import OMAStatements.S_arxiv_2501_05437

open Filter Topology MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_05437.main := by
  intro f f' ν a hν hderiv hlim
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hderiv
  have hbd : ∀ᶠ t in atTop, |t ^ ν * f' t| ≤ |a| + 1 :=
    hlim.abs.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hbd
  obtain ⟨T, hT1, hT2, hT0⟩ : ∃ T : ℝ, T₁ ≤ T ∧ T₂ ≤ T ∧ 0 < T :=
    ⟨max (max T₁ T₂) 1, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), lt_of_lt_of_le one_pos (le_max_right _ _)⟩
  have hint : IntegrableOn f' (Ioi T) := by
    have h1 : IntegrableOn (fun t : ℝ => (|a| + 1) * t ^ (-ν)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hT0).const_mul _
    refine Integrable.mono' h1 ?_ ?_
    · have hm : AEStronglyMeasurable (deriv f) (volume.restrict (Ioi T)) :=
        (measurable_deriv f).aestronglyMeasurable
      refine hm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hT₁ t (hT1.trans (le_of_lt ht))).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hT0.trans ht
      have hpos : 0 < t ^ ν := Real.rpow_pos_of_pos ht0 ν
      have h2 := hT₂ t (hT2.trans (le_of_lt ht))
      rw [abs_mul, abs_of_pos hpos] at h2
      rw [Real.norm_eq_abs, Real.rpow_neg ht0.le]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith
  have hL := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun x hx => hT₁ x (hT1.trans (le_of_lt hx))) hint
  refine ⟨limUnder atTop f, hL, ?_⟩
  have hgt : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have key := HasDerivAt.lhopital_zero_atTop
    (f := fun t => f t - limUnder atTop f) (g := fun t : ℝ => t ^ (1 - ν))
    (f' := f') (g' := fun t : ℝ => (1 - ν) * t ^ (1 - ν - 1)) (l := 𝓝 (a / (1 - ν)))
    (hderiv.mono fun t ht => ht.sub_const _)
    (hgt.mono fun t ht => Real.hasDerivAt_rpow_const (Or.inl ht.ne'))
    (hgt.mono fun t ht => mul_ne_zero (by linarith) (Real.rpow_pos_of_pos ht _).ne')
    (by simpa using hL.sub_const (limUnder atTop f))
    (by
      have := tendsto_rpow_neg_atTop (y := ν - 1) (by linarith)
      simpa using this)
    (by
      refine (hlim.div_const (1 - ν)).congr' ?_
      filter_upwards [hgt] with t ht
      have hpos : 0 < t ^ ν := Real.rpow_pos_of_pos ht ν
      have : t ^ (1 - ν - 1) = (t ^ ν)⁻¹ := by
        rw [← Real.rpow_neg ht.le]; congr 1; ring
      rw [this]
      field_simp)
  refine key.congr' ?_
  filter_upwards [hgt] with t ht
  have : t ^ (1 - ν) = (t ^ (ν - 1))⁻¹ := by
    rw [← Real.rpow_neg ht.le]; congr 1; ring
  rw [this, div_inv_eq_mul, mul_comm]
