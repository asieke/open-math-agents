import OMAStatements.S_mo_498811

open MeasureTheory Set OMA.S_mo_498811

theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hcont : Continuous (wave N) := by
    unfold wave; fun_prop
  have hmem : ∀ t : ℝ, wave N t ∈ Ico (0 : ℝ) 1 := by
    intro t
    have h1 := Real.neg_one_le_cos ((2 * Real.pi * N) * t)
    have h2 := Real.cos_le_one ((2 * Real.pi * N) * t)
    unfold wave
    constructor <;> linarith
  have hocc : occupation N (Ico 0 1) = 1 := by
    unfold occupation
    rw [Measure.map_apply hcont.measurable measurableSet_Ico]
    have : wave N ⁻¹' Ico 0 1 = univ := by
      ext t; simp [hmem t]
    rw [this, Measure.restrict_apply MeasurableSet.univ]
    simp
  have hint : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
    unfold wave
    have hc : (∫ t in (0:ℝ)..1, Real.cos ((2 * Real.pi * N) * t)) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) (by positivity)]
      simp only [mul_zero, mul_one, integral_cos, smul_eq_mul]
      have : Real.sin (2 * Real.pi * N) = 0 := by
        have := Real.sin_nat_mul_pi (2 * N)
        rw [show (2 * Real.pi * N) = ((2 * N : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact this
      rw [this]; simp
    have hc2 : (∫ t in (0:ℝ)..1, Real.cos ((2 * Real.pi * N) * t) / 4) = 0 := by
      rw [intervalIntegral.integral_div, hc]; simp
    rw [intervalIntegral.integral_add, hc2]
    · simp
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun t : ℝ => Real.cos ((2 * Real.pi * N) * t) / 4).intervalIntegrable _ _
  have hvalue : valueRule N = 1 / 2 := by
    unfold valueRule; rw [hocc]; simp
  have htime : timeRule N = 3 / 4 := by
    unfold timeRule
    have : ∀ k ∈ Finset.range N, wave N ((k : ℝ) / N) = 3 / 4 := by
      intro k _
      unfold wave
      have : (2 * Real.pi * N) * ((k : ℝ) / N) = (k : ℝ) * (2 * Real.pi) := by
        field_simp
      rw [this, Real.cos_nat_mul_two_pi]
      norm_num
    rw [Finset.sum_congr rfl this]
    simp
    field_simp
  have hmean : (∫ x, x ∂occupation N) = 1 / 2 := by
    unfold occupation
    have h := integral_map (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := fun x : ℝ => x)
      hcont.measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [h, ← hint, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hcont, hmem, hocc, hint, hmean, hvalue, htime, ?_, ?_⟩
  · rw [hvalue, hint]; simp
  · rw [htime, hint]; norm_num [abs_of_pos]
