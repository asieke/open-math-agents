import OMAStatements.S_mo_479292

open OMA.S_mo_479292 MeasureTheory Filter Topology

lemma OMA.mo479292_dirPorous_singleton {α : ℝ} (hα : 0 < α) :
    DirPorous α ({0} : Set UnitAddCircle) := by
  have hquarter : 0 < (1 / 4 : ℝ) := by norm_num
  refine ⟨min (1 / 4) ((1 / 4 : ℝ) ^ α⁻¹),
    lt_min hquarter (Real.rpow_pos_of_pos hquarter _), ?_⟩
  intro θ hθ ε hε hε₀
  rw [Set.mem_singleton_iff] at hθ
  subst θ
  have hsmall : ε < 1 / 4 := hε₀.trans_le (min_le_left _ _)
  have hpow : ε ^ α ≤ 1 / 4 := by
    calc
      ε ^ α ≤ ((1 / 4 : ℝ) ^ α⁻¹) ^ α :=
        Real.rpow_le_rpow hε.le (hε₀.trans_le (min_le_right _ _)).le hα.le
      _ = 1 / 4 := Real.rpow_inv_rpow hquarter.le hα.ne'
  have hend : ε / 2 ≤ 1 / 2 := by linarith
  refine ⟨ε / 2, 1 / 2, hend, by linarith, by linarith, ?_, ?_⟩
  · apply Set.disjoint_singleton_right.mpr
    rintro ⟨t, ht, ht₀⟩
    have htpos : 0 < t := (half_pos hε).trans_le ht.1
    have htmem : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      exact ⟨htpos.le, ht.2.trans_lt (by norm_num)⟩
    have hzero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      norm_num [Set.mem_Ico]
    have ht_eq : t = 0 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico htmem hzero).mp (by simpa using ht₀)
    exact htpos.ne' ht_eq
  · have hmem : (↑(ε / 2) : UnitAddCircle) ∈ arc (ε / 2) (1 / 2) :=
      ⟨ε / 2, ⟨le_rfl, hend⟩, rfl⟩
    calc
      Metric.infDist 0 (arc (ε / 2) (1 / 2)) ≤ dist 0 (↑(ε / 2) : UnitAddCircle) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = ‖(↑(ε / 2) : UnitAddCircle)‖ := dist_zero_left _
      _ ≤ ‖ε / 2‖ := QuotientAddGroup.norm_mk_le_norm
      _ ≤ ε := by rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα, _, φ, _, hφ, hbound⟩
  obtain ⟨C, hC⟩ := hbound (Measure.dirac (0 : UnitAddCircle)) inferInstance
    {0} isClosed_singleton (OMA.mo479292_dirPorous_singleton hα) (by simp)
  have hOne : ∀ᶠ n : ℕ in atTop, 1 ≤ C * φ n := by
    filter_upwards [hC] with n hn
    simpa only [integral_dirac, fourier_apply, Circle.norm_coe] using hn
  have hLimit : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hφ.const_mul C
  exact (not_le.mpr zero_lt_one) (ge_of_tendsto hLimit hOne)
