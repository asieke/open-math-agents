import OMAStatements.S_mo_433664

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hcontinuous : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) :=
    continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id)))
  have hzero : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero, mul_zero] using
      (hcontinuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hright : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t)))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hzero, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))
  simpa only [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp hright
