import OMAStatements.S_mo_401631

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hzero : v 0 = 1 := by simp [v]
  have heq : v =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    norm_num [v, hsin]
  have hright : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) :=
    tendsto_const_nhds.congr' heq.symm
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hzero, hright, ?_⟩
  intro hcontinuous
  have hone : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 (v 0)) :=
    hcontinuous.continuousWithinAt
  rw [hzero] at hone
  have hhalf : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hright hone
  norm_num at hhalf
