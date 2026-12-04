import OMAStatements.S_mo_314857

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu hscale x
  have ht : Tendsto (fun t : ℝ => t) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun t : ℝ => t • x) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.smul_const x
  have hzero : Tendsto (fun t : ℝ => t • u (t • x)) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, zero_smul] using ht.smul (hu.tendsto.comp hx)
  have heq : (fun t : ℝ => t • u (t • x)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] (fun _ => u x) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t htpos
    have hpos : 0 < t := htpos
    change t • u (t • x) = u x
    rw [hscale t hpos x, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  exact tendsto_nhds_unique tendsto_const_nhds (hzero.congr' heq)
