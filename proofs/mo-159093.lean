import OMAStatements.S_mo_159093
import Mathlib.Topology.MetricSpace.Lipschitz

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f h hc
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto ((hc x hx).dist (hc y hy)) tendsto_const_nhds
      (Filter.Eventually.of_forall fun n => (h n).1.dist_le_mul x hx y hy)
  · have := hc 0 h0
    simp only [fun n => (h n).2] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
