import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C h
  let f (n : ℕ) := ((s n : ℝ) + C) / 2 ^ n
  have hanti : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    have hn : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + C := by exact_mod_cast h n
    dsimp [f]
    rw [pow_succ, div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [f]
    positivity
  have hC : Tendsto (fun n : ℕ => (C : ℝ) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  refine ⟨⨅ n, f n, ?_⟩
  simpa [f, add_div] using (tendsto_atTop_ciInf hanti hb).sub hC
