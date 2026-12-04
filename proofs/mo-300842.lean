import OMAStatements.S_mo_300842

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_300842.main := by
  let gaussian : ℕ → Measure ℝ := fun _ => gaussianReal 0 1
  refine ⟨Measure.infinitePi gaussian, inferInstance, ?_⟩
  intro I
  exact Measure.infinitePi_map_restrict gaussian
