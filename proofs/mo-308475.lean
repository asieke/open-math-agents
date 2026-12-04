import OMAStatements.S_mo_308475

open scoped ENNReal
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_308475.main := by
  have harea :
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) = (⊤ : ℝ≥0∞) := by
    rw [Measure.prod_prod, Real.volume_Ioi, Real.volume_univ, ENNReal.top_mul_top]
  refine ⟨harea, ?_⟩
  intro c hc
  rw [harea, ENNReal.mul_top hc]
  exact ENNReal.top_ne_one
