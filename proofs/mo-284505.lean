import OMAStatements.S_mo_284505

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  have hclosed : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hopen : (0 : ℝ) ∉ Ioo 0 1 := fun h => (lt_irrefl (0 : ℝ)) h.1
  simp only [Measure.dirac_apply, integral_dirac, indicator_of_mem hclosed,
    indicator_of_notMem hopen, Pi.one_apply, eq_self, and_self]
