import OMAStatements.S_mo_334027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have h1 := h {y | y ≠ 0} isOpen_ne 0 (fun _ => 1)
    (MeasureTheory.integrableOn_const (by simp)) ?_
  · have := h1.1
    simp [OMA.S_mo_334027.rep] at this
  · apply MeasureTheory.ae_restrict_of_ae
    have := MeasureTheory.measure_eq_zero_iff_ae_notMem.mp
      (MeasureTheory.measure_singleton (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) 0)
    filter_upwards [this] with x hx
    simpa [OMA.S_mo_334027.rep] using hx
