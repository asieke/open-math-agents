import OMAStatements.S_arxiv_2607_08160

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target _ _ B ε h
  obtain ⟨w, hw, hle, htv⟩ := h
  refine ⟨w.map T, MeasureTheory.Measure.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_⟩
  · calc w.map T ≤ (B • target).map T := MeasureTheory.Measure.map_mono hle hT
      _ = B • target.map T := by rw [MeasureTheory.Measure.map_smul]
  · intro s hs
    have := htv (T ⁻¹' s) (hs.preimage hT)
    simpa [MeasureTheory.Measure.real, MeasureTheory.Measure.map_apply hT hs] using this
