import OMAStatements.S_mo_471236

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg
  have hmk : ∀ y, Measurable fun z : Z => g (y, z) := fun y => hg.comp measurable_prodMk_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map hF hg]
    have : F ∘ g = Prod.fst := by funext p; exact hFg p.1 p.2
    rw [this, Measure.map_fst_prod]
    simp
  · intro A hA
    have hgA : MeasurableSet (g ⁻¹' A) := hg hA
    have hK : ∀ y, (ρ.map fun z => g (y, z)) A = ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := by
      intro y
      rw [Measure.map_apply (hmk y) hA]
      rfl
    refine ⟨?_, ?_⟩
    · simp_rw [hK]
      exact measurable_measure_prodMk_left hgA
    · simp only []
      rw [Measure.map_apply hg hA, Measure.prod_apply hgA]
      simp_rw [hK]
  · intro y
    have hS : MeasurableSet (F ⁻¹' {y}) := hF (measurableSet_singleton y)
    simp only []
    rw [Measure.map_apply (hmk y) hS]
    have : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z; simp [hFg]
    rw [this]; simp
  · intro f
    have hfm : Measurable f := f.continuous.measurable
    have : (fun y => ∫ x, f x ∂(ρ.map fun z => g (y, z))) = fun y => ∫ z, f (g (y, z)) ∂ρ := by
      funext y
      rw [integral_map (hmk y).aemeasurable f.continuous.aestronglyMeasurable]
    simp only []
    rw [this]
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · intro y
      exact (hfm.comp (hmk y)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _
    · exact Filter.Eventually.of_forall fun z => f.continuous.comp (hcont z)
