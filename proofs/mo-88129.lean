import OMAStatements.S_mo_88129

open MeasureTheory Topology Filter

theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  letI : MeasurableSpace (OnePoint E) := borel _
  haveI : BorelSpace (OnePoint E) := ⟨rfl⟩
  constructor
  · intro μ
    constructor
    · intro hμ f _
      rw [continuous_iff_continuousAt]
      intro x
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ.tendsto x)) f
    · intro h
      rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      set g : BoundedContinuousFunction (OnePoint E) ℝ :=
        f - BoundedContinuousFunction.const _ (f OnePoint.infty) with hg
      have hg0 : g OnePoint.infty = 0 := by simp [hg]
      have hc := (h g hg0).tendsto x
      have key : ∀ z : E, ∫ y, g y ∂(μ z : Measure (OnePoint E))
          = ∫ y, f y ∂(μ z : Measure (OnePoint E)) - f OnePoint.infty := by
        intro z
        simp only [hg, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
          BoundedContinuousFunction.const_apply]
        rw [integral_sub (f.integrable _) (integrable_const _)]
        simp
      simp only [key] at hc
      have := hc.add_const (f OnePoint.infty)
      simpa using this
  · intro Ω _ P _ X hX hcont f _
    refine continuous_of_dominated (bound := fun _ => ‖f‖) ?_ ?_ ?_ ?_
    · intro p
      exact (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable
    · intro p
      exact Filter.Eventually.of_forall (fun ω => f.norm_coe_le_norm _)
    · exact integrable_const _
    · filter_upwards [hcont] with ω hω
      exact f.continuous.comp hω
