import OMAStatements.S_mo_453833

open MeasureTheory Set OMA.S_mo_453833

/-- The observation sigma-algebra always contains the second coordinate `fieldAt 0 ω = ω`,
so for a measurable location it is the whole Borel sigma-algebra. -/
lemma OMA.mo453833_obs_eq_borel (loc : ℝ → ℝ) (hloc : Measurable loc) :
    observations loc = (inferInstance : MeasurableSpace ℝ) := by
  apply le_antisymm
  · have hm : Measurable (fun ω : ℝ => (fieldAt (loc ω) ω, fieldAt 0 ω)) := by
      unfold fieldAt
      fun_prop
    exact hm.comap_le
  · intro s hs
    refine ⟨univ ×ˢ s, MeasurableSet.univ.prod hs, ?_⟩
    ext ω
    simp [fieldAt]

lemma OMA.mo453833_measurable_eventIndicator : Measurable eventIndicator :=
  measurable_const.indicator measurableSet_Ioo

/-- Conditioning on the full Borel sigma-algebra returns the indicator itself. -/
lemma OMA.mo453833_condExp_obs (loc : ℝ → ℝ) (hloc : Measurable loc) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    μ[eventIndicator | observations loc] = eventIndicator := by
  rw [OMA.mo453833_obs_eq_borel loc hloc]
  refine condExp_of_stronglyMeasurable le_rfl
    OMA.mo453833_measurable_eventIndicator.stronglyMeasurable ?_
  exact (integrable_const (1 : ℝ)).indicator measurableSet_Ioo

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  intro μ X
  have hX : Measurable X := by
    show Measurable (fieldAt 0)
    unfold fieldAt
    fun_prop
  refine ⟨fun ω => ?_, hX, ?_⟩
  · unfold fieldAt
    fun_prop
  -- the version: the indicator, modified on the (null in each slice) diagonal
  refine ⟨fun y ω => eventIndicator ω + (if y = ω then 1 else 0), ?_, ?_, ?_⟩
  · have h1 : Measurable (fun q : ℝ × ℝ => eventIndicator q.2) :=
      OMA.mo453833_measurable_eventIndicator.comp measurable_snd
    have h2 : Measurable (fun q : ℝ × ℝ => (if q.1 = q.2 then (1 : ℝ) else 0)) :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
        measurable_const measurable_const
    exact h1.add h2
  · intro y
    rw [OMA.mo453833_condExp_obs (fun _ => y) measurable_const μ]
    have hnull : μ {y} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
    have hae : ∀ᵐ ω ∂μ, ω ≠ y := by
      rw [ae_iff]
      simp [hnull]
    filter_upwards [hae] with ω hω
    have : ¬ y = ω := fun h => hω h.symm
    simp [this]
  · rw [OMA.mo453833_condExp_obs X hX μ]
    intro h
    have hall : ∀ᵐ ω ∂μ, False := by
      filter_upwards [h] with ω hω
      have hXω : X ω = ω := by
        show fieldAt 0 ω = ω
        simp [fieldAt]
      simp [hXω] at hω
    have hμ : μ = 0 := by
      simpa using hall
    have h1 : μ univ = 1 := by
      show (volume.restrict (Icc (0 : ℝ) 1)) univ = 1
      simp
    rw [hμ] at h1
    simp at h1
