import OMAStatements.S_mo_243062

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have h2 : ∀ (ω : OMA.S_mo_243062.Environment V E) (v : V),
      IsProbabilityMeasure (OMA.S_mo_243062.transition ω v) ∧
      ∀ B, MeasurableSet B → OMA.S_mo_243062.transition ω v B =
        (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_243062.transition
      exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    · intro B hB
      unfold OMA.S_mo_243062.transition
      rw [Measure.map_apply measurable_subtype_coe hB]
      rfl
  have h5 : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) := by
    have := Measure.snd_compProd P Q
    exact this
  refine ⟨h2, fun n => measurable_pi_apply n,
    fun n => (measurable_pi_apply n).comp measurable_snd, ?_, h5, ?_⟩
  · intro ω n h k hne
    have hq := hQ ω n h {k} (measurableSet_singleton k)
    have e : OMA.S_mo_243062.history n h ∩ {x : ℕ → V | x (n + 1) = k} =
        OMA.S_mo_243062.history n h ∩ {x | x (n + 1) ∈ ({k} : Set V)} := rfl
    rw [e, hq, mul_comm, ENNReal.mul_div_cancel_right hne (measure_ne_top _ _),
      (h2 ω (h n)).2 _ (measurableSet_singleton k)]
    rfl
  · intro A hA
    rw [h5, Measure.bind_apply hA Q.aemeasurable]
