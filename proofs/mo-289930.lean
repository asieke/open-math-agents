import OMAStatements.S_mo_289930

open MeasureTheory

noncomputable def omaP : Measure Bool :=
  (1/3 : ENNReal) • Measure.dirac false + (2/3 : ENNReal) • Measure.dirac true

open Classical in
lemma omaP_apply (S : Set Bool) :
    omaP S = (if false ∈ S then (1/3 : ENNReal) else 0) + (if true ∈ S then (2/3 : ENNReal) else 0) := by
  unfold omaP
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
  simp [Set.indicator]

lemma omaP_third : (1/3 : ENNReal) + 2/3 = 1 := by
  rw [ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self (by norm_num) (by norm_num)

lemma omaP_ne1 : (1/3 : ENNReal) ≠ 0 := by simp
lemma omaP_ne2 : (1/3 : ENNReal) ≠ 2/3 := by
  intro h
  have := congrArg ENNReal.toReal h
  simp [ENNReal.toReal_div] at this
  norm_num at this
lemma omaP_ne3 : (1/3 : ENNReal) ≠ 1/3 + 2/3 := by
  intro h
  have := congrArg ENNReal.toReal h
  rw [omaP_third] at this
  simp [ENNReal.toReal_div] at this

lemma omaP_le : (1/3 : ENNReal) ≤ 2/3 := ENNReal.div_le_div_right (by norm_num) _

lemma omaP_prob : IsProbabilityMeasure omaP := by
  refine ⟨?_⟩
  rw [omaP_apply]
  simpa using omaP_third

open Classical in
lemma omaP_third_set (S : Set Bool) (h : omaP S = 1/3) : false ∈ S ∧ true ∉ S := by
  rw [omaP_apply] at h
  by_cases h1 : false ∈ S <;> by_cases h2 : true ∈ S
  · rw [if_pos h1, if_pos h2] at h
    exact absurd h.symm omaP_ne3
  · exact ⟨h1, h2⟩
  · rw [if_neg h1, if_pos h2, zero_add] at h
    exact absurd h.symm omaP_ne2
  · rw [if_neg h1, if_neg h2, zero_add] at h
    exact absurd h.symm omaP_ne1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  have := omaP_prob
  have hX : Measurable (fun b : Bool => if b then (1:ℝ) else 2) := measurable_of_finite _
  have hY : Measurable (fun b : Bool => if b then (2:ℝ) else 1) := measurable_of_finite _
  obtain ⟨N, hN, X', Y', Z, hX', hY', hZ, hXe, hYe, hall⟩ :=
    h Bool omaP (fun b : Bool => if b then (1:ℝ) else 2) (fun b : Bool => if b then (2:ℝ) else 1)
      hX hY (by intro b; cases b <;> norm_num) (by intro b; cases b <;> norm_num)
      (by
        intro x
        rw [omaP_apply, omaP_apply]
        by_cases h1 : x < 1
        · have h2 : x < 2 := by linarith
          simp [h1, h2]
        · by_cases h2 : x < 2
          · simp [h1, h2]
            simpa using omaP_le
          · simp [h1, h2])
  have e1 : omaP (X' ⁻¹' {2}) = 1/3 := by
    have := congrArg (fun m => m {(2:ℝ)}) hXe
    rw [Measure.map_apply hX' (measurableSet_singleton _),
      Measure.map_apply hX (measurableSet_singleton _)] at this
    rw [this, omaP_apply]
    simp
  have e2 : omaP (Y' ⁻¹' {1}) = 1/3 := by
    have := congrArg (fun m => m {(1:ℝ)}) hYe
    rw [Measure.map_apply hY' (measurableSet_singleton _),
      Measure.map_apply hY (measurableSet_singleton _)] at this
    rw [this, omaP_apply]
    simp
  have a1 := (omaP_third_set _ e1).1
  have a2 := (omaP_third_set _ e2).1
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at a1 a2
  have hf : false ∉ N := by
    intro hf
    have : omaP N ≠ 0 := by
      rw [omaP_apply]
      simp [hf]
    exact this hN
  obtain ⟨hz, hy⟩ := hall false hf
  rw [a1, a2] at hy
  linarith
