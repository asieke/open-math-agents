import OMAStatements.S_mo_172409

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  classical
  intro V Ω _ _ loc hloc μ _ draw p hmeas hind hp S H
  have hfin : (loc '' (S : Set V)).Finite := (S.finite_toSet).image loc
  have hHc : IsCompact H := hfin.isCompact_convexHull ℝ
  have hHconv : Convex ℝ H := convex_convexHull ℝ _
  have hext_sub : H.extremePoints ℝ ⊆ loc '' (S : Set V) :=
    extremePoints_convexHull_subset
  have hextfin : (H.extremePoints ℝ).Finite := hfin.subset hext_sub
  have hKM : convexHull ℝ (H.extremePoints ℝ) = H := by
    have h := closure_convexHull_extremePoints hHc hHconv
    rwa [(hextfin.isClosed_convexHull ℝ).closure_eq] at h
  -- the event as an intersection of coordinate events
  let T : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true} else if loc i ∉ H then {false} else univ
  have hset : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = ⋂ i, draw i ⁻¹' T i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, OMA.S_mo_172409.sampleHull]
    constructor
    · intro h i
      by_cases h1 : loc i ∈ H.extremePoints ℝ
      · have hT : T i = {true} := if_pos h1
        rw [hT]
        have h2 : loc i ∈ loc '' {j | draw j ω = true} := by
          rw [← h] at h1
          exact extremePoints_convexHull_subset h1
        obtain ⟨j, hj, hji⟩ := h2
        have : j = i := hloc hji
        subst this
        exact hj
      · by_cases h2 : loc i ∉ H
        · have hT : T i = {false} := by
            simp only [T]
            rw [if_neg h1, if_pos h2]
          rw [hT]
          by_contra hne
          have hd : draw i ω = true := by
            cases hb : draw i ω
            · exact absurd hb hne
            · rfl
          apply h2
          rw [← h]
          exact subset_convexHull ℝ _ ⟨i, hd, rfl⟩
        · have hT : T i = univ := by
            simp only [T]
            rw [if_neg h1, if_neg h2]
          rw [hT]
          exact mem_univ _
    · intro h
      apply Subset.antisymm
      · apply convexHull_min _ hHconv
        rintro _ ⟨i, hi, rfl⟩
        by_contra hni
        have h1 : loc i ∉ H.extremePoints ℝ := fun hx => hni hx.1
        have hT : T i = {false} := by
          simp only [T]
          rw [if_neg h1, if_pos hni]
        have := h i
        rw [hT] at this
        have hi' : draw i ω = true := hi
        rw [hi'] at this
        exact absurd this (by simp)
      · rw [← hKM]
        apply convexHull_mono
        intro x hx
        obtain ⟨i, _, rfl⟩ := hext_sub hx
        have hT : T i = {true} := if_pos hx
        have := h i
        rw [hT] at this
        exact ⟨i, this, rfl⟩
  have hprod : μ (⋂ i, draw i ⁻¹' T i) = ∏ i, μ (draw i ⁻¹' T i) := by
    apply hind.meas_iInter
    intro i
    exact ⟨T i, MeasurableSet.of_discrete, rfl⟩
  show μ.real {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = _
  rw [hset, Measure.real, hprod, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  show μ.real (draw i ⁻¹' T i) = _
  by_cases h1 : loc i ∈ H.extremePoints ℝ
  · have hT : T i = {true} := if_pos h1
    rw [hT, if_pos h1, hp i]
  · by_cases h2 : loc i ∉ H
    · have hT : T i = {false} := by
        simp only [T]
        rw [if_neg h1, if_pos h2]
      rw [hT, if_neg h1, if_pos h2]
      have hc : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
        ext ω
        simp
      rw [hc, probReal_compl_eq_one_sub (hmeas i MeasurableSet.of_discrete), hp i]
    · have hT : T i = univ := by
        simp only [T]
        rw [if_neg h1, if_neg h2]
      rw [hT, if_neg h1, if_neg h2, preimage_univ]
      exact probReal_univ
