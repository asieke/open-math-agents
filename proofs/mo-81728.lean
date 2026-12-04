import OMAStatements.S_mo_81728

theorem OMA.solution : type_of% @OMA.S_mo_81728.main := by
  intro p hp hp2
  have hdisjoint : Disjoint (Set.Icc (0 : ℝ) p) (Set.Icc (1 - p) 1) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    linarith [hx.2, hy.1]
  rw [MeasureTheory.measure_union hdisjoint measurableSet_Icc, Real.volume_Icc,
    Real.volume_Icc, sub_zero, show 1 - (1 - p) = p by ring,
    ← ENNReal.ofReal_add hp hp, two_mul]
