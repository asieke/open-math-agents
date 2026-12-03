import OMAStatements.S_mo_355549

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  exact (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 x)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).neg
