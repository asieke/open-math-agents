import OMAStatements.S_mo_181034

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hPeriodic hBound g
  have hg := hPeriodic g
  have hOrder : orderOf g ≤ M := by
    rw [← Nat.card_zpowers g]
    exact hBound (Subgroup.zpowers g) hg.finite_zpowers
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hg.orderOf_pos hOrder)
