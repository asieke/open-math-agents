import OMAStatements.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h₀ h₁ hpres hid a b
  have h : ba a b = ba a b + ba a b := by
    simpa only [hpres, h₀, h₁] using hid (d₀ a) b
  exact add_left_cancel (h.symm.trans (add_zero (ba a b)).symm)
