import OMAStatements.S_mo_431986

theorem OMA.solution : type_of% @OMA.S_mo_431986.main := by
  intro E F _ _ _ _ f U c hc ho hd hcU hm x hx
  exact Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hc ho hd hcU hm hx
