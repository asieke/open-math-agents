import OMAStatements.S_mo_157536

theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  constructor
  · intro t i
    exact (W i).add_mem (hx i) ((W i).smul_mem t (hv i))
  · intro t
    simpa only [one_smul] using ((hasDerivAt_id' (x := t)).smul_const v).const_add x
