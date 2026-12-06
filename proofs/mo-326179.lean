import OMAStatements.S_mo_326179

theorem OMA.solution : type_of% @OMA.S_mo_326179.main := by
  intro K _ L _ _ S _ _ D η hD hη hc t X Y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hD X Y, hη X Y, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, hc X Y]
  abel
