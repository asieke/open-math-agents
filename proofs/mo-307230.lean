import OMAStatements.S_mo_307230

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H _ _ K _ u F h v hv
  have hperp := Submodule.starProjection_inner_eq_zero u v hv
  rw [inner_sub_left] at hperp
  exact (sub_eq_zero.mp hperp).symm.trans (h v hv)
