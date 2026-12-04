import OMAStatements.S_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q _hpq hp hq
  have hcross : crossProduct ω (p - q) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel (hp.trans hq.symm)
  exact ⟨hcross, fun h => crossProduct_ne_zero_iff_linearIndependent.mpr h hcross⟩
