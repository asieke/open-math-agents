import OMAStatements.S_mo_335417

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  rw [← Int.cast_abs]
  refine ⟨⟨|D|, rfl⟩, ?_⟩
  intro h
  have hrat : (3 : ℚ) * ((|D| : ℤ) : ℚ) = 2 := by
    linarith only [h]
  have hint : (3 : ℤ) * |D| = 2 := by
    exact_mod_cast hrat
  omega
